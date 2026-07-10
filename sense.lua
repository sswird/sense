-- ======================================================
--  KAIM Sense ESP  |  github.com/sswird/sense
--  v11 Optimized — single shared loop, event-driven chams
--  PERF: 40 Heartbeat connections → 1 | Updates throttled to ~20 Hz
-- ======================================================

local runService  = game:GetService("RunService")
local players     = game:GetService("Players")
local workspace   = game:GetService("Workspace")

local localPlayer = players.LocalPlayer
local camera      = workspace.CurrentCamera

local floor   = math.floor
local round   = math.round
local clr     = table.clear
local unpack  = table.unpack
local find    = table.find
local tcreate = table.create

local lerpColor = Color3.new().Lerp
local min2  = Vector2.zero.Min
local max2  = Vector2.zero.Max
local lerp2 = Vector2.zero.Lerp
local min3  = Vector3.zero.Min
local max3  = Vector3.zero.Max

local wtvp                  = camera.WorldToViewportPoint
local isA                   = workspace.IsA
local findFirstChild        = workspace.FindFirstChild
local findFirstChildOfClass = workspace.FindFirstChildOfClass
local getChildren           = workspace.GetChildren

local container = Instance.new("Folder", gethui and gethui() or game:GetService("CoreGui"))

local HP_BAR_OFF    = Vector2.new(5, 0)
local HP_TXT_OFF    = Vector2.new(3, 0)
local HP_BAR_OL_OFF = Vector2.new(0, 1)
local NAME_OFF      = Vector2.new(0, 2)
local DIST_OFF      = Vector2.new(0, 2)

local VERTICES = {
    Vector3.new(-1,-1,-1), Vector3.new(-1,1,-1),
    Vector3.new(-1,1,1),   Vector3.new(-1,-1,1),
    Vector3.new(1,-1,-1),  Vector3.new(1,1,-1),
    Vector3.new(1,1,1),    Vector3.new(1,-1,1)
}

-- ─────────────────────────────────
--  Utilities
-- ─────────────────────────────────
local function isBodyPart(name)
    return name == "Head"
        or name:find("Torso", 1, true)
        or name:find("Leg",   1, true)
        or name:find("Arm",   1, true)
end

local function getBoundingBox(parts)
    local mn, mx
    for i = 1, #parts do
        local p = parts[i]; local cf, sz = p.CFrame, p.Size
        mn = min3(mn or cf.Position, (cf - sz * 0.5).Position)
        mx = max3(mx or cf.Position, (cf + sz * 0.5).Position)
    end
    local center = (mn + mx) * 0.5
    return CFrame.new(center, Vector3.new(center.X, center.Y, mx.Z)), mx - mn
end

local function worldToScreen(world)
    local s, inBounds = wtvp(camera, world)
    return Vector2.new(s.X, s.Y), inBounds, s.Z
end

local function calcCorners(cf, sz)
    local vp = camera.ViewportSize
    local corners = tcreate(#VERTICES)
    for i = 1, #VERTICES do corners[i] = worldToScreen((cf + sz*0.5*VERTICES[i]).Position) end
    local mn = min2(vp, unpack(corners))
    local mx = max2(Vector2.zero, unpack(corners))
    return {
        corners     = corners,
        topLeft     = Vector2.new(floor(mn.X), floor(mn.Y)),
        topRight    = Vector2.new(floor(mx.X), floor(mn.Y)),
        bottomLeft  = Vector2.new(floor(mn.X), floor(mx.Y)),
        bottomRight = Vector2.new(floor(mx.X), floor(mx.Y))
    }
end

local function parseColor(self, color, isOutline)
    if color == "Team Color" or (self.interface.sharedSettings.useTeamColor and not isOutline) then
        return self.interface.getTeamColor(self.player) or Color3.new(1,1,1)
    end
    return color
end

-- ─────────────────────────────────
--  Single shared loop registry
--  (REPLACES per-object Heartbeat connections entirely)
-- ─────────────────────────────────
local _espList   = {}  -- all active EspObjects
local _chamList  = {}  -- all active ChamObjects
local _frame     = 0
local UPDATE_SKIP  = 3  -- Update() runs every 3rd frame  ≈ 20 Hz
local CHAMS_SKIP   = 6  -- SyncHighlight() runs every 6th frame ≈ 10 Hz

runService.Heartbeat:Connect(function()
    _frame = _frame + 1

    local doUpdate = (_frame % UPDATE_SKIP == 0)
    local doChams  = (_frame % CHAMS_SKIP  == 0)

    -- ── ESP objects ──
    local _espCount = #_espList
    for i = 1, _espCount do
        local obj = _espList[i]
        local prevOnScreen = obj.onScreen  -- capture before possible update

        if doUpdate then obj:Update() end

        if obj.onScreen then
            obj:Render()
        elseif prevOnScreen then
            -- Just went off-screen: hide drawings once, then do nothing
            obj:HideAll()
        end
    end

    -- ── Chams (10 Hz sync, event-driven for character changes) ──
    if doChams then
        local _chamCount = #_chamList
        for i = 1, _chamCount do
            _chamList[i]:SyncHighlight()
        end
    end
end)

-- ─────────────────────────────────
--  EspObject
-- ─────────────────────────────────
local EspObject = {}
EspObject.__index = EspObject

function EspObject.new(player, interface)
    local self = setmetatable({}, EspObject)
    self.player    = assert(player,    "player expected")
    self.interface = assert(interface, "interface expected")
    self:Construct()
    return self
end

function EspObject:_mk(class, props)
    local d = Drawing.new(class)
    for k, v in next, props do pcall(function() d[k]=v end) end
    self.bin[#self.bin+1] = d
    return d
end

function EspObject:Construct()
    self.charCache  = {}
    self.childCount = 0
    self.cachedChar = nil   -- track character to detect respawns
    self.cachedHum  = nil   -- cached Humanoid (avoid FindFirstChildOfClass every frame)
    self.bin        = {}
    self.onScreen   = false
    self.enabled    = false

    local b3 = {}
    for _ = 1, 4 do
        b3[#b3+1] = {
            self:_mk("Line",{Thickness=1,Visible=false}),
            self:_mk("Line",{Thickness=1,Visible=false}),
            self:_mk("Line",{Thickness=1,Visible=false})
        }
    end

    self.drawings = {
        box3d = b3,
        visible = {
            tracerOutline = self:_mk("Line",   {Thickness=3, Visible=false}),
            tracer        = self:_mk("Line",   {Thickness=1, Visible=false}),
            boxFill       = self:_mk("Square", {Filled=true, Visible=false}),
            boxOutline    = self:_mk("Square", {Thickness=3, Visible=false}),
            box           = self:_mk("Square", {Thickness=1, Visible=false}),
            hpBarOutline  = self:_mk("Line",   {Thickness=3, Visible=false}),
            hpBar         = self:_mk("Line",   {Thickness=1, Visible=false}),
            hpText        = self:_mk("Text",   {Center=true, Visible=false}),
            name          = self:_mk("Text",   {Text=(self.player and (self.player.DisplayName or self.player.Name) or "Unknown"), Center=true, Visible=false}),
            distance      = self:_mk("Text",   {Center=true, Visible=false}),
            weapon        = self:_mk("Text",   {Center=true, Visible=false}),
            headDot       = self:_mk("Circle", {Radius=3, Filled=true, Thickness=1, Visible=false}),
        }
    }

    -- Register in the shared loop (no individual Heartbeat connection!)
    _espList[#_espList+1] = self
end

function EspObject:Destruct()
    -- Unregister from shared loop
    for i = #_espList, 1, -1 do
        if _espList[i] == self then table.remove(_espList, i); break end
    end
    self:HideAll()
    for i = 1, #self.bin do self.bin[i]:Remove() end
    clr(self)
end

function EspObject:HideAll()
    for i = 1, #self.bin do self.bin[i].Visible = false end
end

function EspObject:Update()
    local iface = self.interface
    self.options   = iface.teamSettings[iface.isFriendly(self.player) and "friendly" or "enemy"]
    self.character = iface.getCharacter(self.player)

    -- Refresh humanoid cache only when character changes (respawn detection)
    if self.character ~= self.cachedChar then
        self.cachedChar = self.character
        self.cachedHum  = self.character and findFirstChildOfClass(self.character, "Humanoid") or nil
        self.charCache  = {}
        self.childCount = 0
    end

    -- Read health from cached Humanoid — no repeated FindFirstChildOfClass
    if self.cachedHum then
        self.health    = self.cachedHum.Health
        self.maxHealth = self.cachedHum.MaxHealth
    else
        self.health, self.maxHealth = 100, 100
    end

    self.weapon  = iface.getWeapon(self.player)
    self.enabled = self.options.enabled
        and self.character
        and not (#iface.whitelist > 0 and not find(iface.whitelist, self.player.UserId))

    local head = self.enabled and findFirstChild(self.character, "Head")
    if not head then self.onScreen = false; return end

    local headScreen, onSc, depth = worldToScreen(head.Position)
    self.headPos  = headScreen
    self.onScreen = onSc
    self.distance = depth

    if iface.sharedSettings.limitDistance and depth > iface.sharedSettings.maxDistance then
        self.onScreen = false
    end

    -- Build bounding box only for on-screen players
    if self.onScreen then
        local cache    = self.charCache
        local children = getChildren(self.character)
        if not cache[1] or self.childCount ~= #children then
            clr(cache)
            for i = 1, #children do
                local p = children[i]
                if isA(p, "BasePart") and isBodyPart(p.Name) then cache[#cache+1]=p end
            end
            self.childCount = #children
        end
        self.corners = calcCorners(getBoundingBox(cache))
    end
end

function EspObject:Render()
    -- Only called when onScreen is true; corners is always valid here
    local en      = self.enabled or false
    local vis     = self.drawings.visible
    local b3      = self.drawings.box3d
    local iface   = self.interface
    local opts    = self.options
    local corners = self.corners
    if not corners then return end

    -- 2D Box
    vis.box.Visible        = en and opts.box
    vis.boxOutline.Visible = vis.box.Visible and opts.boxOutline
    if vis.box.Visible then
        vis.box.Position        = corners.topLeft
        vis.box.Size            = corners.bottomRight - corners.topLeft
        vis.box.Color           = parseColor(self, opts.boxColor[1])
        vis.box.Transparency    = opts.boxColor[2]
        vis.boxOutline.Position = vis.box.Position
        vis.boxOutline.Size     = vis.box.Size
        vis.boxOutline.Color    = parseColor(self, opts.boxOutlineColor[1], true)
        vis.boxOutline.Transparency = opts.boxOutlineColor[2]
    end

    -- Box Fill
    vis.boxFill.Visible = en and opts.boxFill
    if vis.boxFill.Visible then
        vis.boxFill.Position     = corners.topLeft
        vis.boxFill.Size         = corners.bottomRight - corners.topLeft
        vis.boxFill.Color        = parseColor(self, opts.boxFillColor[1])
        vis.boxFill.Transparency = opts.boxFillColor[2]
    end

    -- Health Bar
    vis.hpBar.Visible        = en and opts.healthBar
    vis.hpBarOutline.Visible = vis.hpBar.Visible and opts.healthBarOutline
    if vis.hpBar.Visible then
        local bFrom = corners.topLeft    - HP_BAR_OFF
        local bTo   = corners.bottomLeft - HP_BAR_OFF
        local pct   = math.max(0, math.min(1, self.health / self.maxHealth))
        vis.hpBar.To    = bTo
        vis.hpBar.From  = lerp2(bTo, bFrom, pct)
        vis.hpBar.Color = lerpColor(opts.dyingColor, opts.healthyColor, pct)
        vis.hpBarOutline.To    = bTo   + HP_BAR_OL_OFF
        vis.hpBarOutline.From  = bFrom - HP_BAR_OL_OFF
        vis.hpBarOutline.Color = parseColor(self, opts.healthBarOutlineColor[1], true)
        vis.hpBarOutline.Transparency = opts.healthBarOutlineColor[2]
    end

    -- Health Text
    vis.hpText.Visible = en and opts.healthText
    if vis.hpText.Visible then
        local bFrom = corners.topLeft    - HP_BAR_OFF
        local bTo   = corners.bottomLeft - HP_BAR_OFF
        local pct   = math.max(0, math.min(1, self.health / self.maxHealth))
        local ht    = vis.hpText
        ht.Text         = round(self.health).."hp"
        ht.Size         = iface.sharedSettings.textSize
        ht.Font         = iface.sharedSettings.textFont
        ht.Color        = parseColor(self, opts.healthTextColor[1])
        ht.Transparency = opts.healthTextColor[2]
        ht.Outline      = opts.healthTextOutline
        ht.OutlineColor = parseColor(self, opts.healthTextOutlineColor, true)
        ht.Position     = lerp2(bTo, bFrom, pct) - ht.TextBounds*0.5 - HP_TXT_OFF
    end

    -- Name
    vis.name.Visible = en and opts.name
    if vis.name.Visible then
        local n = vis.name
        n.Size         = iface.sharedSettings.textSize
        n.Font         = iface.sharedSettings.textFont
        n.Color        = parseColor(self, opts.nameColor[1])
        n.Transparency = opts.nameColor[2]
        n.Outline      = opts.nameOutline
        n.OutlineColor = parseColor(self, opts.nameOutlineColor, true)
        n.Position     = (corners.topLeft+corners.topRight)*0.5 - Vector2.yAxis*n.TextBounds.Y - NAME_OFF
    end

    -- Distance
    vis.distance.Visible = en and self.distance and opts.distance
    if vis.distance.Visible then
        local d = vis.distance
        d.Text         = round(self.distance).." studs"
        d.Size         = iface.sharedSettings.textSize
        d.Font         = iface.sharedSettings.textFont
        d.Color        = parseColor(self, opts.distanceColor[1])
        d.Transparency = opts.distanceColor[2]
        d.Outline      = opts.distanceOutline
        d.OutlineColor = parseColor(self, opts.distanceOutlineColor, true)
        d.Position     = (corners.bottomLeft+corners.bottomRight)*0.5 + DIST_OFF
    end

    -- Weapon
    vis.weapon.Visible = en and opts.weapon
    if vis.weapon.Visible then
        local w = vis.weapon
        w.Text         = self.weapon
        w.Size         = iface.sharedSettings.textSize
        w.Font         = iface.sharedSettings.textFont
        w.Color        = parseColor(self, opts.weaponColor[1])
        w.Transparency = opts.weaponColor[2]
        w.Outline      = opts.weaponOutline
        w.OutlineColor = parseColor(self, opts.weaponOutlineColor, true)
        w.Position     = (corners.bottomLeft+corners.bottomRight)*0.5
            + (vis.distance.Visible and DIST_OFF+Vector2.yAxis*vis.distance.TextBounds.Y or Vector2.zero)
    end

    -- Tracer
    vis.tracer.Visible        = en and opts.tracer
    vis.tracerOutline.Visible = vis.tracer.Visible and opts.tracerOutline
    if vis.tracer.Visible then
        local vp = camera.ViewportSize
        local tr = vis.tracer
        tr.Color        = parseColor(self, opts.tracerColor[1])
        tr.Transparency = opts.tracerColor[2]
        tr.To           = (corners.bottomLeft+corners.bottomRight)*0.5
        tr.From = opts.tracerOrigin=="Top"    and vp*Vector2.new(0.5,0)
               or opts.tracerOrigin=="Middle" and vp*0.5
               or vp*Vector2.new(0.5,1)
        local to = vis.tracerOutline
        to.Color=parseColor(self,opts.tracerOutlineColor[1],true)
        to.Transparency=opts.tracerOutlineColor[2]
        to.To=tr.To; to.From=tr.From
    end

    -- Head Dot (lightweight: position already computed in Update, no extra WtVP call)
    vis.headDot.Visible = en and opts.headDot
    if vis.headDot.Visible and self.headPos then
        local hd = vis.headDot
        hd.Position    = self.headPos
        hd.Color       = parseColor(self, opts.headDotColor[1])
        hd.Transparency= opts.headDotColor[2]
    end

    -- 3D Box
    local b3En = en and opts.box3d
    for i = 1, #b3 do
        local face = b3[i]
        for j = 1, 3 do
            local l = face[j]
            l.Visible      = b3En
            l.Color        = parseColor(self, opts.box3dColor[1])
            l.Transparency = opts.box3dColor[2]
        end
        if b3En then
            face[1].From = corners.corners[i]
            face[1].To   = corners.corners[i==4 and 1 or i+1]
            face[2].From = corners.corners[i==4 and 1 or i+1]
            face[2].To   = corners.corners[i==4 and 5 or i+5]
            face[3].From = corners.corners[i==4 and 5 or i+5]
            face[3].To   = corners.corners[i==4 and 8 or i+4]
        end
    end
end

-- ─────────────────────────────────
--  ChamObject  (event-driven — NOT polling)
--  CharacterAdded fires SyncHighlight immediately.
--  The shared loop only syncs at 10 Hz for settings changes.
--  DepthMode="Occluded" = visible-only is handled by Roblox GPU for free.
-- ─────────────────────────────────
local ChamObject = {}
ChamObject.__index = ChamObject

function ChamObject.new(player, interface)
    local self = setmetatable({}, ChamObject)
    self.player    = assert(player,    "player expected")
    self.interface = assert(interface, "interface expected")
    self:Construct()
    return self
end

function ChamObject:Construct()
    self.highlight = Instance.new("Highlight", container)
    self.highlight.Enabled = false

    -- React to respawns immediately (free, event-driven)
    self._charAddedConn = self.player.CharacterAdded:Connect(function()
        task.defer(function() self:SyncHighlight() end)
    end)

    -- Register for periodic settings sync
    _chamList[#_chamList+1] = self
    self:SyncHighlight()
end

function ChamObject:Destruct()
    for i = #_chamList, 1, -1 do
        if _chamList[i] == self then table.remove(_chamList, i); break end
    end
    if self._charAddedConn then self._charAddedConn:Disconnect() end
    self.highlight:Destroy()
    clr(self)
end

function ChamObject:SyncHighlight()
    local iface = self.interface
    local char  = iface.getCharacter(self.player)
    local opts  = iface.teamSettings[iface.isFriendly(self.player) and "friendly" or "enemy"]
    local en    = opts.enabled and char and opts.chams
        and not (#iface.whitelist > 0 and not find(iface.whitelist, self.player.UserId))
    local hl = self.highlight
    hl.Enabled = en and true or false
    if hl.Enabled then
        hl.Adornee             = char
        hl.FillColor           = parseColor(self, opts.chamsFillColor[1])
        hl.FillTransparency    = opts.chamsFillColor[2]
        hl.OutlineColor        = parseColor(self, opts.chamsOutlineColor[1], true)
        hl.OutlineTransparency = opts.chamsOutlineColor[2]
        hl.DepthMode           = opts.chamsVisibleOnly and "Occluded" or "AlwaysOnTop"
    end
end

-- ─────────────────────────────────
--  EspInterface
-- ─────────────────────────────────
local EspInterface = {
    _hasLoaded   = false,
    _objectCache = {},
    whitelist    = {},
    sharedSettings = {
        textSize      = 13,
        textFont      = 2,
        limitDistance = false,
        maxDistance   = 1000,
        useTeamColor  = false
    },
    teamSettings = {
        enemy = {
            enabled              = false,
            box                  = false,
            boxColor             = {Color3.new(1,0,0), 1},
            boxOutline           = true,
            boxOutlineColor      = {Color3.new(), 1},
            boxFill              = false,
            boxFillColor         = {Color3.new(1,0,0), 0.5},
            healthBar            = false,
            healthyColor         = Color3.new(0,1,0),
            dyingColor           = Color3.new(1,0,0),
            healthBarOutline     = true,
            healthBarOutlineColor = {Color3.new(), 0.5},
            healthText           = false,
            healthTextColor      = {Color3.new(1,1,1), 1},
            healthTextOutline    = true,
            healthTextOutlineColor = Color3.new(),
            box3d                = false,
            box3dColor           = {Color3.new(1,0,0), 1},
            name                 = false,
            nameColor            = {Color3.new(1,1,1), 1},
            nameOutline          = true,
            nameOutlineColor     = Color3.new(),
            weapon               = false,
            weaponColor          = {Color3.new(1,1,1), 1},
            weaponOutline        = true,
            weaponOutlineColor   = Color3.new(),
            distance             = false,
            distanceColor        = {Color3.new(1,1,1), 1},
            distanceOutline      = true,
            distanceOutlineColor = Color3.new(),
            tracer               = false,
            tracerOrigin         = "Bottom",
            tracerColor          = {Color3.new(1,0,0), 1},
            tracerOutline        = true,
            tracerOutlineColor   = {Color3.new(), 1},
            chams                = false,
            chamsVisibleOnly     = true,
            chamsFillColor       = {Color3.new(0.2,0.2,0.2), 0.5},
            chamsOutlineColor    = {Color3.new(1,0,0), 0},
            headDot              = false,
            headDotColor         = {Color3.new(1,1,1), 0},
        },
        friendly = {
            enabled              = false,
            box                  = false,
            boxColor             = {Color3.new(0,1,0), 1},
            boxOutline           = true,
            boxOutlineColor      = {Color3.new(), 1},
            boxFill              = false,
            boxFillColor         = {Color3.new(0,1,0), 0.5},
            healthBar            = false,
            healthyColor         = Color3.new(0,1,0),
            dyingColor           = Color3.new(1,0,0),
            healthBarOutline     = true,
            healthBarOutlineColor = {Color3.new(), 0.5},
            healthText           = false,
            healthTextColor      = {Color3.new(1,1,1), 1},
            healthTextOutline    = true,
            healthTextOutlineColor = Color3.new(),
            box3d                = false,
            box3dColor           = {Color3.new(0,1,0), 1},
            name                 = false,
            nameColor            = {Color3.new(1,1,1), 1},
            nameOutline          = true,
            nameOutlineColor     = Color3.new(),
            weapon               = false,
            weaponColor          = {Color3.new(1,1,1), 1},
            weaponOutline        = true,
            weaponOutlineColor   = Color3.new(),
            distance             = false,
            distanceColor        = {Color3.new(1,1,1), 1},
            distanceOutline      = true,
            distanceOutlineColor = Color3.new(),
            tracer               = false,
            tracerOrigin         = "Bottom",
            tracerColor          = {Color3.new(0,1,0), 1},
            tracerOutline        = true,
            tracerOutlineColor   = {Color3.new(), 1},
            chams                = false,
            chamsVisibleOnly     = true,
            chamsFillColor       = {Color3.new(0.2,0.2,0.2), 0.5},
            chamsOutlineColor    = {Color3.new(0,1,0), 0},
            headDot              = false,
            headDotColor         = {Color3.new(1,1,1), 0},
        }
    }
}

function EspInterface.Load()
    if EspInterface._hasLoaded then warn("[KAIM Sense] Already loaded."); return end
    local function create(player)
        EspInterface._objectCache[player] = {
            EspObject.new(player, EspInterface),
            ChamObject.new(player, EspInterface)
        }
    end
    local function remove(player)
        local objs = EspInterface._objectCache[player]
        if objs then for i=1,#objs do objs[i]:Destruct() end; EspInterface._objectCache[player]=nil end
    end
    local plrs = players:GetPlayers()
    for i=1,#plrs do if plrs[i]~=localPlayer then create(plrs[i]) end end
    EspInterface._playerAdded    = players.PlayerAdded:Connect(create)
    EspInterface._playerRemoving = players.PlayerRemoving:Connect(remove)
    EspInterface._hasLoaded = true
end

function EspInterface.Unload()
    if not EspInterface._hasLoaded then warn("[KAIM Sense] Not loaded."); return end
    for idx, objs in next, EspInterface._objectCache do
        for i=1,#objs do objs[i]:Destruct() end; EspInterface._objectCache[idx]=nil
    end
    EspInterface._playerAdded:Disconnect()
    EspInterface._playerRemoving:Disconnect()
    EspInterface._hasLoaded = false
end

function EspInterface.getWeapon(player)
    local char = player.Character
    if char then local t=char:FindFirstChildOfClass("Tool"); if t then return t.Name end end
    return ""
end

function EspInterface.isFriendly(player)
    return player.Team ~= nil and player.Team == localPlayer.Team
end

function EspInterface.getTeamColor(player)
    return player.Team and player.Team.TeamColor and player.Team.TeamColor.Color
end

function EspInterface.getCharacter(player) return player.Character end

function EspInterface.getHealth(player)
    local char = player and EspInterface.getCharacter(player)
    local hum  = char and findFirstChildOfClass(char, "Humanoid")
    if hum then return hum.Health, hum.MaxHealth end
    return 100, 100
end

return EspInterface
