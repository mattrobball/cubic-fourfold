module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.action_total_point_map
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_torsor_functor
import HodgeAtoms.Nodes.«def».stack_layer.trivial_torsor_equivariant_hom
import HodgeAtoms.Nodes.«def».stack_layer.trivial_torsor_functor.hom_of_section.api
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_vertical_fill
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel
import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor
import HodgeAtoms.Nodes.Concepts.torsor_section_is_initial_labelled_point
import HodgeAtoms.Nodes.Concepts.torsor_label_projection_fully_faithful

/-! # Translations of trivial torsors in the quotient by a trivial action

For the trivial action on a stack, an equivariant map on a trivial torsor can be composed with the
translations of the torsor. An arrow out of it is determined by its map of torsors and its value
at the unit section. -/

public noncomputable section

open CategoryTheory CategoryTheory.Functor Opposite AlgebraicGeometry
open CartesianMonoidalCategory MonoidalCategory
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}} {G : Grp (Over S)}
  {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
  [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]

set_option quotPrecheck false in
local notation "TotalMaps" =>
  (Pseudofunctor.CoGrothendieck (strictPseudofunctor (trivialMapsDiagram G F (torsorTotalSpace G))))

set_option quotPrecheck false in
local notation "Torsors" =>
  (Pseudofunctor.CoGrothendieck (quotientSlice G.X (Over.mk (𝟙 S))))

set_option quotPrecheck false in
local notation "Maps" U:max =>
  (CoherentEquivariantMaps G (trivialCoherentAction (yonedaGrp.obj G) F)
    ((torsorTotalSpace G).obj ((trivialTorsorFunctor G).obj U)))

set_option quotPrecheck false in
local notation "unit" U:max =>
  (unitLabel (G := G) (Q := (torsorTotalSpace G).obj ((trivialTorsorFunctor G).obj U))
    ((trivialTorsorPointedFamily G).sec U))

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
private theorem labelsMap_obj_comp {Q R T : Mod (Over S) G.X} (a : Q ⟶ R) (b : R ⟶ T)
    (c : Q ⟶ T) (h : c = a ≫ b) (l : SchemeActionLabels G Q) :
    (schemeActionLabelsMap G b).obj ((schemeActionLabelsMap G a).obj l) =
      (schemeActionLabelsMap G c).obj l := by
  subst h
  rfl

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
private theorem labelsMap_obj_id {Q : Mod (Over S) G.X} (c : Q ⟶ Q) (h : c = 𝟙 Q)
    (l : SchemeActionLabels G Q) : l = (schemeActionLabelsMap G c).obj l := by
  subst h
  rfl

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
private theorem labels_eqToHom_scheme {Q : Mod (Over S) G.X} {p q : SchemeActionLabels G Q}
    (h : p = q) (h' : p.base.base = q.base.base) : (eqToHom h).base.base = eqToHom h' := by
  subst h
  rfl

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
private theorem labels_comp_scheme {Q : Mod (Over S) G.X} {p q r : SchemeActionLabels G Q}
    (a : p ⟶ q) (b : q ⟶ r) : (a ≫ b).base.base = a.base.base ≫ b.base.base := by
  rfl

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
private theorem labelsMap_map_scheme {Q R : Mod (Over S) G.X} (c : Q ⟶ R)
    {p q : SchemeActionLabels G Q} (a : p ⟶ q) :
    ((schemeActionLabelsMap G c).map a).base.base = a.base.base := by
  rfl

/-- The label of a section of a torsor, mapped by a map of torsors. -/
abbrev imageLabel {x y : Torsors} (g : x ⟶ y)
    (l : SchemeActionLabels G ((torsorTotalSpace G).obj x)) :
    SchemeActionLabels G ((torsorTotalSpace G).obj y) :=
  (schemeActionLabelsMap G ((torsorTotalSpace G).map g)).obj l

/-- An arrow out of a trivial torsor sends its unit section to the labelled point `l`, over the
scheme map `f`, with value `τ`. -/
def SendsUnit {U : Over S} {ψ : Maps U} {y : TotalMaps}
    (α : (⟨(trivialTorsorFunctor G).obj U, ψ⟩ : TotalMaps) ⟶ y)
    (l : SchemeActionLabels G ((torsorTotalSpace G).obj y.base))
    (f : ((trivialTorsorFunctor G).obj U).base ⟶ l.base.base.unop)
    (τ : (trivialPointValues G F (torsorTotalSpace G)
        (d := (trivialTorsorFunctor G).obj U) ψ).obj (unit U) ⟶
      (trivialPointValues G F (torsorTotalSpace G) y.fiber).obj l) : Prop :=
  ∃ ε : l ⟶ imageLabel α.base (unit U), ε.base.base = f.op ∧
    trivialPointMap G F (torsorTotalSpace G) α (unit U) =
      τ ≫ (trivialPointValues G F (torsorTotalSpace G) y.fiber).map ε

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
private theorem sendsUnit_comp_generic {D : Type*} [Category* D]
    (T : D ⥤ Mod (Over S) G.X)
    {w₁ w₂ w₃ : (strictPseudofunctor (trivialMapsDiagram G F T)).CoGrothendieck}
    (α : w₁ ⟶ w₂) (β : w₂ ⟶ w₃) (n : w₁ ⟶ w₃) (hn : n = α ≫ β)
    (u₁ : SchemeActionLabels G (T.obj w₁.base))
    (u₂ : SchemeActionLabels G (T.obj w₂.base))
    (l : SchemeActionLabels G (T.obj w₃.base))
    (f : u₁.base.base.unop ⟶ u₂.base.base.unop) (f' : u₂.base.base.unop ⟶ l.base.base.unop)
    (a : u₂ ⟶ (schemeActionLabelsMap G (T.map α.base)).obj u₁)
    (b : l ⟶ (schemeActionLabelsMap G (T.map β.base)).obj u₂)
    (ha : a.base.base = f.op) (hb : b.base.base = f'.op)
    (χ : (trivialPointValues G F T w₁.fiber).obj u₁ ⟶ (trivialPointValues G F T w₂.fiber).obj u₂)
    (τ : (trivialPointValues G F T w₂.fiber).obj u₂ ⟶ (trivialPointValues G F T w₃.fiber).obj l)
    (e₁ : trivialPointMap G F T α u₁ = χ ≫ (trivialPointValues G F T w₂.fiber).map a)
    (e₂ : trivialPointMap G F T β u₂ = τ ≫ (trivialPointValues G F T w₃.fiber).map b) :
    ∃ ε : l ⟶ (schemeActionLabelsMap G (T.map n.base)).obj u₁,
      ε.base.base = (f ≫ f').op ∧
      trivialPointMap G F T n u₁ = (χ ≫ τ) ≫ (trivialPointValues G F T w₃.fiber).map ε := by
  have hnb : n.base = α.base ≫ β.base := by
    subst hn
    rfl
  have hl : (schemeActionLabelsMap G (T.map β.base)).obj
        ((schemeActionLabelsMap G (T.map α.base)).obj u₁) =
      (schemeActionLabelsMap G (T.map n.base)).obj u₁ :=
    labelsMap_obj_comp _ _ _ ((congrArg T.map hnb).trans (T.map_comp _ _)) u₁
  refine ⟨b ≫ (schemeActionLabelsMap G (T.map β.base)).map a ≫ eqToHom hl, ?_, ?_⟩
  · change b.base.base ≫ ((schemeActionLabelsMap G (T.map β.base)).map a).base.base ≫
        (eqToHom hl).base.base = (f ≫ f').op
    rw [hb, labelsMap_map_scheme _ a, ha, labels_eqToHom_scheme hl rfl, eqToHom_refl,
      Category.comp_id]
    exact (CategoryTheory.op_comp (f := f) (g := f')).symm
  · have hcomp := trivialPointMap_comp (G := G) (F := F) (T := T) α β n hn u₁ (congrArg _ hl)
    have hnat := trivialPointMap_naturality (G := G) (F := F) (T := T) β a
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, hcomp, e₁, Category.assoc, Category.assoc]
    congr 1
    rw [← Category.assoc, hnat, e₂, Category.assoc, Category.assoc]

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
private theorem pointValues_map_base {x : Torsors}
    (w : (trivialMapsDiagram G F (torsorTotalSpace G)).obj (op x))
    {l m : SchemeActionLabels G ((torsorTotalSpace G).obj x)} (a : l ⟶ m) :
    ((trivialPointValues G F (torsorTotalSpace G) w).map a).base =
      eqToHom (trivialPointValues_base w l) ≫ a.base.base ≫
        eqToHom (trivialPointValues_base w m).symm := by
  have h := Functor.congr_hom (show CoherentEquivariantMaps G
    (trivialCoherentAction (yonedaGrp.obj G) F) ((torsorTotalSpace G).obj x) from w).property a
  have h' := congrArg (fun u => (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).map u) h
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map] at h'
  exact h'

/-- The unit section of a trivial torsor is initial among its labelled points. -/
private def unitInitial (U : Over S) : Limits.IsInitial (unit U) :=
  let x := (trivialTorsorFunctor G).obj U
  letI : @IsFppfGTorsor S G.X x.base ((torsorTotalSpace G).obj x).X _
      ((torsorTotalSpace G).obj x).mod x.fiber.π := x.fiber.isTorsor
  torsorSectionIsInitialLabelledPoint G ((torsorTotalSpace G).obj x) x.fiber.π
    ((trivialTorsorPointedFamily G).sec U) ((trivialTorsorPointedFamily G).sec_π U)

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
private theorem labels_ext (x : Torsors) {l l' : SchemeActionLabels G ((torsorTotalSpace G).obj x)}
    (a a' : l ⟶ l') (h : a.base.base = a'.base.base) : a = a' := by
  let _ : @IsFppfGTorsor S G.X x.base ((torsorTotalSpace G).obj x).X _
      ((torsorTotalSpace G).obj x).mod x.fiber.π := x.fiber.isTorsor
  apply (torsorLabelProjectionFullyFaithful G ((torsorTotalSpace G).obj x) x.fiber.π).map_injective
  apply Quiver.Hom.unop_inj
  exact Over.OverMorphism.ext (congrArg Quiver.Hom.unop h)

/-- A map of torsors out of a trivial torsor is determined by the image of the unit section. -/
theorem trivialTorsor_hom_ext {U : Over S} {y : Torsors}
    (g g' : (trivialTorsorFunctor G).obj U ⟶ y)
    (h : (trivialTorsorPointedFamily G).sec U ≫ ((torsorTotalSpace G).map g).hom =
      (trivialTorsorPointedFamily G).sec U ≫ ((torsorTotalSpace G).map g').hom) : g = g' := by
  have hb : ((trivialTorsorFunctor G).obj U).base = U :=
    Functor.congr_obj (trivialTorsorFunctor_forget G) U
  have base : ∀ k : (trivialTorsorFunctor G).obj U ⟶ y,
      ((trivialTorsorPointedFamily G).sec U ≫ ((torsorTotalSpace G).map k).hom) ≫ y.fiber.π =
        k.base := by
    intro k
    rw [Category.assoc, torsorTotalSpace_map_π, ← Category.assoc,
      (trivialTorsorPointedFamily G).sec_π, Category.id_comp]
  have hgg : g.base = g'.base :=
    (base g).symm.trans ((congrArg (· ≫ y.fiber.π) h).trans (base g'))
  have hs : (eqToHom hb.symm ≫ (trivialTorsorPointedFamily G).sec U ≫
      ((torsorTotalSpace G).map g).hom) ≫ y.fiber.π = eqToHom hb.symm ≫ g.base := by
    rw [Category.assoc, base]
  obtain ⟨k, -, hk⟩ := trivialTorsorFunctor_existsUnique_hom G y (U := U)
    (eqToHom hb.symm ≫ g.base) _ hs hb
  have e : ∀ k' : (trivialTorsorFunctor G).obj U ⟶ y, k'.base = g.base →
      (trivialTorsorPointedFamily G).sec U ≫ ((torsorTotalSpace G).map k').hom =
        (trivialTorsorPointedFamily G).sec U ≫ ((torsorTotalSpace G).map g).hom →
      k' = k := by
    intro k' h₁ h₂
    refine hk k' ⟨?_, ?_⟩
    · rw [h₁, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    · rw [h₂, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact (e g rfl rfl).trans (e g' hgg.symm h.symm).symm

omit [IsAffineHom G.X.hom] in
/-- Sending the unit section to a given point composes. -/
theorem SendsUnit.comp {U U' : Over S} {ψ : Maps U} {ψ' : Maps U'} {y : TotalMaps}
    {α : (⟨(trivialTorsorFunctor G).obj U, ψ⟩ : TotalMaps) ⟶ ⟨(trivialTorsorFunctor G).obj U', ψ'⟩}
    {β : (⟨(trivialTorsorFunctor G).obj U', ψ'⟩ : TotalMaps) ⟶ y}
    {f : ((trivialTorsorFunctor G).obj U).base ⟶ ((trivialTorsorFunctor G).obj U').base}
    {χ : (trivialPointValues G F (torsorTotalSpace G)
        (d := (trivialTorsorFunctor G).obj U) ψ).obj (unit U) ⟶
      (trivialPointValues G F (torsorTotalSpace G)
        (d := (trivialTorsorFunctor G).obj U') ψ').obj (unit U')}
    {l : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)}
    {f' : ((trivialTorsorFunctor G).obj U').base ⟶ l.base.base.unop}
    {τ : (trivialPointValues G F (torsorTotalSpace G)
        (d := (trivialTorsorFunctor G).obj U') ψ').obj (unit U') ⟶
      (trivialPointValues G F (torsorTotalSpace G) y.fiber).obj l}
    (hα : SendsUnit α (unit U') f χ) (hβ : SendsUnit β l f' τ)
    (n : (⟨(trivialTorsorFunctor G).obj U, ψ⟩ : TotalMaps) ⟶ y) (hn : n = α ≫ β) :
    SendsUnit n l (f ≫ f') (χ ≫ τ) := by
  obtain ⟨a, ha, e₁⟩ := hα
  obtain ⟨b, hb, e₂⟩ := hβ
  exact sendsUnit_comp_generic (torsorTotalSpace G) α β n hn (unit U) (unit U') l f f' a b ha hb
    χ τ e₁ e₂

/-- An arrow out of a trivial torsor is determined by its map of torsors and by where it sends the
unit section. -/
theorem SendsUnit.unique (hF : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩)) {U : Over S}
    {ψ : Maps U} {y : TotalMaps}
    {α α' : (⟨(trivialTorsorFunctor G).obj U, ψ⟩ : TotalMaps) ⟶ y} (hb : α.base = α'.base)
    {l : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)}
    {f : ((trivialTorsorFunctor G).obj U).base ⟶ l.base.base.unop}
    {τ : (trivialPointValues G F (torsorTotalSpace G)
        (d := (trivialTorsorFunctor G).obj U) ψ).obj (unit U) ⟶
      (trivialPointValues G F (torsorTotalSpace G) y.fiber).obj l}
    (h : SendsUnit α l f τ) (h' : SendsUnit α' l f τ) : α = α' := by
  refine trivialTorsorArrow_ext hF α α' hb ?_
  obtain ⟨a, ha, e⟩ := h
  obtain ⟨a', ha', e'⟩ := h'
  have hl : imageLabel α.base (unit U) = imageLabel α'.base (unit U) := by rw [hb]
  have haa : a ≫ eqToHom hl = a' := by
    refine labels_ext y.base _ _ ?_
    refine (labels_comp_scheme _ _).trans ?_
    refine (congrArg₂ (· ≫ ·) ha (labels_eqToHom_scheme hl rfl)).trans ?_
    exact (Category.comp_id _).trans ha'.symm
  have key : trivialPointMap G F (torsorTotalSpace G) α (unit U) ≫ eqToHom (congrArg _ hl) =
      trivialPointMap G F (torsorTotalSpace G) α' (unit U) := by
    rw [e, e', ← haa, Functor.map_comp, eqToHom_map, Category.assoc]
  rw [← key]
  exact (comp_eqToHom_heq _ _).symm

omit [IsAffineHom G.X.hom] in
/-- An identity arrow keeps the unit section where it is. -/
theorem SendsUnit.id {U : Over S} {ψ : Maps U} :
    SendsUnit (y := ⟨(trivialTorsorFunctor G).obj U, ψ⟩) (𝟙 _) (unit U) (𝟙 _) (𝟙 _) := by
  have hl : unit U = imageLabel (𝟙 ((trivialTorsorFunctor G).obj U)) (unit U) :=
    labelsMap_obj_id _ ((torsorTotalSpace G).map_id _) (unit U)
  refine ⟨eqToHom hl, labels_eqToHom_scheme hl rfl, ?_⟩
  · have h := trivialPointMap_id (G := G) (F := F) (T := torsorTotalSpace G)
      ⟨(trivialTorsorFunctor G).obj U, ψ⟩ (unit U)
    rw [Category.id_comp, eqToHom_map]
    exact eq_of_heq (h.trans (by
      have aux : ∀ {C : Type (u + 1)} [Category.{u} C] {p q : C} (h : p = q),
          HEq (𝟙 p) (eqToHom h) := by
        intro C _ p q h
        subst h
        rfl
      exact aux (congrArg _ hl)))

/-- An arrow out of a trivial torsor with a given map of torsors, sending the unit section to a
given point with a given value. -/
theorem SendsUnit.exists (hF : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩)) {U : Over S}
    (ψ : Maps U) (y : TotalMaps) (g : (trivialTorsorFunctor G).obj U ⟶ y.base)
    {l : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)}
    (ε : l ⟶ imageLabel g (unit U))
    (f : ((trivialTorsorFunctor G).obj U).base ⟶ l.base.base.unop) (hf : ε.base.base = f.op)
    (τ : (trivialPointValues G F (torsorTotalSpace G)
        (d := (trivialTorsorFunctor G).obj U) ψ).obj (unit U) ⟶
      (trivialPointValues G F (torsorTotalSpace G) y.fiber).obj l)
    (h : ((trivialPointValues G F (torsorTotalSpace G)
          (d := (trivialTorsorFunctor G).obj U) ψ).obj (unit U)).base =
      ((trivialPointValues G F (torsorTotalSpace G) y.fiber).obj (imageLabel g (unit U))).base)
    (hc : (τ ≫ (trivialPointValues G F (torsorTotalSpace G) y.fiber).map ε).base = eqToHom h) :
    ∃ α : (⟨(trivialTorsorFunctor G).obj U, ψ⟩ : TotalMaps) ⟶ y,
      α.base = g ∧ SendsUnit α l f τ := by
  obtain ⟨α, hα, hp⟩ := trivialTorsorArrow_exists hF ψ y g _ h hc
  refine ⟨α, hα, ?_⟩
  subst hα
  exact ⟨ε, hf, eq_of_heq hp⟩

/-- **Translations.** A point of the group over the base of a trivial torsor translates it, by an
arrow which keeps the unit section and its value. -/
@[blueprint "trivial_action_translations"]
theorem exists_translation (hF : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩)) {U : Over S}
    (ψ : Maps U) (g : ((trivialTorsorFunctor G).obj U).base ⟶ G.X) :
    ∃ α : (⟨(trivialTorsorFunctor G).obj U, ψ⟩ : TotalMaps) ⟶
        ⟨(trivialTorsorFunctor G).obj U, ψ⟩,
      (trivialTorsorPointedFamily G).sec U ≫ ((torsorTotalSpace G).map α.base).hom =
          g • (trivialTorsorPointedFamily G).sec U ∧
        SendsUnit α (unit U) (𝟙 _) (𝟙 _) := by
  have hb : ((trivialTorsorFunctor G).obj U).base = U :=
    Functor.congr_obj (trivialTorsorFunctor_forget G) U
  let x := (trivialTorsorFunctor G).obj U
  let _ : @IsFppfGTorsor S G.X x.base ((torsorTotalSpace G).obj x).X _
      ((torsorTotalSpace G).obj x).mod x.fiber.π := x.fiber.isTorsor
  let sec : x.base ⟶ ((torsorTotalSpace G).obj x).X := (trivialTorsorPointedFamily G).sec U
  have hsec : sec ≫ x.fiber.π = 𝟙 _ := (trivialTorsorPointedFamily G).sec_π U
  have e₁ : ∀ (g₀ : x.base ⟶ G.X) (v : x.base ⟶ ((torsorTotalSpace G).obj x).X),
      (g₀ • v) ≫ x.fiber.π = v ≫ x.fiber.π := by
    intro g₀ v
    rw [Hom.smul_def, Category.assoc]
    erw [IsFppfGTorsor.actOver]
    rw [← Category.assoc, lift_snd]
  have hπ : (g • sec) ≫ x.fiber.π = 𝟙 x.base := (e₁ g sec).trans hsec
  have hs : (eqToHom hb.symm ≫ (g • sec)) ≫ x.fiber.π = eqToHom hb.symm := by
    rw [Category.assoc, hπ, Category.comp_id]
  obtain ⟨k, ⟨hk, hk'⟩, -⟩ := trivialTorsorFunctor_existsUnique_hom G x (U := U)
    (eqToHom hb.symm) _ hs hb
  have hkb : k.base = 𝟙 x.base := by rw [hk, eqToHom_trans, eqToHom_refl]
  have hks : sec ≫ ((torsorTotalSpace G).map k).hom = g • sec := by
    refine hk'.trans ?_
    rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  let ε : (unit U) ⟶ imageLabel k (unit U) := (unitInitial (G := G) U).to _
  have hε : ε.base.base = (𝟙 x.base).op := by
    let g₀ : x.base ⟶ G.X := ε.base.fiber
    let u : x.base ⟶ x.base := ε.base.base.unop
    have h : g₀ • (u ≫ sec) = sec ≫ ((torsorTotalSpace G).map k).hom :=
      Discrete.eq_of_hom ε.fiber
    have e₂ : u = 𝟙 x.base := by
      have h₁ : (g₀ • (u ≫ sec)) ≫ x.fiber.π = u := by
        rw [e₁, Category.assoc, hsec, Category.comp_id]
      have h₂ : (sec ≫ ((torsorTotalSpace G).map k).hom) ≫ x.fiber.π = 𝟙 x.base := by
        rw [hks]
        exact hπ
      exact h₁.symm.trans ((congrArg (· ≫ x.fiber.π) h).trans h₂)
    exact Quiver.Hom.unop_inj e₂
  have h : ((trivialPointValues G F (torsorTotalSpace G) (d := x) ψ).obj (unit U)).base =
      ((trivialPointValues G F (torsorTotalSpace G) (d := x) ψ).obj
        (imageLabel k (unit U))).base :=
    (trivialPointValues_base _ _).trans (trivialPointValues_base (G := G) (F := F)
      (T := torsorTotalSpace G) (d := x) ψ (imageLabel k (unit U))).symm
  have hc : (𝟙 _ ≫ (trivialPointValues G F (torsorTotalSpace G) (d := x) ψ).map ε).base =
      eqToHom h := by
    rw [Category.id_comp, pointValues_map_base, hε]
    change eqToHom _ ≫ 𝟙 _ ≫ eqToHom _ = _
    rw [Category.id_comp, eqToHom_trans]
  obtain ⟨α, hα, hA⟩ := SendsUnit.exists (G := G) (F := F) hF ψ ⟨x, ψ⟩ k ε (𝟙 _) hε (𝟙 _) h hc
  exact ⟨α, by rw [hα]; exact hks, hA⟩

end HodgeAtoms.Stack
