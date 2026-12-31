module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_translations
import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_translations.api
import HodgeAtoms.Nodes.«def».stack_layer.trivial_torsor_equivariant_hom
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel
import HodgeAtoms.Nodes.«def».stack_layer.pointed_torsor_family_evaluation
import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor
import HodgeAtoms.Nodes.Concepts.torsor_section_is_initial_labelled_point
import HodgeAtoms.Nodes.Concepts.torsor_label_projection_fully_faithful

/-! # Core uniqueness and triple-composition lemmas for marked evaluation arrows

Shared, variable-parameterized cancellation and composition lemmas in `TotalMaps` used to prove
the labelled-morphism and total-map compatibility of `markedEvalArrow`. -/

public noncomputable section

open CategoryTheory CategoryTheory.Functor Opposite AlgebraicGeometry
open CartesianMonoidalCategory MonoidalCategory
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}} (G : Grp (Over S))
  [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
  {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}

set_option quotPrecheck false in
local notation "TotalMaps" =>
  (Pseudofunctor.CoGrothendieck
    (strictPseudofunctor (trivialMapsDiagram G F (torsorTotalSpace G))))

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
private theorem labelsMap_obj_comp_core {Q R T : Mod (Over S) G.X} (a : Q ⟶ R) (b : R ⟶ T)
    (c : Q ⟶ T) (h : c = a ≫ b) (l : SchemeActionLabels G Q) :
    (schemeActionLabelsMap G b).obj ((schemeActionLabelsMap G a).obj l) =
      (schemeActionLabelsMap G c).obj l := by
  subst h
  rfl

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
private theorem labels_eqToHom_scheme_core {Q : Mod (Over S) G.X}
    {p q : SchemeActionLabels G Q} (h : p = q) (h' : p.base.base = q.base.base) :
    (eqToHom h).base.base = eqToHom h' := by
  subst h
  rfl

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
private theorem labels_comp_scheme_core {Q : Mod (Over S) G.X}
    {p q r : SchemeActionLabels G Q} (a : p ⟶ q) (b : q ⟶ r) :
    (a ≫ b).base.base = a.base.base ≫ b.base.base := by
  rfl

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
private theorem labelsMap_map_scheme_core {Q R : Mod (Over S) G.X} (c : Q ⟶ R)
    {p q : SchemeActionLabels G Q} (a : p ⟶ q) :
    ((schemeActionLabelsMap G c).map a).base.base = a.base.base := by
  rfl

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
private theorem labels_ext_core (x : Torsors)
    {l l' : SchemeActionLabels G ((torsorTotalSpace G).obj x)}
    (a a' : l ⟶ l') (h : a.base.base = a'.base.base) : a = a' := by
  let _ : @IsFppfGTorsor S G.X x.base ((torsorTotalSpace G).obj x).X _
      ((torsorTotalSpace G).obj x).mod x.fiber.π := x.fiber.isTorsor
  apply (torsorLabelProjectionFullyFaithful G ((torsorTotalSpace G).obj x) x.fiber.π).map_injective
  apply Quiver.Hom.unop_inj
  exact Over.OverMorphism.ext (congrArg Quiver.Hom.unop h)

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
private theorem trivialPointMap_base_eq_core {D : Type*} [Category* D]
    (T : D ⥤ Mod (Over S) G.X)
    {w w' : (strictPseudofunctor (trivialMapsDiagram G F T)).CoGrothendieck} (α : w ⟶ w')
    (l : SchemeActionLabels G (T.obj w.base)) :
    (trivialPointMap G F T α l).base =
      eqToHom ((trivialPointValues_base w.fiber l).trans
        (trivialPointValues_base w'.fiber
          ((schemeActionLabelsMap G (T.map α.base)).obj l)).symm) := by
  let A := trivialCoherentAction (yonedaGrp.obj G) F
  let y : CoherentEquivariantMaps G A (T.obj w.base) :=
    (coherentEquivariantMapsPrecomp G A (T.map α.base)).obj w'.fiber
  have h : ((Functor.Fiber.fiberInclusion.obj
      (show CoherentEquivariantMaps G A (T.obj w.base) from w.fiber)).obj l).base =
      ((Functor.Fiber.fiberInclusion.obj y).obj l).base :=
    (Functor.congr_obj (show CoherentEquivariantMaps G A (T.obj w.base) from w.fiber).property l).trans
      (Functor.congr_obj y.property l).symm
  have hb := PointedTorsorFamily.hom_app_base A (x := w.fiber) (y := y) α.fiber l h
  have hf := congrArg (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).map hb
  rw [eqToHom_map] at hf
  exact hf

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
private theorem groth_comp_eqToHom_base_vert_core {C : Type*} [Category* C]
    {P : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1}}
    {a b c : P.Grothendieck} {x : C}
    (f : a ⟶ b) (hbc : b = c)
    (ha : a.base = x) (hb : b.base = x) (hc : c.base = x)
    (hf : f.base = eqToHom (ha.trans hb.symm)) :
    (f ≫ eqToHom hbc).base = eqToHom (ha.trans hc.symm) := by
  subst hbc
  rw [eqToHom_refl, Category.comp_id, hf]

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
private theorem pointMap_cancel_heq_generic {D : Type*} [Category* D]
    (hF : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    (T : D ⥤ Mod (Over S) G.X)
    {w y : (strictPseudofunctor (trivialMapsDiagram G F T)).CoGrothendieck}
    (n α₂ : w ⟶ y) (hb : n.base = α₂.base)
    (u₂ : SchemeActionLabels G (T.obj w.base))
    {A : F.Grothendieck}
    (f_L : A ⟶ (trivialPointValues G F T w.fiber).obj u₂)
    (hpt : f_L ≫ trivialPointMap G F T n u₂ ≫
        eqToHom (congrArg (trivialPointValues G F T y.fiber).obj (by rw [hb])) =
      f_L ≫ trivialPointMap G F T α₂ u₂) :
    HEq (trivialPointMap G F T n u₂) (trivialPointMap G F T α₂ u₂) := by
  have hl : (schemeActionLabelsMap G (T.map n.base)).obj u₂ =
      (schemeActionLabelsMap G (T.map α₂.base)).obj u₂ := by rw [hb]
  have hbase_lhs :
      (trivialPointMap G F T n u₂ ≫
        eqToHom (congrArg (trivialPointValues G F T y.fiber).obj hl)).base =
      eqToHom ((trivialPointValues_base w.fiber u₂).trans
        (trivialPointValues_base y.fiber ((schemeActionLabelsMap G (T.map α₂.base)).obj u₂)).symm) :=
    groth_comp_eqToHom_base_vert_core
      (trivialPointMap G F T n u₂)
      (congrArg (trivialPointValues G F T y.fiber).obj hl)
      (trivialPointValues_base w.fiber u₂)
      (trivialPointValues_base y.fiber ((schemeActionLabelsMap G (T.map n.base)).obj u₂))
      (trivialPointValues_base y.fiber ((schemeActionLabelsMap G (T.map α₂.base)).obj u₂))
      (trivialPointMap_base_eq_core G T n u₂)
  have hbase :
      (trivialPointMap G F T n u₂ ≫
        eqToHom (congrArg (trivialPointValues G F T y.fiber).obj hl)).base =
      (trivialPointMap G F T α₂ u₂).base :=
    hbase_lhs.trans (trivialPointMap_base_eq_core G T α₂ u₂).symm
  have : IsGroupoid (F.obj ⟨((trivialPointValues G F T w.fiber).obj u₂).base⟩) := hF _
  have hcancel :
      trivialPointMap G F T n u₂ ≫
        eqToHom (congrArg (trivialPointValues G F T y.fiber).obj hl) =
      trivialPointMap G F T α₂ u₂ :=
    groth_cancel f_L _ _ hbase hpt
  exact (comp_eqToHom_heq (trivialPointMap G F T n u₂)
    (congrArg (trivialPointValues G F T y.fiber).obj hl)).symm.trans (heq_of_eq hcancel)

/-- The unit section of the trivial `G`-torsor over `U` is initial among its labelled points. -/
def unitSectionInitialCanon (U : Over S) : Limits.IsInitial (unit U) :=
  let x := (trivialTorsorFunctor G).obj U
  letI : @IsFppfGTorsor S G.X x.base ((torsorTotalSpace G).obj x).X _
      ((torsorTotalSpace G).obj x).mod x.fiber.π := x.fiber.isTorsor
  torsorSectionIsInitialLabelledPoint G ((torsorTotalSpace G).obj x) x.fiber.π
    ((trivialTorsorPointedFamily G).sec U) ((trivialTorsorPointedFamily G).sec_π U)

omit [IsAffineHom G.X.hom] in
/-- The base map of a labelled-point arrow `unit V₁ ⟶ imageLabel (triv.map u) (unit V₂)` is
`((trivialTorsorFunctor G).map u).base.op`. -/
theorem unit_to_image_base {V₁ V₂ : Over S} (u : V₂ ⟶ V₁)
    (m : unit V₁ ⟶ imageLabel ((trivialTorsorFunctor G).map u) (unit V₂)) :
    m.base.base = ((trivialTorsorFunctor G).map u).base.op := by
  let x₁ := (trivialTorsorFunctor G).obj V₁
  let _ : @IsFppfGTorsor S G.X x₁.base ((torsorTotalSpace G).obj x₁).X _
      ((torsorTotalSpace G).obj x₁).mod x₁.fiber.π := x₁.fiber.isTorsor
  let g₀ : ((trivialTorsorFunctor G).obj V₂).base ⟶ G.X := m.base.fiber
  let u₀ : ((trivialTorsorFunctor G).obj V₂).base ⟶ ((trivialTorsorFunctor G).obj V₁).base :=
    m.base.base.unop
  have hfib : g₀ • (u₀ ≫ (trivialTorsorPointedFamily G).sec V₁) =
      (trivialTorsorPointedFamily G).sec V₂ ≫
        ((torsorTotalSpace G).map ((trivialTorsorFunctor G).map u)).hom :=
    Discrete.eq_of_hom m.fiber
  have hsec : (trivialTorsorPointedFamily G).sec V₂ ≫
        ((torsorTotalSpace G).map ((trivialTorsorFunctor G).map u)).hom =
      ((trivialTorsorFunctor G).map u).base ≫ (trivialTorsorPointedFamily G).sec V₁ :=
    (trivialTorsorPointedFamily G).sec_map u
  have hL : (g₀ • (u₀ ≫ (trivialTorsorPointedFamily G).sec V₁)) ≫ x₁.fiber.π = u₀ := by
    rw [Hom.smul_def, Category.assoc]
    erw [IsFppfGTorsor.actOver]
    rw [← Category.assoc, lift_snd, Category.assoc, (trivialTorsorPointedFamily G).sec_π V₁,
      Category.comp_id]
  have hR : (((trivialTorsorFunctor G).map u).base ≫
      (trivialTorsorPointedFamily G).sec V₁) ≫ x₁.fiber.π =
      ((trivialTorsorFunctor G).map u).base := by
    rw [Category.assoc, (trivialTorsorPointedFamily G).sec_π V₁, Category.comp_id]
  exact Quiver.Hom.unop_inj (hL.symm.trans ((congrArg (· ≫ x₁.fiber.π) (hfib.trans hsec)).trans hR))

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
/-- Base projection of a composition given by an equality in a `CoGrothendieck` category. -/
theorem coGroth_comp_base_of_eq_canon {C : Type*} [Category* C]
    {P : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u + 1, u + 1}}
    {a b c : P.CoGrothendieck} (f : a ⟶ b) (g : b ⟶ c) (n : a ⟶ c) (hn : n = f ≫ g) :
    n.base = f.base ≫ g.base := by
  subst hn
  rfl

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
/-- Scheme base of an `eqToHom`-conjugated morphism in `Grothendieck (deloopedPresheaf G)`. -/
theorem delooped_eqToHom_conj_base
    {b₁ b₂ c₁ c₂ : Grothendieck (deloopedPresheaf (yonedaGrp.obj G))}
    (e₁ : b₁ = c₁) (e₂ : b₂ = c₂) (m : c₁ ⟶ c₂) (n : b₁ ⟶ b₂)
    (hn : n = eqToHom e₁ ≫ m ≫ eqToHom e₂.symm) :
    n.base.unop =
      eqToHom (congrArg (fun b => b.base.unop) e₂) ≫ m.base.unop ≫
        eqToHom (congrArg (fun b => b.base.unop) e₁).symm := by
  subst e₁ e₂ hn
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
/-- Group fiber of an `eqToHom`-conjugated morphism in `Grothendieck (deloopedPresheaf G)`. -/
theorem delooped_eqToHom_conj_fiber
    {b₁ b₂ c₁ c₂ : Grothendieck (deloopedPresheaf (yonedaGrp.obj G))}
    (e₁ : b₁ = c₁) (e₂ : b₂ = c₂) (m : c₁ ⟶ c₂) (n : b₁ ⟶ b₂)
    (hn : n = eqToHom e₁ ≫ m ≫ eqToHom e₂.symm) :
    (show b₂.base.unop ⟶ G.X from n.fiber) =
      eqToHom (congrArg (fun b => b.base.unop) e₂) ≫
        (show c₂.base.unop ⟶ G.X from m.fiber) := by
  subst e₁ e₂ hn
  rw [eqToHom_refl, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id,
    Category.id_comp]

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
/-- Scheme base of `eqToHom` in `Grothendieck (deloopedPresheaf G)`. -/
theorem delooped_eqToHom_base
    {b₁ b₂ : Grothendieck (deloopedPresheaf (yonedaGrp.obj G))} (e : b₁ = b₂) :
    (eqToHom e).base.unop = eqToHom (congrArg (fun b => b.base.unop) e.symm) := by
  subst e
  rfl

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
/-- Left-composition distributes across the `G`-action on sections of a `G`-module object. -/
theorem comp_smul_section {X Y : Over S} {Q : Mod (Over S) G.X}
    (f : X ⟶ Y) (g : Y ⟶ G.X) (s : Y ⟶ Q.X) :
    (f ≫ g) • (f ≫ s) = f ≫ (g • s) := by
  rw [Hom.smul_def, Hom.smul_def, ← comp_lift_assoc]

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
private theorem triple_left_alg {A C : Type*} [Category* A] [Category* C]
    (V : A ⥤ C)
    {X₁ X₂ Y₁ Y₂ : C} {l₁ l₂ q₀ q₁ q₂ q₃ q₄ q₅ : A}
    (a : l₁ ⟶ l₂) (ε₁ : l₁ ⟶ q₀) (m' : q₀ ⟶ q₁) (hl_mid : q₁ = q₂)
    (ε_t' : q₂ ⟶ q₃) (hl_n : q₃ = q₄) (hl_hb : q₄ = q₅) (ε₂ : l₂ ⟶ q₅)
    (f_L : X₁ ⟶ X₂) (p_n : X₂ ⟶ V.obj q₄) (p_t vm_t : X₂ ⟶ Y₁) (p_mid' : Y₁ ⟶ V.obj q₃)
    (p_mid : X₂ ⟶ V.obj q₂) (p_k : X₂ ⟶ Y₂) (vm_k : X₁ ⟶ Y₂) (p_α₁' : Y₂ ⟶ V.obj q₁)
    (p_α₁ : X₁ ⟶ V.obj q₀) (p_α₂ : X₂ ⟶ V.obj q₅)
    (τ₁ : X₁ ⟶ V.obj l₁) (τ₂ : X₂ ⟶ V.obj l₂)
    (hc_n : p_n = p_t ≫ p_mid' ≫ eqToHom (congrArg V.obj hl_n))
    (e_t : p_t = vm_t)
    (hnat_t : vm_t ≫ p_mid' = p_mid ≫ V.map ε_t')
    (hc_mid : p_mid = p_k ≫ p_α₁' ≫ eqToHom (congrArg V.obj hl_mid))
    (hrel_k : f_L ≫ p_k = vm_k)
    (hnat_m : vm_k ≫ p_α₁' = p_α₁ ≫ V.map m')
    (e₁ : p_α₁ = τ₁ ≫ V.map ε₁)
    (e₂ : p_α₂ = τ₂ ≫ V.map ε₂)
    (hconj : f_L ≫ τ₂ = τ₁ ≫ V.map a)
    (hmor : ε₁ ≫ m' ≫ eqToHom hl_mid ≫ ε_t' ≫ eqToHom hl_n ≫ eqToHom hl_hb = a ≫ ε₂) :
    f_L ≫ p_n ≫ eqToHom (congrArg V.obj hl_hb) = f_L ≫ p_α₂ := by
  subst hl_mid hl_n hl_hb
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hc_n hc_mid hmor ⊢
  rw [hc_n, e_t, hnat_t, hc_mid, ← Category.assoc f_L, reassoc_of% hrel_k,
    hnat_m, e₁, e₂, reassoc_of% hconj]
  simp only [Category.assoc, ← V.map_comp, hmor]

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
private theorem triple_right_alg {A C : Type*} [Category* A] [Category* C]
    (V : A ⥤ C)
    {X₁ X₂ Y₁ Z₀ Z₁ : C} {l₂ q₁ q₂ q₃ q₄ q₅ : A}
    (ε₁' : l₂ ⟶ q₁) (hl_mid : q₁ = q₂) (m' : q₂ ⟶ q₃) (hl_n : q₃ = q₄) (hl_hb : q₄ = q₅)
    (ε₂ : l₂ ⟶ q₅)
    (f_L : X₁ ⟶ X₂) (p_n : X₂ ⟶ V.obj q₄) (p_k : X₂ ⟶ Y₁) (vm_k : X₁ ⟶ Y₁)
    (p_mid' : Y₁ ⟶ V.obj q₃) (p_mid : X₁ ⟶ V.obj q₂) (p_α₁ : X₁ ⟶ Z₁) (τ₁ : X₁ ⟶ Z₀)
    (vm_ε₁ : Z₀ ⟶ Z₁) (p_Em' : Z₁ ⟶ V.obj q₁) (p_Em : Z₀ ⟶ V.obj l₂)
    (p_α₂ : X₂ ⟶ V.obj q₅) (τ₂ : X₂ ⟶ V.obj l₂)
    (hc_n : p_n = p_k ≫ p_mid' ≫ eqToHom (congrArg V.obj hl_n))
    (hrel_k : f_L ≫ p_k = vm_k)
    (hnat_m : vm_k ≫ p_mid' = p_mid ≫ V.map m')
    (hc_mid : p_mid = p_α₁ ≫ p_Em' ≫ eqToHom (congrArg V.obj hl_mid))
    (e₁ : p_α₁ = τ₁ ≫ vm_ε₁)
    (hnat_ε₁ : vm_ε₁ ≫ p_Em' = p_Em ≫ V.map ε₁')
    (e₂ : p_α₂ = τ₂ ≫ V.map ε₂)
    (hconj : f_L ≫ τ₂ = τ₁ ≫ p_Em)
    (hmor : ε₁' ≫ eqToHom hl_mid ≫ m' ≫ eqToHom hl_n ≫ eqToHom hl_hb = ε₂) :
    f_L ≫ p_n ≫ eqToHom (congrArg V.obj hl_hb) = f_L ≫ p_α₂ := by
  subst hl_mid hl_n hl_hb
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hc_n hc_mid hmor ⊢
  rw [hc_n, ← Category.assoc f_L, hrel_k, hnat_m, hc_mid, e₁]
  simp only [Category.assoc]
  rw [reassoc_of% hnat_ε₁, e₂, reassoc_of% hconj]
  simp only [← V.map_comp, hmor]

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
private theorem comp_triple_left_pointMap_generic {D : Type*} [Category* D]
    (hF : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    (T : D ⥤ Mod (Over S) G.X)
    {w₁ w₂ y : (strictPseudofunctor (trivialMapsDiagram G F T)).CoGrothendieck}
    (t₂ : w₂ ⟶ w₂) (α_k : w₂ ⟶ w₁) (α₁ : w₁ ⟶ y) (α₂ : w₂ ⟶ y)
    (n_mid : w₂ ⟶ y) (hn_mid : n_mid = α_k ≫ α₁)
    (n : w₂ ⟶ y) (hn : n = t₂ ≫ n_mid)
    (hb : n.base = α₂.base)
    (u₁ : SchemeActionLabels G (T.obj w₁.base))
    (u₂ : SchemeActionLabels G (T.obj w₂.base))
    {l₁ l₂ : SchemeActionLabels G (T.obj y.base)} (a : l₁ ⟶ l₂)
    (h_ext : ∀ {p q : SchemeActionLabels G (T.obj y.base)} (x₁ x₂ : p ⟶ q),
      x₁.base.base = x₂.base.base → x₁ = x₂)
    (f_k : u₂.base.base.unop ⟶ u₁.base.base.unop)
    (f₁ : u₁.base.base.unop ⟶ l₁.base.base.unop)
    (f₂ : u₂.base.base.unop ⟶ l₂.base.base.unop)
    (hf_comm : f_k ≫ f₁ = f₂ ≫ a.base.base.unop)
    (τ₁ : (trivialPointValues G F T w₁.fiber).obj u₁ ⟶ (trivialPointValues G F T y.fiber).obj l₁)
    (τ₂ : (trivialPointValues G F T w₂.fiber).obj u₂ ⟶ (trivialPointValues G F T y.fiber).obj l₂)
    (f_L : (trivialPointValues G F T w₁.fiber).obj u₁ ⟶
      (trivialPointValues G F T w₂.fiber).obj u₂)
    (m : u₁ ⟶ (schemeActionLabelsMap G (T.map α_k.base)).obj u₂)
    (hm_base : m.base.base = f_k.op)
    (hrel_k : f_L ≫ trivialPointMap G F T α_k u₂ = (trivialPointValues G F T w₁.fiber).map m)
    (hconj : f_L ≫ τ₂ = τ₁ ≫ (trivialPointValues G F T y.fiber).map a)
    (ε_t : u₂ ⟶ (schemeActionLabelsMap G (T.map t₂.base)).obj u₂)
    (hε_t : ε_t.base.base = (𝟙 u₂.base.base.unop).op)
    (e_t : trivialPointMap G F T t₂ u₂ = (trivialPointValues G F T w₂.fiber).map ε_t)
    (ε₁ : l₁ ⟶ (schemeActionLabelsMap G (T.map α₁.base)).obj u₁)
    (hε₁ : ε₁.base.base = f₁.op)
    (e₁ : trivialPointMap G F T α₁ u₁ = τ₁ ≫ (trivialPointValues G F T y.fiber).map ε₁)
    (ε₂ : l₂ ⟶ (schemeActionLabelsMap G (T.map α₂.base)).obj u₂)
    (hε₂ : ε₂.base.base = f₂.op)
    (e₂ : trivialPointMap G F T α₂ u₂ = τ₂ ≫ (trivialPointValues G F T y.fiber).map ε₂) :
    HEq (trivialPointMap G F T n u₂) (trivialPointMap G F T α₂ u₂) := by
  have hnb_mid : n_mid.base = α_k.base ≫ α₁.base :=
    coGroth_comp_base_of_eq_canon α_k α₁ n_mid hn_mid
  have hnb : n.base = t₂.base ≫ n_mid.base :=
    coGroth_comp_base_of_eq_canon t₂ n_mid n hn
  have hl_mid : (schemeActionLabelsMap G (T.map α₁.base)).obj
        ((schemeActionLabelsMap G (T.map α_k.base)).obj u₂) =
      (schemeActionLabelsMap G (T.map n_mid.base)).obj u₂ :=
    labelsMap_obj_comp_core G _ _ _
      ((congrArg T.map hnb_mid).trans (T.map_comp _ _)) u₂
  have hl_n : (schemeActionLabelsMap G (T.map n_mid.base)).obj
        ((schemeActionLabelsMap G (T.map t₂.base)).obj u₂) =
      (schemeActionLabelsMap G (T.map n.base)).obj u₂ :=
    labelsMap_obj_comp_core G _ _ _
      ((congrArg T.map hnb).trans (T.map_comp _ _)) u₂
  have hl_hb : (schemeActionLabelsMap G (T.map n.base)).obj u₂ =
      (schemeActionLabelsMap G (T.map α₂.base)).obj u₂ := by rw [hb]
  let img_α₁ := schemeActionLabelsMap G (T.map α₁.base)
  let img_mid := schemeActionLabelsMap G (T.map n_mid.base)
  let V := trivialPointValues G F T y.fiber
  have hc_n := trivialPointMap_comp (G := G) (F := F) (T := T)
    t₂ n_mid n hn u₂ (congrArg V.obj hl_n)
  have hc_mid := trivialPointMap_comp (G := G) (F := F) (T := T)
    α_k α₁ n_mid hn_mid u₂ (congrArg V.obj hl_mid)
  have hnat_t := trivialPointMap_naturality (G := G) (F := F) (T := T) n_mid ε_t
  have hnat_m := trivialPointMap_naturality (G := G) (F := F) (T := T) α₁ m
  have hmor : ε₁ ≫ img_α₁.map m ≫ eqToHom hl_mid ≫ img_mid.map ε_t ≫ eqToHom hl_n ≫
      eqToHom hl_hb = a ≫ ε₂ := by
    refine h_ext _ _ ?_
    dsimp only [img_α₁, img_mid]
    rw [labels_comp_scheme_core, labels_comp_scheme_core, labels_comp_scheme_core,
      labels_comp_scheme_core, labels_comp_scheme_core, labels_comp_scheme_core,
      labelsMap_map_scheme_core, labelsMap_map_scheme_core,
      labels_eqToHom_scheme_core G hl_mid rfl, labels_eqToHom_scheme_core G hl_n rfl,
      labels_eqToHom_scheme_core G hl_hb rfl, eqToHom_refl]
    simp only [Category.id_comp, hε₁, hm_base, hε_t, hε₂]
    have h1 : f₁.op ≫ f_k.op ≫ (𝟙 u₂.base.base.unop).op = (f_k ≫ f₁).op := by
      rw [op_id, Category.comp_id]
      exact (CategoryTheory.op_comp (f := f_k) (g := f₁)).symm
    have h2 : a.base.base ≫ f₂.op = (f₂ ≫ a.base.base.unop).op :=
      (CategoryTheory.op_comp (f := f₂) (g := a.base.base.unop)).symm
    exact h1.trans ((congrArg Quiver.Hom.op hf_comm).trans h2.symm)
  exact pointMap_cancel_heq_generic G hF T n α₂ hb u₂ f_L
    (triple_left_alg V a ε₁ (img_α₁.map m) hl_mid (img_mid.map ε_t) hl_n hl_hb ε₂
      f_L (trivialPointMap G F T n u₂)
      (trivialPointMap G F T t₂ u₂)
      ((trivialPointValues G F T w₂.fiber).map ε_t)
      (trivialPointMap G F T n_mid ((schemeActionLabelsMap G (T.map t₂.base)).obj u₂))
      (trivialPointMap G F T n_mid u₂)
      (trivialPointMap G F T α_k u₂)
      ((trivialPointValues G F T w₁.fiber).map m)
      (trivialPointMap G F T α₁ ((schemeActionLabelsMap G (T.map α_k.base)).obj u₂))
      (trivialPointMap G F T α₁ u₁)
      (trivialPointMap G F T α₂ u₂)
      τ₁ τ₂ hc_n e_t hnat_t hc_mid hrel_k hnat_m e₁ e₂ hconj hmor)

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
private theorem comp_triple_right_pointMap_generic {D : Type*} [Category* D]
    (hF : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    (T : D ⥤ Mod (Over S) G.X)
    {w₁ w₂ y₁ y₂ : (strictPseudofunctor (trivialMapsDiagram G F T)).CoGrothendieck}
    (α_k : w₂ ⟶ w₁) (α₁ : w₁ ⟶ y₁) (Em : y₁ ⟶ y₂) (α₂ : w₂ ⟶ y₂)
    (n_mid : w₁ ⟶ y₂) (hn_mid : n_mid = α₁ ≫ Em)
    (n : w₂ ⟶ y₂) (hn : n = α_k ≫ n_mid)
    (hb : n.base = α₂.base)
    (u₁ : SchemeActionLabels G (T.obj w₁.base))
    (u₂ : SchemeActionLabels G (T.obj w₂.base))
    (l₁ : SchemeActionLabels G (T.obj y₁.base))
    (h_ext : ∀ {p q : SchemeActionLabels G (T.obj y₂.base)} (x₁ x₂ : p ⟶ q),
      x₁.base.base = x₂.base.base → x₁ = x₂)
    (f_k : u₂.base.base.unop ⟶ u₁.base.base.unop)
    (f₁ : u₁.base.base.unop ⟶ l₁.base.base.unop)
    (f₂ : u₂.base.base.unop ⟶ ((schemeActionLabelsMap G (T.map Em.base)).obj l₁).base.base.unop)
    (hf_comm : f_k ≫ f₁ = f₂)
    (τ₁ : (trivialPointValues G F T w₁.fiber).obj u₁ ⟶ (trivialPointValues G F T y₁.fiber).obj l₁)
    (τ₂ : (trivialPointValues G F T w₂.fiber).obj u₂ ⟶
      (trivialPointValues G F T y₂.fiber).obj ((schemeActionLabelsMap G (T.map Em.base)).obj l₁))
    (f_L : (trivialPointValues G F T w₁.fiber).obj u₁ ⟶
      (trivialPointValues G F T w₂.fiber).obj u₂)
    (m : u₁ ⟶ (schemeActionLabelsMap G (T.map α_k.base)).obj u₂)
    (hm_base : m.base.base = f_k.op)
    (hrel_k : f_L ≫ trivialPointMap G F T α_k u₂ = (trivialPointValues G F T w₁.fiber).map m)
    (hconj : f_L ≫ τ₂ = τ₁ ≫ trivialPointMap G F T Em l₁)
    (ε₁ : l₁ ⟶ (schemeActionLabelsMap G (T.map α₁.base)).obj u₁)
    (hε₁ : ε₁.base.base = f₁.op)
    (e₁ : trivialPointMap G F T α₁ u₁ = τ₁ ≫ (trivialPointValues G F T y₁.fiber).map ε₁)
    (ε₂ : (schemeActionLabelsMap G (T.map Em.base)).obj l₁ ⟶
      (schemeActionLabelsMap G (T.map α₂.base)).obj u₂)
    (hε₂ : ε₂.base.base = f₂.op)
    (e₂ : trivialPointMap G F T α₂ u₂ = τ₂ ≫ (trivialPointValues G F T y₂.fiber).map ε₂) :
    HEq (trivialPointMap G F T n u₂) (trivialPointMap G F T α₂ u₂) := by
  have hnb_mid : n_mid.base = α₁.base ≫ Em.base :=
    coGroth_comp_base_of_eq_canon α₁ Em n_mid hn_mid
  have hnb : n.base = α_k.base ≫ n_mid.base :=
    coGroth_comp_base_of_eq_canon α_k n_mid n hn
  have hl_mid : (schemeActionLabelsMap G (T.map Em.base)).obj
        ((schemeActionLabelsMap G (T.map α₁.base)).obj u₁) =
      (schemeActionLabelsMap G (T.map n_mid.base)).obj u₁ :=
    labelsMap_obj_comp_core G _ _ _
      ((congrArg T.map hnb_mid).trans (T.map_comp _ _)) u₁
  have hl_n : (schemeActionLabelsMap G (T.map n_mid.base)).obj
        ((schemeActionLabelsMap G (T.map α_k.base)).obj u₂) =
      (schemeActionLabelsMap G (T.map n.base)).obj u₂ :=
    labelsMap_obj_comp_core G _ _ _
      ((congrArg T.map hnb).trans (T.map_comp _ _)) u₂
  have hl_hb : (schemeActionLabelsMap G (T.map n.base)).obj u₂ =
      (schemeActionLabelsMap G (T.map α₂.base)).obj u₂ := by rw [hb]
  let img_Em := schemeActionLabelsMap G (T.map Em.base)
  let img_mid := schemeActionLabelsMap G (T.map n_mid.base)
  let V := trivialPointValues G F T y₂.fiber
  have hc_n := trivialPointMap_comp (G := G) (F := F) (T := T)
    α_k n_mid n hn u₂ (congrArg V.obj hl_n)
  have hc_mid := trivialPointMap_comp (G := G) (F := F) (T := T)
    α₁ Em n_mid hn_mid u₁ (congrArg V.obj hl_mid)
  have hnat_m := trivialPointMap_naturality (G := G) (F := F) (T := T) n_mid m
  have hnat_ε₁ := trivialPointMap_naturality (G := G) (F := F) (T := T) Em ε₁
  have hmor : img_Em.map ε₁ ≫ eqToHom hl_mid ≫ img_mid.map m ≫ eqToHom hl_n ≫
      eqToHom hl_hb = ε₂ := by
    refine h_ext _ _ ?_
    dsimp only [img_Em, img_mid]
    rw [labels_comp_scheme_core, labels_comp_scheme_core, labels_comp_scheme_core,
      labels_comp_scheme_core, labelsMap_map_scheme_core, labelsMap_map_scheme_core,
      labels_eqToHom_scheme_core G hl_mid rfl, labels_eqToHom_scheme_core G hl_n rfl,
      labels_eqToHom_scheme_core G hl_hb rfl, eqToHom_refl, eqToHom_refl]
    simp only [Category.id_comp, Category.comp_id, hε₁, hm_base, hε₂]
    exact (CategoryTheory.op_comp (f := f_k) (g := f₁)).symm.trans
      (congrArg Quiver.Hom.op hf_comm)
  exact pointMap_cancel_heq_generic G hF T n α₂ hb u₂ f_L
    (triple_right_alg V (img_Em.map ε₁) hl_mid (img_mid.map m) hl_n hl_hb ε₂
      f_L (trivialPointMap G F T n u₂)
      (trivialPointMap G F T α_k u₂)
      ((trivialPointValues G F T w₁.fiber).map m)
      (trivialPointMap G F T n_mid ((schemeActionLabelsMap G (T.map α_k.base)).obj u₂))
      (trivialPointMap G F T n_mid u₁)
      (trivialPointMap G F T α₁ u₁)
      τ₁ ((trivialPointValues G F T y₁.fiber).map ε₁)
      (trivialPointMap G F T Em ((schemeActionLabelsMap G (T.map α₁.base)).obj u₁))
      (trivialPointMap G F T Em l₁)
      (trivialPointMap G F T α₂ u₂)
      τ₂ hc_n hrel_k hnat_m hc_mid e₁ hnat_ε₁ e₂ hconj hmor)

/-- Core triple-composition cancellation lemma for `t₂ ≫ (α_k ≫ α₁) = α₂` in `TotalMaps`. -/
theorem comp_triple_left_cancel_eq
    (hF : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    {V₁ V₂ : Over S} {ψ₁ : Maps V₁} {ψ₂ : Maps V₂} {y : TotalMaps}
    (t₂ : (⟨(trivialTorsorFunctor G).obj V₂, ψ₂⟩ : TotalMaps) ⟶
      ⟨(trivialTorsorFunctor G).obj V₂, ψ₂⟩)
    (α_k : (⟨(trivialTorsorFunctor G).obj V₂, ψ₂⟩ : TotalMaps) ⟶
      ⟨(trivialTorsorFunctor G).obj V₁, ψ₁⟩)
    (α₁ : (⟨(trivialTorsorFunctor G).obj V₁, ψ₁⟩ : TotalMaps) ⟶ y)
    (α₂ : (⟨(trivialTorsorFunctor G).obj V₂, ψ₂⟩ : TotalMaps) ⟶ y)
    (n_mid : (⟨(trivialTorsorFunctor G).obj V₂, ψ₂⟩ : TotalMaps) ⟶ y)
    (hn_mid : n_mid = α_k ≫ α₁)
    (n : (⟨(trivialTorsorFunctor G).obj V₂, ψ₂⟩ : TotalMaps) ⟶ y)
    (hn : n = t₂ ≫ n_mid)
    (hb : n.base = α₂.base)
    {l₁ l₂ : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)} (a : l₁ ⟶ l₂)
    (f₁ : ((trivialTorsorFunctor G).obj V₁).base ⟶ l₁.base.base.unop)
    (f₂ : ((trivialTorsorFunctor G).obj V₂).base ⟶ l₂.base.base.unop)
    (hf_comm : α_k.base.base ≫ f₁ = f₂ ≫ a.base.base.unop)
    (τ₁ : (trivialPointValues G F (torsorTotalSpace G)
        (d := (trivialTorsorFunctor G).obj V₁) ψ₁).obj (unit V₁) ⟶
      (trivialPointValues G F (torsorTotalSpace G) y.fiber).obj l₁)
    (τ₂ : (trivialPointValues G F (torsorTotalSpace G)
        (d := (trivialTorsorFunctor G).obj V₂) ψ₂).obj (unit V₂) ⟶
      (trivialPointValues G F (torsorTotalSpace G) y.fiber).obj l₂)
    (f_L : (trivialPointValues G F (torsorTotalSpace G)
        (d := (trivialTorsorFunctor G).obj V₁) ψ₁).obj (unit V₁) ⟶
      (trivialPointValues G F (torsorTotalSpace G)
        (d := (trivialTorsorFunctor G).obj V₂) ψ₂).obj (unit V₂))
    (m : unit V₁ ⟶ imageLabel α_k.base (unit V₂))
    (hm_base : m.base.base = α_k.base.base.op)
    (hrel_k : f_L ≫ trivialPointMap G F (torsorTotalSpace G) α_k (unit V₂) =
      (trivialPointValues G F (torsorTotalSpace G)
        (d := (trivialTorsorFunctor G).obj V₁) ψ₁).map m)
    (hconj : f_L ≫ τ₂ = τ₁ ≫ (trivialPointValues G F (torsorTotalSpace G) y.fiber).map a)
    (ht₂ : SendsUnit t₂ (unit V₂) (𝟙 _) (𝟙 _))
    (hα₁ : SendsUnit α₁ l₁ f₁ τ₁)
    (hα₂ : SendsUnit α₂ l₂ f₂ τ₂) :
    n = α₂ := by
  obtain ⟨ε_t, hε_t, e_t⟩ := (sendsUnit_iff _ _ _ _).mp ht₂
  rw [Category.id_comp] at e_t
  obtain ⟨ε₁, hε₁, e₁⟩ := (sendsUnit_iff _ _ _ _).mp hα₁
  obtain ⟨ε₂, hε₂, e₂⟩ := (sendsUnit_iff _ _ _ _).mp hα₂
  exact trivialTorsorArrow_ext hF n α₂ hb
    (comp_triple_left_pointMap_generic G hF (torsorTotalSpace G) t₂ α_k α₁ α₂ n_mid hn_mid n hn hb
      (unit V₁) (unit V₂) a (labels_ext_core G y.base) α_k.base.base f₁ f₂ hf_comm
      τ₁ τ₂ f_L m hm_base hrel_k hconj ε_t hε_t e_t ε₁ hε₁ e₁ ε₂ hε₂ e₂)

/-- Core triple-composition cancellation lemma for `α_k ≫ (α₁ ≫ Em) = α₂` in `TotalMaps`. -/
theorem comp_triple_right_cancel_eq
    (hF : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    {V₁ V₂ : Over S} {ψ₁ : Maps V₁} {ψ₂ : Maps V₂} {y₁ y₂ : TotalMaps}
    (α_k : (⟨(trivialTorsorFunctor G).obj V₂, ψ₂⟩ : TotalMaps) ⟶
      ⟨(trivialTorsorFunctor G).obj V₁, ψ₁⟩)
    (α₁ : (⟨(trivialTorsorFunctor G).obj V₁, ψ₁⟩ : TotalMaps) ⟶ y₁)
    (Em : y₁ ⟶ y₂)
    (α₂ : (⟨(trivialTorsorFunctor G).obj V₂, ψ₂⟩ : TotalMaps) ⟶ y₂)
    (n_mid : (⟨(trivialTorsorFunctor G).obj V₁, ψ₁⟩ : TotalMaps) ⟶ y₂)
    (hn_mid : n_mid = α₁ ≫ Em)
    (n : (⟨(trivialTorsorFunctor G).obj V₂, ψ₂⟩ : TotalMaps) ⟶ y₂)
    (hn : n = α_k ≫ n_mid)
    (hb : n.base = α₂.base)
    (l₁ : SchemeActionLabels G ((torsorTotalSpace G).obj y₁.base))
    (f₁ : ((trivialTorsorFunctor G).obj V₁).base ⟶ l₁.base.base.unop)
    (f₂ : ((trivialTorsorFunctor G).obj V₂).base ⟶ (imageLabel Em.base l₁).base.base.unop)
    (hf_comm : α_k.base.base ≫ f₁ = f₂)
    (τ₁ : (trivialPointValues G F (torsorTotalSpace G)
        (d := (trivialTorsorFunctor G).obj V₁) ψ₁).obj (unit V₁) ⟶
      (trivialPointValues G F (torsorTotalSpace G) y₁.fiber).obj l₁)
    (τ₂ : (trivialPointValues G F (torsorTotalSpace G)
        (d := (trivialTorsorFunctor G).obj V₂) ψ₂).obj (unit V₂) ⟶
      (trivialPointValues G F (torsorTotalSpace G) y₂.fiber).obj (imageLabel Em.base l₁))
    (f_L : (trivialPointValues G F (torsorTotalSpace G)
        (d := (trivialTorsorFunctor G).obj V₁) ψ₁).obj (unit V₁) ⟶
      (trivialPointValues G F (torsorTotalSpace G)
        (d := (trivialTorsorFunctor G).obj V₂) ψ₂).obj (unit V₂))
    (m : unit V₁ ⟶ imageLabel α_k.base (unit V₂))
    (hm_base : m.base.base = α_k.base.base.op)
    (hrel_k : f_L ≫ trivialPointMap G F (torsorTotalSpace G) α_k (unit V₂) =
      (trivialPointValues G F (torsorTotalSpace G)
        (d := (trivialTorsorFunctor G).obj V₁) ψ₁).map m)
    (hconj : f_L ≫ τ₂ = τ₁ ≫ trivialPointMap G F (torsorTotalSpace G) Em l₁)
    (hα₁ : SendsUnit α₁ l₁ f₁ τ₁)
    (hα₂ : SendsUnit α₂ (imageLabel Em.base l₁) f₂ τ₂) :
    n = α₂ := by
  obtain ⟨ε₁, hε₁, e₁⟩ := (sendsUnit_iff _ _ _ _).mp hα₁
  obtain ⟨ε₂, hε₂, e₂⟩ := (sendsUnit_iff _ _ _ _).mp hα₂
  exact trivialTorsorArrow_ext hF n α₂ hb
    (comp_triple_right_pointMap_generic G hF (torsorTotalSpace G) α_k α₁ Em α₂ n_mid hn_mid n hn hb
      (unit V₁) (unit V₂) l₁ (labels_ext_core G y₂.base) α_k.base.base f₁ f₂ hf_comm
      τ₁ τ₂ f_L m hm_base hrel_k hconj ε₁ hε₁ e₁ ε₂ hε₂ e₂)

end HodgeAtoms.Stack
