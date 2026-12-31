module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.square_category
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_object_site_public.schemeObjectSite
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import Mathlib.CategoryTheory.WithTerminal.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.square_category.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_is_algebraic_space
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_fst_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.chart_fibre_presheaf_is_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Yoneda

/-!
# Overlap squares for an adapted cover of a morphism of algebraic spaces

For two squares `W₀, W₁` in the square category `Sq(c)` of a morphism `c : X₁ ⟶ X₂` of algebraic
spaces, together with morphisms `t₀ : p₂(W₀) ⟶ U₀` and `t₁ : p₂(W₁) ⟶ U₁` into charts of `X₂`,
construct the product square `W₀ × W₁` with its two projections to `W₀` and `W₁` and its
induced morphism `p₂(W₀ × W₁) ⟶ U₀ × U₁` compatible with both projections. Also package this
directly for the `Fin 2`-indexed products in `WithTerminal (Charts Xᵢ)` used by the Čech complex.
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v w₁ w₂

attribute [local instance] CategoryTheory.uliftCategory

set_option quotPrecheck false

local notation "Charts" X => InducedCategory
  (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
  (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)

/-- A `Fin 2`-indexed product of objects in `WithTerminal C` coming from `C` is represented by
an object of `C` whose projections form a binary product limit cone in `C`. -/
theorem exists_withTerminal_pair_binaryFan
    {C : Type u} [Category.{v} C] [HasFiniteProducts (WithTerminal C)]
    (f : Fin 2 → C) :
    ∃ (Q : C)
      (hQ : WithTerminal.of Q = ∏ᶜ fun j : Fin 2 => WithTerminal.incl.obj (f j))
      (π₀ : Q ⟶ f 0) (π₁ : Q ⟶ f 1),
      WithTerminal.incl.map π₀ =
        eqToHom hQ ≫ Pi.π (fun j : Fin 2 => WithTerminal.incl.obj (f j)) 0 ∧
      WithTerminal.incl.map π₁ =
        eqToHom hQ ≫ Pi.π (fun j : Fin 2 => WithTerminal.incl.obj (f j)) 1 ∧
      Nonempty (IsLimit (BinaryFan.mk π₀ π₁)) := by
  let F : Fin 2 → WithTerminal C := fun j => WithTerminal.incl.obj (f j)
  have hne : ∃ Q : C, WithTerminal.of Q = ∏ᶜ F := by
    cases hP : (∏ᶜ F) with
    | star =>
      exact False.elim (WithTerminal.false_of_from_star (eqToHom hP.symm ≫ Pi.π F 0))
    | of Q =>
      exact ⟨Q, rfl⟩
  obtain ⟨Q, hQ⟩ := hne
  let π₀ : Q ⟶ f 0 := WithTerminal.down (eqToHom hQ ≫ Pi.π F 0)
  let π₁ : Q ⟶ f 1 := WithTerminal.down (eqToHom hQ ≫ Pi.π F 1)
  have hπ₀ : WithTerminal.incl.map π₀ = eqToHom hQ ≫ Pi.π F 0 := rfl
  have hπ₁ : WithTerminal.incl.map π₁ = eqToHom hQ ≫ Pi.π F 1 := rfl
  let liftFan : ∀ {T : C} (_ : T ⟶ f 0) (_ : T ⟶ f 1), WithTerminal.of T ⟶ ∏ᶜ F :=
    fun {T} g₀ g₁ => Pi.lift (f := F) (fun j : Fin 2 => match j with
      | ⟨0, _⟩ => WithTerminal.incl.map g₀
      | ⟨1, _⟩ => WithTerminal.incl.map g₁)
  refine ⟨Q, hQ, π₀, π₁, hπ₀, hπ₁, ⟨?_⟩⟩
  refine BinaryFan.IsLimit.mk (BinaryFan.mk π₀ π₁)
    (fun {T} g₀ g₁ => WithTerminal.down (liftFan g₀ g₁ ≫ eqToHom hQ.symm))
    ?_ ?_ ?_
  · intro T g₀ g₁
    have h : WithTerminal.incl.map (WithTerminal.down (liftFan g₀ g₁ ≫ eqToHom hQ.symm) ≫ π₀) =
        WithTerminal.incl.map g₀ := by
      rw [Functor.map_comp, hπ₀]
      change (liftFan g₀ g₁ ≫ eqToHom hQ.symm) ≫ eqToHom hQ ≫ Pi.π F 0 = _
      rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      simp [liftFan]
    exact congrArg WithTerminal.down h
  · intro T g₀ g₁
    have h : WithTerminal.incl.map (WithTerminal.down (liftFan g₀ g₁ ≫ eqToHom hQ.symm) ≫ π₁) =
        WithTerminal.incl.map g₁ := by
      rw [Functor.map_comp, hπ₁]
      change (liftFan g₀ g₁ ≫ eqToHom hQ.symm) ≫ eqToHom hQ ≫ Pi.π F 1 = _
      rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      simp [liftFan]
    exact congrArg WithTerminal.down h
  · intro T g₀ g₁ m hm₀ hm₁
    change m ≫ π₀ = g₀ at hm₀
    change m ≫ π₁ = g₁ at hm₁
    have h : WithTerminal.incl.map m = liftFan g₀ g₁ ≫ eqToHom hQ.symm := by
      rw [← cancel_mono (eqToHom hQ)]
      rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      apply Pi.hom_ext
      intro j
      fin_cases j
      · change (WithTerminal.incl.map m ≫ eqToHom hQ) ≫ Pi.π F 0 = liftFan g₀ g₁ ≫ Pi.π F 0
        rw [Category.assoc, ← hπ₀, ← Functor.map_comp, hm₀]
        simp [liftFan]
      · change (WithTerminal.incl.map m ≫ eqToHom hQ) ≫ Pi.π F 1 = liftFan g₀ g₁ ≫ Pi.π F 1
        rw [Category.assoc, ← hπ₁, ← Functor.map_comp, hm₁]
        simp [liftFan]
    exact congrArg WithTerminal.down h

/-- Given two squares `W₀, W₁` in `Sq(c)` with target-chart maps `t₀ : p₂(W₀) ⟶ U₀` and
`t₁ : p₂(W₁) ⟶ U₁`, a source chart `P₁` with projections `π₁₀, π₁₁` to `p₁(W₀), p₁(W₁)`, a
binary product `(Q₂, q₂₀, q₂₁)` of `p₂(W₀), p₂(W₁)`, and a binary product `(P₂, π₂₀, π₂₁)`
of `U₀, U₁`, there exist a product square `W₁₂` in `Sq(c)` with projections `m₀ : W₁₂ ⟶ W₀`,
`m₁ : W₁₂ ⟶ W₁` and a site morphism `t₁₂ : p₂(W₁₂) ⟶ P₂` compatible with both projections. -/
theorem exists_product_square_overlap
    {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    (W₀ W₁ : (inverseImageSquareCategory X₁ X₂ c).1)
    {P₁ : Charts X₁}
    (π₁₀ : P₁ ⟶ (inverseImageSquareCategory X₁ X₂ c).2.1.obj W₀)
    (π₁₁ : P₁ ⟶ (inverseImageSquareCategory X₁ X₂ c).2.1.obj W₁)
    {Q₂ : Charts X₂}
    (q₂₀ : Q₂ ⟶ (inverseImageSquareCategory X₁ X₂ c).2.2.obj W₀)
    (q₂₁ : Q₂ ⟶ (inverseImageSquareCategory X₁ X₂ c).2.2.obj W₁)
    (hQ₂ : IsLimit (BinaryFan.mk q₂₀ q₂₁))
    {U₀ U₁ : Charts X₂}
    (t₀ : (inverseImageSquareCategory X₁ X₂ c).2.2.obj W₀ ⟶ U₀)
    (t₁ : (inverseImageSquareCategory X₁ X₂ c).2.2.obj W₁ ⟶ U₁)
    {P₂ : Charts X₂}
    (π₂₀ : P₂ ⟶ U₀) (π₂₁ : P₂ ⟶ U₁)
    (hP₂ : IsLimit (BinaryFan.mk π₂₀ π₂₁)) :
    ∃ (W₁₂ : (inverseImageSquareCategory X₁ X₂ c).1)
      (h₁ : (inverseImageSquareCategory X₁ X₂ c).2.1.obj W₁₂ = P₁)
      (h₂ : (inverseImageSquareCategory X₁ X₂ c).2.2.obj W₁₂ = Q₂)
      (m₀ : W₁₂ ⟶ W₀) (m₁ : W₁₂ ⟶ W₁)
      (t₁₂ : (inverseImageSquareCategory X₁ X₂ c).2.2.obj W₁₂ ⟶ P₂),
      (inverseImageSquareCategory X₁ X₂ c).2.1.map m₀ = eqToHom h₁ ≫ π₁₀ ∧
      (inverseImageSquareCategory X₁ X₂ c).2.1.map m₁ = eqToHom h₁ ≫ π₁₁ ∧
      (inverseImageSquareCategory X₁ X₂ c).2.2.map m₀ = eqToHom h₂ ≫ q₂₀ ∧
      (inverseImageSquareCategory X₁ X₂ c).2.2.map m₁ = eqToHom h₂ ≫ q₂₁ ∧
      t₁₂ ≫ π₂₀ = (inverseImageSquareCategory X₁ X₂ c).2.2.map m₀ ≫ t₀ ∧
      t₁₂ ≫ π₂₁ = (inverseImageSquareCategory X₁ X₂ c).2.2.map m₁ ≫ t₁ := by
  let V₀ : Charts X₂ := (inverseImageSquareCategory X₁ X₂ c).2.2.obj W₀
  let V₁ : Charts X₂ := (inverseImageSquareCategory X₁ X₂ c).2.2.obj W₁
  have hDM₂ : IsDeligneMumford (ofAlgSpace X₂) := algebraicSpace_isDeligneMumford X₂
  have hetale_v : ∀ {X : AlgSpace.{u}} {A B : Charts X} (h : A ⟶ B),
      (EtaleSiteHom.φ h.hom).hom ≫ homOfStrongTrans B.object.v =
        homOfStrongTrans A.object.v := by
    intro X A B h
    have h1 := homOfStrongTrans_functorial.2.2 h.hom.iso
    have h2 := homOfStrongTrans_functorial.2.1
      (Pseudofunctor.ofPresheafMap (EtaleSiteHom.φ h.hom).hom) B.object.v
    have h3 : homOfStrongTrans (Pseudofunctor.ofPresheafMap (EtaleSiteHom.φ h.hom).hom) =
        (EtaleSiteHom.φ h.hom).hom := by
      ext S x
      rfl
    exact (congrArg (· ≫ homOfStrongTrans B.object.v) h3.symm).trans (h2.symm.trans h1.symm)
  -- Build the concrete fibre-product chart `P_fibre` of `V₀` and `V₁` and identify `Q₂ ≅ P_fibre`.
  have hW := chartFibrePresheaf_isAlgebraicSpace (ofAlgSpace X₂) hDM₂ V₀.object V₁.object
  have hv := compositionRepresentableEtale _ _
    ((isEtaleSpaceHom_iff _).1 (chartFibreFst_isEtale V₀.object V₁.object hW)) V₀.object.isEtale
  have hrepr : (chartFibrePresheaf V₀.object V₁.object).IsRepresentable := by
    let α : V₀.object.V.obj ⟶ X₂.obj := homOfStrongTrans V₀.object.v
    let β : V₁.object.V.obj ⟶ X₂.obj := homOfStrongTrans V₁.object.v
    let fA : yoneda.obj V₀.U ⟶ X₂.obj := V₀.chart.inv.hom ≫ α
    let fB : yoneda.obj V₁.U ⟶ X₂.obj := V₁.chart.inv.hom ≫ β
    have hfA : yoneda.relativelyRepresentable fA :=
      X₂.property.representableDiagonal.relativelyRepresentable fA
    obtain ⟨W, _, _, hpb⟩ := hfA fB
    exact isRepresentable_of_natIso (yoneda.obj W)
      ((chartFibrePresheaf_isPullback V₀ V₁).isoIsPullback
        (yoneda.obj V₀.U) (yoneda.obj V₁.U) hpb).symm
  let F := chartFibrePresheaf V₀.object V₁.object
  let P_fibre : Charts X₂ :=
    { object := chartFibreObject hW hv
      U := F.reprX
      chart :=
        { hom := ObjectProperty.homMk F.reprW.inv
          inv := ObjectProperty.homMk F.reprW.hom
          hom_inv_id := InducedCategory.hom_ext F.reprW.inv_hom_id
          inv_hom_id := InducedCategory.hom_ext F.reprW.hom_inv_id } }
  let pf₀ : P_fibre ⟶ V₀ := InducedCategory.homMk (chartFibreProj₁ hW hv)
  let pf₁ : P_fibre ⟶ V₁ := InducedCategory.homMk (chartFibreProj₂ hW hv)
  let incl := inducedFunctor
    (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor => A.object)
  have hP_fibre_lim : IsLimit (BinaryFan.mk pf₀ pf₁) :=
    isLimitOfReflectsOfMapIsLimit incl pf₀ pf₁ (by
      dsimp only [incl, pf₀, pf₁]
      exact chartFibreIsLimit hW hv)
  let e : Q₂ ≅ P_fibre := IsLimit.conePointUniqueUpToIso hQ₂ hP_fibre_lim
  have he₀ : e.inv ≫ q₂₀ = pf₀ :=
    IsLimit.conePointUniqueUpToIso_inv_comp hQ₂ hP_fibre_lim ⟨WalkingPair.left⟩
  have he₁ : e.inv ≫ q₂₁ = pf₁ :=
    IsLimit.conePointUniqueUpToIso_inv_comp hQ₂ hP_fibre_lim ⟨WalkingPair.right⟩
  -- Construct the underlying morphism `P₁.object.V ⟶ Q₂.object.V` via `chartFibrePresheaf_isPullback`.
  let α₀ : P₁.object.V.obj ⟶ V₀.object.V.obj := (EtaleSiteHom.φ π₁₀.hom).hom ≫ W₀.obj.hom.hom
  let α₁ : P₁.object.V.obj ⟶ V₁.object.V.obj := (EtaleSiteHom.φ π₁₁.hom).hom ≫ W₁.obj.hom.hom
  have hW₀_eq : W₀.obj.hom.hom ≫ homOfStrongTrans V₀.object.v =
      homOfStrongTrans W₀.obj.left.object.v ≫ c.hom := by
    ext T x
    exact W₀.property T x
  have hW₁_eq : W₁.obj.hom.hom ≫ homOfStrongTrans V₁.object.v =
      homOfStrongTrans W₁.obj.left.object.v ≫ c.hom := by
    ext T x
    exact W₁.property T x
  have hα₀_v : α₀ ≫ homOfStrongTrans V₀.object.v = homOfStrongTrans P₁.object.v ≫ c.hom :=
    (Category.assoc (EtaleSiteHom.φ π₁₀.hom).hom W₀.obj.hom.hom (homOfStrongTrans V₀.object.v)).trans
      ((congrArg ((EtaleSiteHom.φ π₁₀.hom).hom ≫ ·) hW₀_eq).trans
        ((Category.assoc (EtaleSiteHom.φ π₁₀.hom).hom (homOfStrongTrans W₀.obj.left.object.v) c.hom).symm.trans
          (congrArg (· ≫ c.hom) (hetale_v π₁₀))))
  have hα₁_v : α₁ ≫ homOfStrongTrans V₁.object.v = homOfStrongTrans P₁.object.v ≫ c.hom :=
    (Category.assoc (EtaleSiteHom.φ π₁₁.hom).hom W₁.obj.hom.hom (homOfStrongTrans V₁.object.v)).trans
      ((congrArg ((EtaleSiteHom.φ π₁₁.hom).hom ≫ ·) hW₁_eq).trans
        ((Category.assoc (EtaleSiteHom.φ π₁₁.hom).hom (homOfStrongTrans W₁.obj.left.object.v) c.hom).symm.trans
          (congrArg (· ≫ c.hom) (hetale_v π₁₁))))
  have hV₀_id : V₀.chart.hom.hom ≫ V₀.chart.inv.hom = 𝟙 V₀.object.V.obj :=
    ObjectProperty.isoHom_inv_id_hom V₀.chart
  have hV₁_id : V₁.chart.hom.hom ≫ V₁.chart.inv.hom = 𝟙 V₁.object.V.obj :=
    ObjectProperty.isoHom_inv_id_hom V₁.chart
  have hcompat :
      (α₀ ≫ V₀.chart.hom.hom) ≫ (V₀.chart.inv.hom ≫ homOfStrongTrans V₀.object.v) =
        (α₁ ≫ V₁.chart.hom.hom) ≫ (V₁.chart.inv.hom ≫ homOfStrongTrans V₁.object.v) := by
    rw [Category.assoc, ← Category.assoc V₀.chart.hom.hom, hV₀_id, Category.id_comp,
      Category.assoc, ← Category.assoc V₁.chart.hom.hom, hV₁_id, Category.id_comp,
      hα₀_v, hα₁_v]
  have hpb := chartFibrePresheaf_isPullback V₀ V₁
  let m : P₁.object.V.obj ⟶ chartFibrePresheaf V₀.object V₁.object :=
    hpb.lift (α₀ ≫ V₀.chart.hom.hom) (α₁ ≫ V₁.chart.hom.hom) hcompat
  have hm₀ : m ≫ chartFibreFst V₀.object V₁.object = α₀ := by
    have h := congrArg (· ≫ V₀.chart.inv.hom)
      (hpb.lift_fst (α₀ ≫ V₀.chart.hom.hom) (α₁ ≫ V₁.chart.hom.hom) hcompat)
    rw [Category.assoc, Category.assoc, hV₀_id, Category.comp_id,
      Category.assoc, hV₀_id, Category.comp_id] at h
    exact h
  have hm₁ : m ≫ chartFibreSnd V₀.object V₁.object = α₁ := by
    have h := congrArg (· ≫ V₁.chart.inv.hom)
      (hpb.lift_snd (α₀ ≫ V₀.chart.hom.hom) (α₁ ≫ V₁.chart.hom.hom) hcompat)
    rw [Category.assoc, Category.assoc, hV₁_id, Category.comp_id,
      Category.assoc, hV₁_id, Category.comp_id] at h
    exact h
  let s : P₁.object.V ⟶ Q₂.object.V :=
    (ObjectProperty.homMk m : P₁.object.V ⟶ P_fibre.object.V) ≫ EtaleSiteHom.φ e.inv.hom
  have hw₀ : EtaleSiteHom.φ π₁₀.hom ≫ W₀.obj.hom = s ≫ EtaleSiteHom.φ q₂₀.hom := by
    apply ObjectProperty.hom_ext
    have hproj : (EtaleSiteHom.φ e.inv.hom).hom ≫ (EtaleSiteHom.φ q₂₀.hom).hom =
        chartFibreFst V₀.object V₁.object := by
      change (EtaleSiteHom.φ (e.inv ≫ q₂₀).hom).hom = _
      rw [he₀]
      rfl
    exact hm₀.symm.trans (congrArg (m ≫ ·) hproj.symm)
  have hw₁ : EtaleSiteHom.φ π₁₁.hom ≫ W₁.obj.hom = s ≫ EtaleSiteHom.φ q₂₁.hom := by
    apply ObjectProperty.hom_ext
    have hproj : (EtaleSiteHom.φ e.inv.hom).hom ≫ (EtaleSiteHom.φ q₂₁.hom).hom =
        chartFibreSnd V₀.object V₁.object := by
      change (EtaleSiteHom.φ (e.inv ≫ q₂₁).hom).hom = _
      rw [he₁]
      rfl
    exact hm₁.symm.trans (congrArg (m ≫ ·) hproj.symm)
  have hs : s.hom ≫ homOfStrongTrans Q₂.object.v = homOfStrongTrans P₁.object.v ≫ c.hom := by
    have hw₀' : s.hom ≫ (EtaleSiteHom.φ q₂₀.hom).hom = α₀ := by
      exact (congrArg (fun f : P₁.object.V ⟶ V₀.object.V => f.hom) hw₀).symm
    calc
      s.hom ≫ homOfStrongTrans Q₂.object.v
          = s.hom ≫ ((EtaleSiteHom.φ q₂₀.hom).hom ≫ homOfStrongTrans V₀.object.v) := by
            rw [hetale_v q₂₀]
      _ = (s.hom ≫ (EtaleSiteHom.φ q₂₀.hom).hom) ≫ homOfStrongTrans V₀.object.v :=
            (Category.assoc _ _ _).symm
      _ = α₀ ≫ homOfStrongTrans V₀.object.v := by rw [hw₀']
      _ = homOfStrongTrans P₁.object.v ≫ c.hom := hα₀_v
  let W₁₂ : (inverseImageSquareCategory X₁ X₂ c).1 := inverseImageSquareMk c P₁ Q₂ s hs
  have h₁ : (inverseImageSquareCategory X₁ X₂ c).2.1.obj W₁₂ = P₁ :=
    inverseImageSquareMk_fst c P₁ Q₂ s hs
  have h₂ : (inverseImageSquareCategory X₁ X₂ c).2.2.obj W₁₂ = Q₂ :=
    inverseImageSquareMk_snd c P₁ Q₂ s hs
  let m₀ : W₁₂ ⟶ W₀ := inverseImageSquareHomMk c π₁₀ q₂₀ hw₀
  let m₁ : W₁₂ ⟶ W₁ := inverseImageSquareHomMk c π₁₁ q₂₁ hw₁
  have hm₀_fst : (inverseImageSquareCategory X₁ X₂ c).2.1.map m₀ = eqToHom h₁ ≫ π₁₀ :=
    inverseImageSquareHomMk_fst_map c π₁₀ q₂₀ hw₀
  have hm₁_fst : (inverseImageSquareCategory X₁ X₂ c).2.1.map m₁ = eqToHom h₁ ≫ π₁₁ :=
    inverseImageSquareHomMk_fst_map c π₁₁ q₂₁ hw₁
  have hm₀_snd : (inverseImageSquareCategory X₁ X₂ c).2.2.map m₀ = eqToHom h₂ ≫ q₂₀ :=
    inverseImageSquareHomMk_snd_map c π₁₀ q₂₀ hw₀
  have hm₁_snd : (inverseImageSquareCategory X₁ X₂ c).2.2.map m₁ = eqToHom h₂ ≫ q₂₁ :=
    inverseImageSquareHomMk_snd_map c π₁₁ q₂₁ hw₁
  let t₁₂ : (inverseImageSquareCategory X₁ X₂ c).2.2.obj W₁₂ ⟶ P₂ :=
    eqToHom h₂ ≫ hP₂.lift (BinaryFan.mk (q₂₀ ≫ t₀) (q₂₁ ≫ t₁))
  have hfac₀ : hP₂.lift (BinaryFan.mk (q₂₀ ≫ t₀) (q₂₁ ≫ t₁)) ≫ π₂₀ = q₂₀ ≫ t₀ :=
    hP₂.fac (BinaryFan.mk (q₂₀ ≫ t₀) (q₂₁ ≫ t₁)) ⟨WalkingPair.left⟩
  have hfac₁ : hP₂.lift (BinaryFan.mk (q₂₀ ≫ t₀) (q₂₁ ≫ t₁)) ≫ π₂₁ = q₂₁ ≫ t₁ :=
    hP₂.fac (BinaryFan.mk (q₂₀ ≫ t₀) (q₂₁ ≫ t₁)) ⟨WalkingPair.right⟩
  refine ⟨W₁₂, h₁, h₂, m₀, m₁, t₁₂, hm₀_fst, hm₁_fst, hm₀_snd, hm₁_snd, ?_, ?_⟩
  · dsimp only [t₁₂]
    rw [Category.assoc, hfac₀, hm₀_snd, Category.assoc]
  · dsimp only [t₁₂]
    rw [Category.assoc, hfac₁, hm₁_snd, Category.assoc]

/-- For a family of squares `W` in `Sq(c)` adapted to a target family `U₂` via `τ` and
`t k : p₂(W k) ⟶ U₂ (τ k)`, and any ordered pair `b : Fin 2 → ι₁`, there exist a product square
`W_b` representing the `Fin 2`-product of `p₁(W (b j))` in `WithTerminal (Charts X₁)`,
projections `m₀ : W_b ⟶ W (b 0)` and `m₁ : W_b ⟶ W (b 1)` in `Sq(c)`, and a site morphism
`t_b : p₂(W_b) ⟶ Q₂` into the chart `Q₂` representing the `Fin 2`-product of `U₂ (τ (b j))` in
`WithTerminal (Charts X₂)`, compatible with both `WithTerminal` product projections. -/
theorem exists_adapted_cover_overlap_square
    {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    [HasFiniteProducts (WithTerminal (Charts X₁))]
    [HasFiniteProducts (WithTerminal (Charts X₂))]
    {ι₁ : Type w₁} {ι₂ : Type w₂}
    (W : ι₁ → (inverseImageSquareCategory X₁ X₂ c).1)
    (U₂ : ι₂ → Charts X₂)
    (τ : ι₁ → ι₂)
    (t : ∀ k, (inverseImageSquareCategory X₁ X₂ c).2.2.obj (W k) ⟶ U₂ (τ k))
    (b : Fin 2 → ι₁) :
    ∃ (W_b : (inverseImageSquareCategory X₁ X₂ c).1)
      (h₁ : WithTerminal.of ((inverseImageSquareCategory X₁ X₂ c).2.1.obj W_b) =
        ∏ᶜ fun j : Fin 2 =>
          WithTerminal.incl.obj ((inverseImageSquareCategory X₁ X₂ c).2.1.obj (W (b j))))
      (Q₂ : Charts X₂)
      (h₂ : WithTerminal.of Q₂ =
        ∏ᶜ fun j : Fin 2 => WithTerminal.incl.obj (U₂ (τ (b j))))
      (m₀ : W_b ⟶ W (b 0)) (m₁ : W_b ⟶ W (b 1))
      (t_b : (inverseImageSquareCategory X₁ X₂ c).2.2.obj W_b ⟶ Q₂),
      WithTerminal.incl.map ((inverseImageSquareCategory X₁ X₂ c).2.1.map m₀) =
        eqToHom h₁ ≫
          Pi.π (fun j : Fin 2 =>
            WithTerminal.incl.obj ((inverseImageSquareCategory X₁ X₂ c).2.1.obj (W (b j)))) 0 ∧
      WithTerminal.incl.map ((inverseImageSquareCategory X₁ X₂ c).2.1.map m₁) =
        eqToHom h₁ ≫
          Pi.π (fun j : Fin 2 =>
            WithTerminal.incl.obj ((inverseImageSquareCategory X₁ X₂ c).2.1.obj (W (b j)))) 1 ∧
      WithTerminal.incl.map t_b ≫ eqToHom h₂ ≫
          Pi.π (fun j : Fin 2 => WithTerminal.incl.obj (U₂ (τ (b j)))) 0 =
        WithTerminal.incl.map
          ((inverseImageSquareCategory X₁ X₂ c).2.2.map m₀ ≫ t (b 0)) ∧
      WithTerminal.incl.map t_b ≫ eqToHom h₂ ≫
          Pi.π (fun j : Fin 2 => WithTerminal.incl.obj (U₂ (τ (b j)))) 1 =
        WithTerminal.incl.map
          ((inverseImageSquareCategory X₁ X₂ c).2.2.map m₁ ≫ t (b 1)) := by
  obtain ⟨P₁, hP₁, π₁₀, π₁₁, hπ₁₀, hπ₁₁, -⟩ :=
    exists_withTerminal_pair_binaryFan (fun j : Fin 2 =>
      (inverseImageSquareCategory X₁ X₂ c).2.1.obj (W (b j)))
  obtain ⟨V₂, -, q₂₀, q₂₁, -, -, ⟨hV₂_lim⟩⟩ :=
    exists_withTerminal_pair_binaryFan (fun j : Fin 2 =>
      (inverseImageSquareCategory X₁ X₂ c).2.2.obj (W (b j)))
  obtain ⟨Q₂, hQ₂, π₂₀, π₂₁, hπ₂₀, hπ₂₁, ⟨hQ₂_lim⟩⟩ :=
    exists_withTerminal_pair_binaryFan (fun j : Fin 2 => U₂ (τ (b j)))
  obtain ⟨W_b, hfst, _, m₀, m₁, t_b, hm₀_fst, hm₁_fst, _, _, ht₀, ht₁⟩ :=
    exists_product_square_overlap c (W (b 0)) (W (b 1))
      π₁₀ π₁₁ q₂₀ q₂₁ hV₂_lim (t (b 0)) (t (b 1)) π₂₀ π₂₁ hQ₂_lim
  have h₁ : WithTerminal.of ((inverseImageSquareCategory X₁ X₂ c).2.1.obj W_b) =
      ∏ᶜ fun j : Fin 2 =>
        WithTerminal.incl.obj ((inverseImageSquareCategory X₁ X₂ c).2.1.obj (W (b j))) :=
    (congrArg WithTerminal.of hfst).trans hP₁
  have heq : ∀ {A B : Charts X₁} (h : A = B) {Z : WithTerminal (Charts X₁)}
      (h' : WithTerminal.of B = Z),
      WithTerminal.incl.map (eqToHom h) ≫ eqToHom h' =
        eqToHom ((congrArg WithTerminal.of h).trans h') := by
    rintro _ _ rfl _ h'
    simp
  refine ⟨W_b, h₁, Q₂, hQ₂, m₀, m₁, t_b, ?_, ?_, ?_, ?_⟩
  · rw [hm₀_fst, Functor.map_comp, hπ₁₀, ← Category.assoc, heq hfst hP₁]
  · rw [hm₁_fst, Functor.map_comp, hπ₁₁, ← Category.assoc, heq hfst hP₁]
  · rw [← hπ₂₀, ← Functor.map_comp, ht₀]
  · rw [← hπ₂₁, ← Functor.map_comp, ht₁]

end HodgeAtoms.Stack
