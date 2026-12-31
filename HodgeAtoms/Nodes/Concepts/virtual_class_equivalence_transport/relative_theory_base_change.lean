module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.prestable_geometric_stack_fibres
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.nodal_inputs_slice
public import HodgeAtoms.Nodes.Concepts.relative_dm_cotangent_change_base_map
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_etale_relative_base.relative_dm_cotangent_etale_base
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.fibre_product_lift_etale
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cotangent_morphism_descent_on_square.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_base_change.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.composite_unique
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.nodal_scheme_charts_proper_flat_fp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.base_transport
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.realization_comparison
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.smooth_target_compare
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.trace_pair_same

public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.projection_iso



public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.smooth_target_square
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.smooth_target_atlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_etale
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bfExtensionCriterionAffineLocalHomology.descent
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility

import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.descent_is_iso
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.relative_theory_base_change_helpers

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory Bicategory
open CategoryTheory.Sheaf
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack
open scoped Bicategory MonoidalCategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

universe u

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "Oet[" X "]" => ringCatSheaf (Ring[X])
local notation "D[" X "]" => DerivedCategory (Mod[X])
local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z
local notation "StMap" p:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map p)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

attribute [local instance] _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

-- Do not unfold composition to the model of the localization.
attribute [local irreducible] instCategoryDerivedCategory

-- Allow the two presentations of a represented scheme to compare at
-- instance transparency inside the final diagram.
attribute [local instance_reducible] schemeStack AlgSpace.ofScheme



private lemma isIso_relativeDmCotangentDescent_ofSmoothAtlas
    {X X' S S' : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    (f : St X ⟶ St S) (f' : St X' ⟶ St S')
    (g : StackInGroupoids.Hom X' X) (hg : g.IsFiberwiseEquiv)
    (h : StackInGroupoids.Hom S' S) (hh : h.IsFiberwiseEquiv)
    (e : (g ≫ f : St X' ⟶ St S) ≅ f' ≫ h)
    (a : SmoothAtlas S.toSchPseudofunctor) (a' : SmoothAtlas S'.toSchPseudofunctor) :
    IsIso (RelativeDmCotangentDescent hX hX' hS hS' f f' g h e
      (RelativeDmCotangentPresentation.ofSmoothAtlas (f := f) hX hS a)
      (RelativeDmCotangentPresentation.ofSmoothAtlas (f := f') hX' hS' a')).val :=
  isIso_relativeDmCotangentDescent_of_equiv hX hX' hS hS' f f' g hg h hh e _ _

private lemma exists_traceIso_of_two_traces_same
    {U M : StackInGroupoids.{0}} (π : StackInGroupoids.Hom U M)
    (_s : StackInGroupoids.Hom M (schemeStack (Spec (CommRingCat.of ℂ))))
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    (hUcompact : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology U))
    (hMcompact : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology M))
    (hUdiagonal : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal U)
    (hMdiagonal : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal M)
    (hscheme : ∀ (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) M),
      ∃ (R : SpaceRep π t) (C : Scheme.{0}), Nonempty (R.space ≅ yoneda.obj C))
    (hfibres : HasPrestableGeometricFibres π)
    (hc₁ hc₂ : hasAffineNodalSchemeCharts π)
    {tr₁ : SchemeNodalTraceFamily.{0}} (htr₁ : IsNormalizedSchemeTraceFamily tr₁)
    (system₁ : NodalTraceDescentSystem tr₁)
    {tr₂ : SchemeNodalTraceFamily.{0}} (htr₂ : IsNormalizedSchemeTraceFamily tr₂)
    (system₂ : NodalTraceDescentSystem tr₂)
    (hAdd : (CategoryTheory.Sheaf.moduleDirectImage
        (inducedEtaleRingedToposMorphism π hM hU)).Additive) :
    letI := smallEtaleHasDerivedCategory U
    letI := smallEtaleHasDerivedCategory M
    letI := hAdd
    ∃ b : (DerivedCategory.singleFunctor (Mod[U]) (-1)).obj
          ((NodalTraceDescentSystem.descent (tr := tr₁) system₁ π hU hM hc₁).data.line) ≅
        (DerivedCategory.singleFunctor (Mod[U]) (-1)).obj
          ((NodalTraceDescentSystem.descent (tr := tr₂) system₂ π hU hM hc₂).data.line),
      (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)).map b.hom ≫
        ((NodalTraceDescentSystem.descent (tr := tr₂) system₂ π hU hM hc₂).data.trace ≫
          (etaleDerivedTensorUnitIso M).inv) =
      ((NodalTraceDescentSystem.descent (tr := tr₁) system₁ π hU hM hc₁).data.trace ≫
          (etaleDerivedTensorUnitIso M).inv) := by
  let _ := smallEtaleHasDerivedCategory U
  let _ := smallEtaleHasDerivedCategory M
  let _ := hAdd
  obtain ⟨b, hb, _⟩ := tracePairIso_of_two_traces_same π _s hU hM hUcompact hMcompact
    hUdiagonal hMdiagonal hscheme hfibres hc₁ hc₂ htr₁ system₁ htr₂ system₂ hAdd
  exact ⟨b, hb⟩

private lemma relativePerfectObstructionTheory_isBaseChangeCompatible_of_data
    {X B X' B' V : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom X B} {p' : StackInGroupoids.Hom X' B'}
    {hX : IsDeligneMumford X} {hX' : IsDeligneMumford X'}
    {hB : IsAlgebraicStack B} {hB' : IsAlgebraicStack B'}
    (E : RelativePerfectObstructionTheory p hX hB)
    (E' : RelativePerfectObstructionTheory p' hX' hB')
    (g : StackInGroupoids.Hom X' X) (i : StackInGroupoids.Hom B' B)
    (e : (g ≫ p : X'.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅ p' ≫ i)
    (R : D[V] ⥤ D[X'])
    {K₁ : D[X]} {K₂ : D[X']}
    (p₁ : E.presentation.cotangentObject hX hB ≅ K₁)
    (p₂ : E'.presentation.cotangentObject hX' hB' ≅ K₂)
    {E₁ : D[X]} {E₂ : D[X']}
    (e₁ : DerivedCategory.Q.obj E.resolution ≅ E₁)
    (e₂ : DerivedCategory.Q.obj E'.resolution ≅ E₂)
    (φ₁ : E₁ ⟶ K₁) (φ₂ : E₂ ⟶ K₂)
    (h₁ : e₁.hom ≫ φ₁ = E.morphism ≫ p₁.hom)
    (h₂ : e₂.hom ≫ φ₂ = E'.morphism ≫ p₂.hom)
    {A A' : D[V]}
    (b : (dmStackDerivedPullback g hX hX').obj E₁ ⟶ R.obj A)
    (t : A ⟶ A') (hb : IsIso b) (ht : IsIso t)
    (φ' : R.obj A' ⟶ (dmStackDerivedPullback g hX hX').obj K₁)
    (hbc : (dmStackDerivedPullback g hX hX').map φ₁ = b ≫ R.map t ≫ φ')
    (m : (dmStackDerivedPullback g hX hX').obj K₁ ⟶ K₂)
    (hε : ∃ ε : R.obj A' ≅ E₂, ε.hom ≫ φ₂ = φ' ≫ m)
    (hd : (dmStackDerivedPullback g hX hX').map p₁.hom ≫ m =
      (RelativeDmCotangentDescent hX hX' hB hB' p p' g i e E.presentation E'.presentation).val ≫
        p₂.hom) :
    E.IsBaseChangeCompatible E' g i e := by
  unfold RelativePerfectObstructionTheory.IsBaseChangeCompatible
  set_option backward.isDefEq.respectTransparency true in
    with_reducible_and_instances
      refine compare_realized_arrows_of_base_change
        (C := D[X]) (C' := D[X']) (D := D[V])
        (G := dmStackDerivedPullback g hX hX') R
        E.morphism E'.morphism e₁ e₂ p₁ p₂ φ₁ φ₂ h₁ h₂ b t hb ht φ' hbc m hε _ hd

set_option cleanup.letToHave false in
/-- For stable-map families over possibly different schemes, compatibility
of the target differentials and invertibility of the two cotangent descents
suffice to transport the relative obstruction arrow. -/
theorem StableMapRelativePOTData.isBaseChangeCompatible_of_differential
    {S S₂ : Scheme.{0}} (Y : Over S) (Y₂ : Over S₂)
    [hSmooth : Smooth Y.hom] [hSmooth₂ : Smooth Y₂.hom] (dim₁ dim₂ : ℤ)
    (moduli₁ : StackOver S) (moduli₂ : StackOver S₂)
    (sM : StackInGroupoids.Hom moduli₂.X (schemeStack (Spec (CommRingCat.of ℂ))))
    {B₁ B₂ C₁ C₂ U₁ U₂ : StackInGroupoids.{0}}
    (p₁ : StackInGroupoids.Hom moduli₁.X B₁) (q₁ : StackInGroupoids.Hom C₁ B₁)
    (π₁ : StackInGroupoids.Hom U₁ moduli₁.X) (ρ₁ : StackInGroupoids.Hom U₁ C₁)
    (e₁ : Cell(U₁, B₁; π₁ ≫ p₁, ρ₁ ≫ q₁))
    (p₂ : StackInGroupoids.Hom moduli₂.X B₂) (q₂ : StackInGroupoids.Hom C₂ B₂)
    (π₂ : StackInGroupoids.Hom U₂ moduli₂.X) (ρ₂ : StackInGroupoids.Hom U₂ C₂)
    (e₂ : Cell(U₂, B₂; π₂ ≫ p₂, ρ₂ ≫ q₂))
    {isTarget₁ : StackInGroupoids.Hom C₁ (schemeStack S) →
      StackInGroupoids.Hom U₁ (schemeStack Y.left) → Prop}
    {isTarget₂ : StackInGroupoids.Hom C₂ (schemeStack S₂) →
      StackInGroupoids.Hom U₂ (schemeStack Y₂.left) → Prop}
    (D₁ : StableMapRelativePOTData (U := U₁) Y.hom dim₁ moduli₁ p₁ q₁ π₁ ρ₁ e₁ isTarget₁)
    (D₂ : StableMapRelativePOTData (U := U₂) Y₂.hom dim₂ moduli₂ p₂ q₂ π₂ ρ₂ e₂ isTarget₂)
    (τ : StackInGroupoids.Hom moduli₂.X moduli₁.X)
    (θ : StackInGroupoids.Hom U₂ U₁)
    (i : StackInGroupoids.Hom B₂ B₁)
    (iC : StackInGroupoids.Hom C₂ C₁)
    (sq : TwoCartesianSquareAt (Y := St U₂) π₁ τ θ π₂)
    (c : Cell(moduli₂.X, B₁; τ ≫ p₁, p₂ ≫ i)) (eC : Cell(C₂, B₁; iC ≫ q₁, q₂ ≫ i))
    (eρ : Cell(U₂, C₁; θ ≫ ρ₁, ρ₂ ≫ iC))
    (hpt : ∀ T x,
      (p₁.app T).toFunctor.map (((cartesianSquareCell sq).hom.as.app T).toNatTrans.app x) ≫
          (c.hom.as.app T).toNatTrans.app ((π₂.app T).toFunctor.obj x) ≫
          (i.app T).toFunctor.map ((e₂.hom.as.app T).toNatTrans.app x) =
        (e₁.hom.as.app T).toNatTrans.app ((θ.app T).toFunctor.obj x) ≫
          (q₁.app T).toFunctor.map ((eρ.hom.as.app T).toNatTrans.app x) ≫
          (eC.hom.as.app T).toNatTrans.app ((ρ₂.app T).toFunctor.obj x))
    (hU₂compact : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology U₂))
    (hMcompact : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology moduli₂.X))
    (hU₂diagonal : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal U₂)
    (hMdiagonal : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal moduli₂.X)
    (hscheme₂ : ∀ (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) moduli₂.X),
      ∃ (R : SpaceRep π₂ t) (C : Scheme.{0}), Nonempty (R.space ≅ yoneda.obj C))
    (hfibres₂ : HasPrestableGeometricFibres π₂) :
    let hM₁ := D₁.hM
    let hM₂ := D₂.hM
    let hB₁ := D₁.hB
    let hB₂ := D₂.hB
    let hC₁ := D₁.hC
    let hC₂ := D₂.hC
    let hU₁ := D₁.hU
    let hU₂ := D₂.hU
    let hY : IsDeligneMumford (schemeStack Y.left) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y.left)
    let hB₀ : IsDeligneMumford (schemeStack S) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S)
    let hY₂ : IsDeligneMumford (schemeStack Y₂.left) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y₂.left)
    let hB₀₂ : IsDeligneMumford (schemeStack S₂) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S₂)
    let I₁ := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p₁) hM₁ hB₁ D₁.a
    let I₁' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ₁) hU₁ hC₁ D₁.a'
    let I₂ := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p₂) hM₂ hB₂ D₂.a
    let I₂' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ₂) hU₂ hC₂ D₂.a'
    let J := dmStackDerivedPullback θ hU₁ hU₂
    let m := (RelativeDmCotangentDescent hM₁ hM₂ hB₁ hB₂ p₁ p₂ τ i c I₁ I₂).val
    let l := (RelativeDmCotangentDescent hU₁ hU₂ hC₁ hC₂ ρ₁ ρ₂ θ iC eρ I₁' I₂').val
    let Ω := (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism (schemeStackMap Y.hom) hB₀ hY).structureMap).1
    let Ω₂ := (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism (schemeStackMap Y₂.hom) hB₀₂ hY₂).structureMap).1
    let A₁ := (DerivedCategory.singleFunctor (Mod[U₁]) 0).obj
      (dmModulePullbackObj hY hU₁ D₁.F Ω)
    let A₂ := (DerivedCategory.singleFunctor (Mod[U₂]) 0).obj
      (dmModulePullbackObj hY₂ hU₂ D₂.F Ω₂)
    let d₁ := (smoothTargetRelativeDifferential Y.hom hY hB₀ D₁.aS hU₁ hC₁ ρ₁ D₁.hρ D₁.a'
      D₁.h D₁.F D₁.eF).val
    let d₂ := (smoothTargetRelativeDifferential Y₂.hom hY₂ hB₀₂ D₂.aS hU₂ hC₂ ρ₂ D₂.hρ D₂.a'
      D₂.h D₂.F D₂.eF).val
    IsIso m → IsIso l → (∃ α : J.obj A₁ ≅ A₂, α.hom ≫ d₂ = J.map d₁ ≫ l) →
    D₁.pot.IsBaseChangeCompatible D₂.pot τ i c := by
  intro hM₁ hM₂ hB₁ hB₂ hC₁ hC₂ hU₁ hU₂ hY hB₀ hY₂ hB₀₂ I₁ I₁' I₂ I₂' J m l
    Ω Ω₂ A₁ A₂ d₁ d₂ hm hl hdifferential
  obtain ⟨α, hα⟩ := hdifferential
  have htr₁ := D₁.valid.2.2.2.1
  refine Exists.elim D₁.valid.2.2.2.2.2.2.2.2 fun hbc₁ h₁ => ?_
  refine h₁.elim fun hproj₁ h₁ => ?_
  refine h₁.elim fun hPres₁ h₁ => ?_
  refine h₁.elim fun eE₁ heE₁ => ?_
  have htr₂ := D₂.valid.2.2.2.1
  refine Exists.elim D₂.valid.2.2.2.2.2.2.2.2 fun hbc₂ h₂ => ?_
  refine h₂.elim fun hproj₂ h₂ => ?_
  refine h₂.elim fun hPres₂ h₂ => ?_
  refine h₂.elim fun eE₂ heE₂ => ?_
  have hDesc₁ := D₁.valid.2.2.2.2.2.1
  have hDesc₁' := (cotangentMorphismDescentOnSquare_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hDesc₁
  rcases hDesc₁' with ⟨_, hbc₁_all, hproj₁_all, _, hBC₁, _⟩
  refine Exists.elim ((universalCotangentMorphismBaseChange_iff ..).mp (hBC₁ D₁.a D₁.a' D₁.aS)
      τ θ π₂ sq hM₂ hU₂) fun hc' hA => ?_
  refine Exists.elim hA fun hbc' hA => ?_
  refine Exists.elim hA fun hproj' hA => ?_
  have hbIso := hA.1
  have htIso := hA.2.1
  have hBCeq := hA.2.2.1
  let G := dmStackDerivedPullback τ hM₁ hM₂
  let R₂ := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π₂ hM₂ hU₂)
  have hAdd : (CategoryTheory.Sheaf.moduleDirectImage
      (inducedEtaleRingedToposMorphism π₂ hM₂ hU₂)).Additive := inferInstance
  obtain ⟨b_trace, hb_trace⟩ := exists_traceIso_of_two_traces_same π₂ sM hU₂ hM₂
    hU₂compact hMcompact hU₂diagonal hMdiagonal hscheme₂ hfibres₂ hc' D₂.hc
    htr₁ D₁.system htr₂ D₂.system hAdd
  let c₁ := (RelativeDmCotangentDescent hM₁ hU₁ hB₁ hC₁ p₁ ρ₁ π₁ q₁ e₁ I₁ I₁').val
  let c₂ := (RelativeDmCotangentDescent hM₂ hU₂ hB₂ hC₂ p₂ ρ₂ π₂ q₂ e₂ I₂ I₂').val
  let K₁ := I₁.cotangentObject hM₁ hB₁
  let K₂ := I₂.cotangentObject hM₂ hB₂
  let L₁ := I₁'.cotangentObject hU₁ hC₁
  let L₂ := I₂'.cotangentObject hU₂ hC₂
  let H₂ := (DerivedCategory.singleFunctor (Mod[U₂]) (-1)).obj
    (D₂.system.descent π₂ hU₂ hM₂ D₂.hc).data.line
  let H' := (DerivedCategory.singleFunctor (Mod[U₂]) (-1)).obj
    (D₁.system.descent π₂ hU₂ hM₂ hc').data.line
  have hγm := canonicalProjectionMorphism_iso_left π₂ hU₂ hM₂ H' H₂ (G.obj K₁) b_trace hproj'
  let ψ := (dmDerivedPullbackCompIso τ π₂ hM₁ hM₂ hU₂).symm ≪≫
    (dmEtaleDerivedTwoMorphism hM₁ hU₂ (cartesianSquareCell sq)).symm ≪≫
      dmDerivedPullbackCompIso π₁ θ hM₁ hU₁ hU₂
  let c' := ψ.hom.app K₁ ≫ J.map c₁
  have hcc : (dmStackDerivedPullback π₂ hM₂ hU₂).map (asIso m).hom ≫ c₂ = c' ≫ (asIso l).hom :=
    relativeDmCotangentDescent_cube_pullback hM₁ hM₂ hU₁ hU₂ hB₁ hB₂ hC₁ hC₂ p₁ p₂ q₁ q₂
      π₁ ρ₁ π₂ ρ₂ e₁ e₂ τ i iC θ c eC (cartesianSquareCell sq) eρ hpt I₁ I₂ I₁' I₂'
  have hd : d₂ = α.inv ≫ J.map d₁ ≫ (asIso l).hom := (Iso.eq_inv_comp α).mpr hα
  let tr₁ : R₂.obj H' ⟶ 𝟙_ (D[moduli₂.X]) :=
    @NodalTraceData.trace U₂ moduli₂.X π₂ hU₂ hM₂ D₁.tr (D₁.system.descent π₂ hU₂ hM₂ hc').data ≫
      (etaleDerivedTensorUnitIso moduli₂.X).inv
  let tr₂ : R₂.obj H₂ ⟶ 𝟙_ (D[moduli₂.X]) :=
    @NodalTraceData.trace U₂ moduli₂.X π₂ hU₂ hM₂ D₂.tr (D₂.system.descent π₂ hU₂ hM₂ D₂.hc).data ≫
      (etaleDerivedTensorUnitIso moduli₂.X).inv
  have comparison := @universalCotangentMorphismComposite_iso U₂ moduli₂.X π₂ hU₂ hM₂
    (J.obj A₁) A₂ H' H₂ (J.obj L₁) L₂ (G.obj K₁) K₂
    α b_trace (asIso l) (asIso m) (J.map d₁) d₂ c' c₂ hbc' hbc₂ tr₁ tr₂
    hproj' hγm hproj₂ hd hcc hb_trace
  have hpres := relativeDmCotangentDescent_eqToHom hM₁ hM₂ hB₁ hB₂ p₁ p₂ τ i c
    D₁.pot.presentation I₁ D₂.pot.presentation I₂ hPres₁ hPres₂
    (congrArg (fun P => P.cotangentObject hM₁ hB₁) hPres₁)
    (congrArg (fun P => P.cotangentObject hM₂ hB₂) hPres₂)
  exact relativePerfectObstructionTheory_isBaseChangeCompatible_of_data
    (E := D₁.pot) (E' := D₂.pot) (g := τ) (i := i) (e := c)
    (R := R₂)
    (p₁ := eqToIso (congrArg (fun P => P.cotangentObject hM₁ hB₁) hPres₁))
    (p₂ := eqToIso (congrArg (fun P => P.cotangentObject hM₂ hB₂) hPres₂))
    (e₁ := eE₁) (e₂ := eE₂) (h₁ := heE₁) (h₂ := heE₂)
    (hb := hbIso) (ht := htIso) (hbc := hBCeq)
    (m := m) (hε := comparison) (hd := hpres)


set_option cleanup.letToHave false in
/-- V1b: two obstruction theories of stable-map squares related by an equivalence of squares
are compatible under base change. -/
theorem StableMapRelativePOTData.isBaseChangeCompatible_of_cartesian
    {S : Scheme.{0}} (Y : Over S) [hSmooth : Smooth Y.hom] (dim₁ dim₂ : ℤ)
    (moduli₁ moduli₂ : StackOver S)
    (sM : StackInGroupoids.Hom moduli₂.X (schemeStack (Spec (CommRingCat.of ℂ))))
    {B₁ B₂ C₁ C₂ U₁ U₂ : StackInGroupoids.{0}}
    (p₁ : StackInGroupoids.Hom moduli₁.X B₁) (q₁ : StackInGroupoids.Hom C₁ B₁)
    (π₁ : StackInGroupoids.Hom U₁ moduli₁.X) (ρ₁ : StackInGroupoids.Hom U₁ C₁)
    (e₁ : Cell(U₁, B₁; π₁ ≫ p₁, ρ₁ ≫ q₁))
    (p₂ : StackInGroupoids.Hom moduli₂.X B₂) (q₂ : StackInGroupoids.Hom C₂ B₂)
    (π₂ : StackInGroupoids.Hom U₂ moduli₂.X) (ρ₂ : StackInGroupoids.Hom U₂ C₂)
    (e₂ : Cell(U₂, B₂; π₂ ≫ p₂, ρ₂ ≫ q₂))
    {isTarget₁ : StackInGroupoids.Hom C₁ (schemeStack S) →
      StackInGroupoids.Hom U₁ (schemeStack Y.left) → Prop}
    {isTarget₂ : StackInGroupoids.Hom C₂ (schemeStack S) →
      StackInGroupoids.Hom U₂ (schemeStack Y.left) → Prop}
    (D₁ : StableMapRelativePOTData (U := U₁) Y.hom dim₁ moduli₁ p₁ q₁ π₁ ρ₁ e₁ isTarget₁)
    (D₂ : StableMapRelativePOTData (U := U₂) Y.hom dim₂ moduli₂ p₂ q₂ π₂ ρ₂ e₂ isTarget₂)
    (τ : StackInGroupoids.Hom moduli₂.X moduli₁.X) (hτ : τ.IsFiberwiseEquiv)
    (θ : StackInGroupoids.Hom U₂ U₁) (hθ : θ.IsFiberwiseEquiv)
    (i : StackInGroupoids.Hom B₂ B₁) (hi : i.IsFiberwiseEquiv)
    (iC : StackInGroupoids.Hom C₂ C₁) (hiC : iC.IsFiberwiseEquiv)
    (sq : TwoCartesianSquareAt (Y := St U₂) π₁ τ θ π₂)
    (c : Cell(moduli₂.X, B₁; τ ≫ p₁, p₂ ≫ i)) (eC : Cell(C₂, B₁; iC ≫ q₁, q₂ ≫ i))
    (eρ : Cell(U₂, C₁; θ ≫ ρ₁, ρ₂ ≫ iC))
    (hpt : ∀ T x,
      (p₁.app T).toFunctor.map (((cartesianSquareCell sq).hom.as.app T).toNatTrans.app x) ≫
          (c.hom.as.app T).toNatTrans.app ((π₂.app T).toFunctor.obj x) ≫
          (i.app T).toFunctor.map ((e₂.hom.as.app T).toNatTrans.app x) =
        (e₁.hom.as.app T).toNatTrans.app ((θ.app T).toFunctor.obj x) ≫
          (q₁.app T).toFunctor.map ((eρ.hom.as.app T).toNatTrans.app x) ≫
          (eC.hom.as.app T).toNatTrans.app ((ρ₂.app T).toFunctor.obj x))
    (hh : Nonempty (Cell(C₂, schemeStack S; iC ≫ D₁.h, D₂.h)))
    (eTarget : Cell(U₂, schemeStack Y.left; θ ≫ D₁.F, D₂.F))
    (hU₂compact : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology U₂))
    (hMcompact : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology moduli₂.X))
    (hU₂diagonal : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal U₂)
    (hMdiagonal : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal moduli₂.X)
    (hscheme₂ : ∀ (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) moduli₂.X),
      ∃ (R : SpaceRep π₂ t) (C : Scheme.{0}), Nonempty (R.space ≅ yoneda.obj C))
    (hfibres₂ : HasPrestableGeometricFibres π₂) :
    D₁.pot.IsBaseChangeCompatible D₂.pot τ i c := by
  let hM₁ := D₁.hM
  let hM₂ := D₂.hM
  let hB₁ := D₁.hB
  let hB₂ := D₂.hB
  let hC₁ := D₁.hC
  let hC₂ := D₂.hC
  let hU₁ := D₁.hU
  let hU₂ := D₂.hU
  let hY : IsDeligneMumford (schemeStack Y.left) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y.left)
  let hB₀ : IsDeligneMumford (schemeStack S) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S)
  obtain ⟨hh⟩ := hh
  refine StableMapRelativePOTData.isBaseChangeCompatible_of_differential Y Y dim₁ dim₂
    moduli₁ moduli₂ sM p₁ q₁ π₁ ρ₁ e₁ p₂ q₂ π₂ ρ₂ e₂ D₁ D₂ τ θ i iC sq c eC eρ hpt
    hU₂compact hMcompact hU₂diagonal hMdiagonal hscheme₂ hfibres₂ ?_ ?_ ?_
  · exact isIso_relativeDmCotangentDescent_ofSmoothAtlas hM₁ hM₂ hB₁ hB₂ p₁ p₂ τ hτ i hi c D₁.a D₂.a
  · exact isIso_relativeDmCotangentDescent_ofSmoothAtlas hU₁ hU₂ hC₁ hC₂ ρ₁ ρ₂ θ hθ iC hiC eρ D₁.a' D₂.a'
  · exact smoothTargetRelativeDifferential_square_iso Y.hom hY hB₀ D₁.aS D₂.aS
      hU₁ hU₂ hC₁ hC₂ ρ₁ D₁.hρ ρ₂ D₂.hρ D₁.a' D₂.a' D₁.h D₂.h D₁.F D₂.F D₁.eF D₂.eF
      θ iC eρ hh eTarget

end HodgeAtoms.Stack
