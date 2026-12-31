module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.strict_representative
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.conormal_frame.api
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.chart_pairing
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chart_evaluation
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Mod(" X ")" => SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X))

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
theorem coneSpecialization_basisPair
    {K : Type} [Field K] {X S : StackOver (Spec (CommRingCat.of K))} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hS : SmoothAlgebraicStackOfDimension S b)
    (p : StackOver.Hom X S)
    (E : RelativePerfectObstructionTheory p.left hX.1 hS.1) {r₁ r₀ : ℕ}
    (H : BehrendFantechiConeWitness hX hS p E r₁ r₀)
    (κ : double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
      (E.resolution.d (-1) 0) (by decide) ≅ E.resolution)
    (W : RelativeConeEmbeddingChart p.left) [IsAffine W.U] :
    let R := structureSheafCommRing X.X.toSchPseudofunctor
    let Z := (normalSheafChartEtaleObject W).object
    ∀ {n : ℕ} (B : Module.Basis (Fin n) Γ(W.U, ⊤) (H.M₁.carrier.val.obj (op W.point))),
    ∃ (y : Fin n → (E.resolution.X (-1)).val.obj (op Z))
      (ub : Fin n → ModuleCat.sectionsSubmodule (etaleSectionsFunctor H.M₁.carrier Z)),
      (∀ i, (ub i).1 (Functor.elementsMk Z.V.obj (op W.U) (𝟙 W.U)) = B i) ∧
      ∀ i h, evaluateSheafDualSection R (E.resolution.X (-1)) Z
        (y h) (H.dualIso₁.hom.val.app (op Z) (stackFiniteLocallyFree_toEtaleSection H.M₁ (op Z) (ub i))) =
          if i = h then 1 else 0 := by
  intro R Z n B
  let P : GlobalTwoTermPresentation X.X hX.1 (DerivedCategory.Q.obj E.resolution) :=
      RingedSiteGlobalTwoTermPresentation.mk
        (R := ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))
        (E := DerivedCategory.Q.obj E.resolution) _ _ (E.resolution.d (-1) 0)
        E.finiteLocallyFreeMinusOne E.finiteLocallyFreeZero (DerivedCategory.Q.mapIso κ)
  obtain ⟨k, hk, hs⟩ := regularSpecialization_chartSectionEval hX.1 W
  obtain ⟨e, _, he⟩ := hs H.M₁
  choose ub hub using fun i => (stackFiniteLocallyFree_toEtaleSection_bijective H.M₁ (op Z)).surjective
    (e.symm (B i))
  have hb (i : Fin n) : (ub i).1 (Functor.elementsMk Z.V.obj (op W.U) (𝟙 W.U)) = B i :=
    (he (ub i)).symm.trans ((congrArg e (hub i)).trans (e.apply_symm_apply _))
  obtain ⟨l, _, hl⟩ := coneSpecialization_chartPairing hX.1 P H.M₁ H.dualIso₁ W
  let y := fun i => l.symm (B.coord i)
  refine ⟨y, ub, hb, fun i h => ?_⟩
  let r := evaluateSheafDualSection R P.neg Z (y h)
    (H.dualIso₁.hom.val.app (op Z) (stackFiniteLocallyFree_toEtaleSection H.M₁ (op Z) (ub i)))
  have hv := hl (y h) (ub i) (k r) (by rw [chartRingSection_eq]; exact hk r)
  rw [hb, show l (y h) = B.coord h from l.apply_symm_apply _] at hv
  change r = if i = h then 1 else 0
  apply k.injective
  rw [← hv, Module.Basis.coord_apply, B.repr_self, Finsupp.single_apply]
  by_cases hi : i = h <;> simp [hi]

end HodgeAtoms.Stack
