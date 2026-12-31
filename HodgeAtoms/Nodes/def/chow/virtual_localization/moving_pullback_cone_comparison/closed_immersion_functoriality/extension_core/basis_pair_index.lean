module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.basis_pair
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
theorem coneSpecialization_basisPairIndex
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
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (B : Module.Basis ι Γ(W.U, ⊤) (H.M₁.carrier.val.obj (op W.point))),
    ∃ (y : ι → (E.resolution.X (-1)).val.obj (op Z))
      (ub : ι → ModuleCat.sectionsSubmodule (etaleSectionsFunctor H.M₁.carrier Z)),
      (∀ i, (ub i).1 (Functor.elementsMk Z.V.obj (op W.U) (𝟙 W.U)) = B i) ∧
      ∀ i h, evaluateSheafDualSection R (E.resolution.X (-1)) Z
        (y h) (H.dualIso₁.hom.val.app (op Z) (stackFiniteLocallyFree_toEtaleSection H.M₁ (op Z) (ub i))) =
          if i = h then 1 else 0 := by
  intro R Z ι _ _ B
  let e := Fintype.equivFin ι
  obtain ⟨y,ub,hu,hp⟩ := coneSpecialization_basisPair hX hS p E H κ W (B.reindex e)
  refine ⟨y ∘ e, ub ∘ e, fun i => ?_,fun i j => ?_⟩
  · simpa only [Function.comp_apply, Module.Basis.reindex_apply, Equiv.symm_apply_apply] using hu (e i)
  · simpa only [Function.comp_apply, Equiv.apply_eq_iff_eq] using hp (e i) (e j)

end HodgeAtoms.Stack
