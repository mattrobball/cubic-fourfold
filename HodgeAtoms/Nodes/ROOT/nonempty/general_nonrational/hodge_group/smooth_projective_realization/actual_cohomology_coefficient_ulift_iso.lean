module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicTopology.Cohomology.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- The actual singular cohomology of `ComplexPoint X` is unchanged when both the singular-chain
coefficient object and the cochain-value object are represented by `ULift k` instead of `k`.
The two coefficient positions are transported separately: the first through the singular-chain
functor, and the second by postcomposition on Tau Ceti cochains. -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso"]
noncomputable def actualComplexPointSingularCohomologyULiftIso
    (X : Over (Spec ↧ℂ)) [IsProper X.hom] [IsProjective X.hom] [Smooth X.hom]
    (k : Type) [Field k] (n : ℕ) :
    (TauCeti.singularCohomologyFunctor
        (ModuleCat.of k (ULift.{0} k)) k (ModuleCat.of k (ULift.{0} k)) n).obj
      (Opposite.op (TopCat.of (ComplexPoint X))) ≅
    (TauCeti.singularCohomologyFunctor
        (ModuleCat.of k k) k (ModuleCat.of k k) n).obj
      (Opposite.op (TopCat.of (ComplexPoint X))) := by
  let T : TopCat.{0} := TopCat.of (ComplexPoint X)
  let F := AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} k)
  let eR := (ULift.moduleEquiv : ULift.{0} k ≃ₗ[k] k).toModuleIso
  let eChain : (F.obj (ModuleCat.of k (ULift.{0} k))).obj T ≅
      (F.obj (ModuleCat.of k k)).obj T := (F.mapIso eR).app T
  let cochainUL : CochainComplex (ModuleCat.{0} k) ℕ :=
    ((F.obj (ModuleCat.of k (ULift.{0} k))).obj T).linearYonedaObj k
      (ModuleCat.of k (ULift.{0} k))
  let cochainQ : CochainComplex (ModuleCat.{0} k) ℕ :=
    ((F.obj (ModuleCat.of k k)).obj T).linearYonedaObj k (ModuleCat.of k k)
  let qToUliftChain : CochainComplex (ModuleCat.{0} k) ℕ :=
    ((F.obj (ModuleCat.of k (ULift.{0} k))).obj T).linearYonedaObj k (ModuleCat.of k k)
  let eInput : cochainQ ≅ qToUliftChain := by
    simpa [cochainQ, qToUliftChain, TauCeti.ChainComplex.linearYonedaFunctor_obj] using
      (TauCeti.ChainComplex.linearYonedaFunctor k (ModuleCat.of k k)).mapIso eChain.op
  let eOutput : cochainUL ≅ qToUliftChain := {
    hom := ((F.obj (ModuleCat.of k (ULift.{0} k))).obj T).linearYonedaObjMap k eR.hom
    inv := ((F.obj (ModuleCat.of k (ULift.{0} k))).obj T).linearYonedaObjMap k eR.inv
    hom_inv_id := by
      rw [← ChainComplex.linearYonedaObjMap_comp, Iso.hom_inv_id,
        ChainComplex.linearYonedaObjMap_id]
    inv_hom_id := by
      rw [← ChainComplex.linearYonedaObjMap_comp, Iso.inv_hom_id,
        ChainComplex.linearYonedaObjMap_id]
  }
  let eCochain : cochainUL ≅ cochainQ := eOutput ≪≫ eInput.symm
  exact (HomologicalComplex.homologyFunctor _ _ n).mapIso eCochain

end HodgeAtoms

end
