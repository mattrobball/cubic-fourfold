module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_last_point_locus
public import TauCeti.AlgebraicTopology.Cohomology.ConnectedMap
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

@[expose] public section

open CategoryTheory

universe u

namespace HodgeAtoms

/-- The zero-padding inclusion `Y_k → Y_{k+1}` factors through the complement of the last-point
locus, and the factor induces isomorphisms on singular cohomology in every degree: scaling the
last coordinate to zero retracts the complement onto `Y_k`. -/
@[blueprint "finite_model_last_point_retract"]
theorem finiteModelLastPoint_retract {R : Type u} [CommRing R] (M : ModuleCat.{u} R)
    (Y : Type u) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] (k : ℕ) :
    ∃ j : borelApproximation Y k ⟶ TopCat.of ↥(finiteModelLastPointLocus Y (k + 1))ᶜ,
      j ≫ TopCat.ofHom (ContinuousMap.subtypeVal _) =
        finiteModelInclusion Y k (k + 1) (Nat.le_succ k) ∧
      ∀ r : ℕ, IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M) j r) := by
  letI : MulAction ℂˣ (Units.nonZeroSubMul ℂ (Fin (k + 2) → ℂ)) := SubMulAction.mulAction _
  have hset : borelHeadSet Y k = (finiteModelLastPointLocus Y (k + 1))ᶜ :=
    borelHeadSet_eq_finiteModelLastPointLocus_compl Y k
  obtain ⟨e, he⟩ := exists_homotopyEquiv_borelHeadSet Y k
  let hhomeo : ↥(borelHeadSet Y k) ≃ₜ ↥((finiteModelLastPointLocus Y (k + 1))ᶜ) :=
    Homeomorph.setCongr hset
  let e' := e.trans hhomeo.toHomotopyEquiv
  let j : borelApproximation Y k ⟶ TopCat.of ↥(finiteModelLastPointLocus Y (k + 1))ᶜ :=
    TopCat.ofHom e'.toFun
  refine ⟨j, ?_, ?_⟩
  · dsimp [j]
    ext x
    change (e'.toFun x).1 = _
    rw [ContinuousMap.HomotopyEquiv.trans_apply]
    change (e.toFun x).1 = _
    exact he x
  · intro r
    exact e'.isIso_singularCohomologyMap (ModuleCat.of R R) R M r

end HodgeAtoms
