module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.mixed_stage_bridge.api
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.families_cover.geometrically_integral_fiber_locus_dvr
import StacksFrontier.AlgebraicGeometry.SegreEmbedding.ProjPoly
import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Cover

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms.Stack
universe u

/-- For a rank-one split torus the standard approximation has integral quotient. -/
theorem mkStandardStablePair_quotient_isIntegral {k : Type u} [Field k]
    (v d : ℤ) (c : ℕ) (hc : d - v < (c : ℤ)) :
    IsIntegral (mkStandardStablePair (k := k) (r := 1) v d c hc).pair.quotient.left := by
  obtain ⟨i⟩ := mkStandardStablePair_quotient_iso (k := k) (r := 1) v d c hc
  let P : Over (Spec (CommRingCat.of k)) := Over.mk (Proj.toSpecZero
    (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (max c 1))) k) ≫ Spec.map
      (CommRingCat.ofHom
        (ProjectiveSpace.degreeZeroEquiv (ULift.{u} (Fin (max c 1))) k).symm.toRingHom))
  let e := i ≪≫ productUniqueIso (fun _ : ULift.{u} (Fin 1) => P)
  refine @isIntegral_of_iso _ _ ((Over.forget _).mapIso e.symm) ?_
  change IsIntegral (Proj (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (max c 1))) k))
  obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (show max c 1 ≠ 0 by omega)
  rw [hs]
  exact @isIntegral_of_iso _ _
    (Stacks.AlgebraicGeometry.ProjPoly.projIsoULiftIndex k s).symm
    (Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k s)

end HodgeAtoms.Stack
