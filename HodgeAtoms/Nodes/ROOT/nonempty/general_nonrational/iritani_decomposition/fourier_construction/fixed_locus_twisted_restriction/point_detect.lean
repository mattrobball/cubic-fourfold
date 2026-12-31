module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projective_detect
public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.slot_lambda.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.ordinary_pullback_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.center_fourier_columns.center_pullback
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection_point_isHomeomorph

public section
open AlgebraicTopology.Singular CategoryTheory
namespace HodgeAtoms

/-- On the actual Borel base of a point, equality of every complementary
power test in top degree implies equality without any range restriction. -/
theorem bigJFixed_point_detect (n : ℕ)
    (x y : OrdinaryCohomologyRing (borelApproximation PUnit.{1} n) ℂ) :
    let l := borelStageRestriction PUnit.{1} n (borelLambda PUnit ℂ)
    (∀ i ≤ n, (l ^ i * x) (2*n) = (l ^ i * y) (2*n)) → x = y := by
  intro l h
  let B := borelApproximation PUnit.{1} n
  let P := TauCeti.ComplexProjectiveSpace n
  let f := finiteModelProjectiveProjection PUnit.{1} n
  let e : B ≃ₜ P := IsHomeomorph.homeomorph f (finiteModelProjectiveProjection_point_isHomeomorph n)
  let g := e.symm.toContinuousMap
  let F := ordinaryCohomologyPullback ℂ f
  let G := ordinaryCohomologyPullback ℂ g
  have inv {U V : Type} [TopologicalSpace U] [TopologicalSpace V]
      (u : C(U,V)) (v : C(V,U)) (hu : ∀ t, v (u t) = t)
      (b : OrdinaryCohomologyRing U ℂ) :
      ordinaryCohomologyPullback ℂ u (ordinaryCohomologyPullback ℂ v b) = b := by
    rw [← ordinaryCohomologyPullback_comp,
      show v.comp u = (ContinuousMap.id U) from ContinuousMap.ext hu]
    exact ordinaryCohomologyPullback_id_apply (X := TopCat.of U) b
  have fg (u : OrdinaryCohomologyRing B ℂ) : F (G u) = u := inv f g e.symm_apply_apply u
  have gf (u : OrdinaryCohomologyRing P ℂ) : G (F u) = u := inv g f e.apply_symm_apply u
  let L := DirectSum.of (fun j => stageCoh (TopCat.of P) j) 2 (weightOneChernClass n)
  have hL : F L = l := by
    unfold l
    rw [borelStageRestriction_borelLambda]
    exact Stack.ordinaryCohomologyPullback_lof ℂ (TopCat.ofHom f) 2 (weightOneChernClass n)
  suffices G x = G y from (fg x).symm.trans ((congrArg F this).trans (fg y))
  apply bigJFixed_projective_detect n
  intro i hi
  have he : G l = L := by rw [← hL, gf]
  change (L ^ i * G x) (2*n) = (L ^ i * G y) (2*n)
  rw [← he, ← map_pow, ← map_mul, ← map_mul]
  exact (Stack.ordinaryCohomologyPullback_apply ℂ (TopCat.ofHom g) _ _).trans
    ((congrArg (fun v => (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ)
      (k := ℂ) (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom g) (2*n)).hom v) (h i hi)).trans
      (Stack.ordinaryCohomologyPullback_apply ℂ (TopCat.ofHom g) _ _).symm)

end HodgeAtoms
