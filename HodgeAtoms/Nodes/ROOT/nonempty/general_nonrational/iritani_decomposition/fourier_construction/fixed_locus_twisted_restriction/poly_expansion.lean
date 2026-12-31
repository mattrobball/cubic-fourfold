module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.mixed_tests
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_polynomial
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_algebra
public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.slot_lambda.api
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_restriction_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.iritani_blowup_initial_classes_exists
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.borel_lambda_stage.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.ordinary_pullback_comp
import SymplecticGeometry.AlgebraicTopology.Cohomology.MapComp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.poly_pull
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.poly_stage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.poly_word

public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular
namespace HodgeAtoms

/-- Expand the marked word on a test carrying compatible Borel and ordinary projections. -/
theorem bigJFixed_poly_expansion (A Y : Type) [TopologicalSpace A] [TopologicalSpace Y]
    [MulAction ℂˣ A] [ContinuousSMul ℂˣ A] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (ht : ∀ (t : ℂˣ) (x : A), t • x = x) (Z P : TopCat.{0}) (s n : ℕ)
    (r : Z ⟶ borelApproximation A s) (c : Z ⟶ P)
    (pr : Fin n → (P ⟶ borelApproximation Y s))
    (ev : Fin n → C(A,Y)) (he : ∀ i (t : ℂˣ) (x : A), ev i (t • x) = t • ev i x)
    (hsq : ∀ i, c ≫ pr i = r ≫ borelApproximationMap (ev i) (he i) s)
    (p : P ⟶ borelApproximation PUnit.{1} s) (g : C(Z,A))
    (hr : ∀ z : Z, ∃ v : {v : Fin (s + 1) → ℂ // v ≠ 0},
      r z = Quotient.mk _ (v, g z) ∧ p (c z) = Quotient.mk _ (v, PUnit.unit))
    (ins : Fin n → BorelCohomologyRing Y ℂ) (i : ℕ) :
    let E := borelTrivialActionPolynomialEquiv A ht
    let poly := (List.ofFn fun k => E.symm
      (borelCohomologyRingPullback (R := ℂ) (ev k) (he k) (ins k))).prod
    let l := borelStageRestriction PUnit.{1} s (borelLambda PUnit ℂ)
    ordinaryCohomologyPullback ℂ c.hom
      ((ordinaryCohomologyPullback ℂ p.hom l) ^ i *
        externalCupProduct ℂ n pr (fun k => borelStageRestriction Y s (ins k))) =
      ∑ j : Fin (s+1), (ordinaryCohomologyPullback ℂ (c ≫ p).hom l) ^ j.val *
        ordinaryCohomologyPullback ℂ g ((Polynomial.X ^ i * poly).coeff j.val) := by
  intro E poly l
  let u := ordinaryCohomologyPullback ℂ (c ≫ p).hom l
  let v := fun x => ordinaryCohomologyPullback ℂ r.hom (borelStageRestriction A s (E x))
  have hc (x : OrdinaryCohomologyRing A ℂ) :
      v (Polynomial.C x) = ordinaryCohomologyPullback ℂ g x := by
    dsimp only [v, E]
    rw [(borelTrivialActionPolynomialEquiv_spec A ht).1]
    exact bigJFixed_poly_stage A Z ht s g r.hom
      (fun z => (hr z).imp fun _ h => h.1) x
  let φ : Polynomial (OrdinaryCohomologyRing A ℂ) →+* OrdinaryCohomologyRing Z ℂ :=
    { toFun := v
      map_zero' := by simp only [v, map_zero]
      map_one' := by simpa only [map_one] using hc 1
      map_add' := by intros; simp only [v, map_add]
      map_mul' := by intros; simp only [v, map_mul, borelStageRestriction_mul] }
  have hproj : r ≫ TopCat.ofHom (finiteModelProjectiveProjection A s) =
      (c ≫ p) ≫ TopCat.ofHom (finiteModelProjectiveProjection PUnit.{1} s) := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro z
    obtain ⟨w, hw, hw'⟩ := hr z
    change finiteModelProjectiveProjection A s (r z) =
      finiteModelProjectiveProjection PUnit.{1} s (p (c z))
    rw [hw, hw']
    exact finiteModelProjectiveProjection_mk_eq s w (g z) PUnit.unit
  have hx : φ Polynomial.X = u := by
    change v Polynomial.X = u
    dsimp only [v, E, u, l]
    rw [(borelTrivialActionPolynomialEquiv_spec A ht).2, borelStageRestriction_borelLambda,
      borelStageRestriction_borelLambda]
    erw [ordinaryCohomologyPullback_of, ordinaryCohomologyPullback_of]
    exact congrArg (DirectSum.of _ 2) (by
      simp only [← TopCat.singularCohomologyMap_comp_apply]
      exact congrArg (fun f : Z ⟶ TopCat.of (TauCeti.ComplexProjectiveSpace s) =>
        TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          f 2 (weightOneChernClass s)) hproj)
  have hn : u ^ (s+1) = 0 := by
    have hp (k : ℕ) : borelStageRestriction PUnit.{1} s (borelLambda PUnit ℂ ^ (k+1)) =
        l ^ (k+1) := by
      induction k with
      | zero => simp [l]
      | succ k ih => rw [pow_succ _ (k+1), borelStageRestriction_mul, ih, ← pow_succ]
    dsimp only [u]
    rw [← map_pow, ← hp, borelStageRestriction_lambda_nil, map_zero]
  rw [map_mul, map_pow, ← ordinaryCohomologyPullback_comp,
    bigJFixed_poly_word A Y ht Z P s n r c pr ev he hsq ins]
  exact bigJFixed_poly_pull φ (ordinaryCohomologyPullback ℂ g).toRingHom hc u hx s hn poly i
end HodgeAtoms
