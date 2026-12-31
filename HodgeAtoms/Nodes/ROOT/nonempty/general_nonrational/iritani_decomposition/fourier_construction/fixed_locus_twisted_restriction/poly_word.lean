module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.mixed_tests
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_polynomial
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_algebra
public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.slot_lambda.api
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
import HodgeAtoms.Nodes.def.iritani.borel_cohomology_ring_carriers.stage_unit

public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular
namespace HodgeAtoms

/-- Compatible maps at all marks pull the external product back to the ordered product in polynomial coordinates. -/
theorem bigJFixed_poly_word (A Y : Type) [TopologicalSpace A] [TopologicalSpace Y]
    [MulAction ℂˣ A] [ContinuousSMul ℂˣ A] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (ht : ∀ (t : ℂˣ) (x : A), t • x = x) (Z P : TopCat.{0}) (s n : ℕ)
    (r : Z ⟶ borelApproximation A s) (c : Z ⟶ P)
    (pr : Fin n → (P ⟶ borelApproximation Y s))
    (ev : Fin n → C(A,Y)) (he : ∀ i (t : ℂˣ) (x : A), ev i (t • x) = t • ev i x)
    (hsq : ∀ i, c ≫ pr i = r ≫ borelApproximationMap (ev i) (he i) s)
    (ins : Fin n → BorelCohomologyRing Y ℂ) :
    let E := borelTrivialActionPolynomialEquiv A ht
    let poly := (List.ofFn fun i => E.symm
      (borelCohomologyRingPullback (R := ℂ) (ev i) (he i) (ins i))).prod
    ordinaryCohomologyPullback ℂ c.hom
      (externalCupProduct ℂ n pr (fun i => borelStageRestriction Y s (ins i))) =
    ordinaryCohomologyPullback ℂ r.hom (borelStageRestriction A s (E poly)) := by
  have hone : borelStageRestriction A s (1 : BorelCohomologyRing A ℂ) = 1 := by
    have h := borelStageRestriction_one A s
    rw [atStage_eq_atStageMap A s, atStageMap_eq_borelStageRestriction] at h
    exact h
  have hstage_prod : ∀ l : List (BorelCohomologyRing A ℂ),
      borelStageRestriction A s l.prod = (l.map (borelStageRestriction A s)).prod := by
    intro l
    induction l with
    | nil => simp only [List.prod_nil, List.map_nil]; exact hone
    | cons a l ih =>
      simp only [List.prod_cons, List.map_cons, borelStageRestriction_mul, ih]
  have hfactor : ∀ i, ordinaryCohomologyPullback ℂ c.hom
        (ordinaryCohomologyPullback ℂ (pr i).hom (borelStageRestriction Y s (ins i))) =
      ordinaryCohomologyPullback ℂ r.hom
        (borelStageRestriction A s
          (borelCohomologyRingPullback (R := ℂ) (ev i) (he i) (ins i))) := by
    intro i
    have hnat : borelStageRestriction A s
          (borelCohomologyRingPullback (R := ℂ) (ev i) (he i) (ins i)) =
        ordinaryCohomologyPullback ℂ (borelApproximationMap (ev i) (he i) s).hom
          (borelStageRestriction Y s (ins i)) := by
      have h := LinearMap.congr_fun (borelStageRestriction_naturality (ev i) (he i) s) (ins i)
      simpa using h
    rw [hnat, ← ordinaryCohomologyPullback_comp_stage c (pr i), hsq i,
      ordinaryCohomologyPullback_comp_stage r (borelApproximationMap (ev i) (he i) s)]
  have hE : borelTrivialActionPolynomialEquiv A ht
        ((List.ofFn fun i => (borelTrivialActionPolynomialEquiv A ht).symm
          (borelCohomologyRingPullback (R := ℂ) (ev i) (he i) (ins i))).prod) =
      (List.ofFn fun i => borelCohomologyRingPullback (R := ℂ) (ev i) (he i) (ins i)).prod := by
    rw [map_list_prod, List.map_ofFn]
    congr 1
    congr 1
    funext i
    simp only [Function.comp_apply]
    exact RingEquiv.apply_symm_apply (borelTrivialActionPolynomialEquiv A ht) _
  show ordinaryCohomologyPullback ℂ c.hom
      (externalCupProduct ℂ n pr (fun i => borelStageRestriction Y s (ins i))) =
    ordinaryCohomologyPullback ℂ r.hom (borelStageRestriction A s
      (borelTrivialActionPolynomialEquiv A ht
        ((List.ofFn fun i => (borelTrivialActionPolynomialEquiv A ht).symm
          (borelCohomologyRingPullback (R := ℂ) (ev i) (he i) (ins i))).prod)))
  rw [externalCupProduct_eq_list_prod, map_list_prod, hE, hstage_prod, map_list_prod,
    List.map_ofFn, List.map_ofFn, List.map_ofFn]
  congr 1
  congr 1
  funext i
  simp only [Function.comp_apply]
  exact hfactor i

end HodgeAtoms
