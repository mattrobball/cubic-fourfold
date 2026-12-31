module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.diagonal_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_fs_inputs_exist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_structure.pairing_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.reference_novikov_commutation.rational_span
import HodgeAtoms.Nodes.«def».qrr_twisted_correlator.degree.api
public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicTopology
open scoped DirectSum
namespace HodgeAtoms
open QRR

/-- Rational images span the total complex cohomology ring. -/
theorem qrrFlowGRRComplexSpan (Y : SmoothProjectiveComplexVariety) :
    Submodule.span ℂ (Set.range (DirectSum.map
      (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))))) = ⊤ := by
  rw [eq_top_iff]
  intro x hx0
  clear hx0
  induction x using DirectSum.induction_on with
  | zero => exact Submodule.zero_mem _
  | add _ _ hx hy => exact Submodule.add_mem _ hx hy
  | of n v =>
    have hv : v ∈ Submodule.span ℂ (Set.range
        (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)) n)) := by
      rw [smoothProjective_rationalToComplex_span_eq_top]
      trivial
    induction hv using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨z,rfl⟩ := hw
      exact Submodule.subset_span ⟨DirectSum.of _ n z, by rw [DirectSum.map_of]⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      change DirectSum.lof ℂ ℕ (cohomologyPart Y) n (a • x) ∈ _
      rw [map_smul]
      exact Submodule.smul_mem _ _ hx

/-- Total cycle tests with rational inputs commute with scalar extension. -/
theorem qrrFlowGRRCastPairing (T : TopCat.{0}) (a : OrdinaryCohomologyRing T ℚ)
    (z : ⨁ n : ℕ, ↥(Singular.Homology ℚ T n)) :
    totalMixedKroneckerPairing ℂ T (DirectSum.map (rationalToComplexCohomology T) a) z =
      (totalMixedKroneckerPairing ℚ T a z : ℂ) := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | add _ _ hx hy => simp only [map_add, Rat.cast_add, hx, hy]
  | of n x =>
    change totalMixedKroneckerPairing ℂ T _ (DirectSum.lof ℚ ℕ _ n x) =
      (totalMixedKroneckerPairing ℚ T a (DirectSum.lof ℚ ℕ _ n x) : ℂ)
    rw [totalMixedKroneckerPairing_lof_snd, totalMixedKroneckerPairing_lof_snd]
    exact liebermanRationalStructurePairingCompatibility T n (a n) x

/-- Pairing a fixed rational homology class defines a complex multilinear
test on all the external inputs, extending the rational evaluation. -/
theorem qrrFlowGRRExternalTest (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (z : ⨁ i : ℕ, ↥(Singular.Homology ℚ (TopCat.of (ComplexPoint (schemePower Y.over n))) i)) :
    let T := TopCat.of (ComplexPoint (schemePower Y.over n))
    let f := Stack.schemePowerProjTop Y.over n
    let ι := DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)))
    ∃ M : _root_.MultilinearMap (RingHom.id ℂ) (fun _ : Fin n => CohomologyRing Y) ℂ,
      (∀ a, M a = totalMixedKroneckerPairing ℂ T (externalCupProduct ℂ n f a) z) ∧
      (∀ a, M (ι ∘ a) = (totalMixedKroneckerPairing ℚ T (externalCupProduct ℚ n f a) z : ℂ)) := by
  intro T f ι
  let ev : OrdinaryCohomologyRing T ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun c => totalMixedKroneckerPairing ℂ T c z
      map_add' := by intros; rw [map_add]; rfl
      map_smul' := by intros; rw [map_smul]; rfl }
  refine ⟨ev.compMultilinearMap (externalCupProduct ℂ n f), fun _ => rfl, ?_⟩
  intro a
  change totalMixedKroneckerPairing ℂ T (externalCupProduct ℂ n f (ι ∘ a)) z = _
  rw [externalCupProduct_rationalToComplex]
  exact qrrFlowGRRCastPairing T _ z

end HodgeAtoms
