module

public import HodgeAtoms.Nodes.«def».iritani_actual_center_fourier_factorization
import HodgeAtoms.Nodes.«def».iritani.center_substitution.center_factors
import HodgeAtoms.Nodes.«def».iritani.center_substitution.convergent_reindex
import HodgeAtoms.Nodes.«def».iritani.master_center_fourier_identity.api
import HodgeAtoms.Nodes.«def».iritani.master_center_normalized_transform.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.solution_value

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Zover[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- Division of a family of polynomials with cohomology coefficients by a nonzero scalar. -/
theorem exists_unscaled_family (F : Type) [TopologicalSpace F] {L M : Type} (s : ℂ) (hs : s ≠ 0)
    (u : L → M → Polynomial (OrdinaryCohomologyRing F ℂ)) :
    ∃ v : L → M → Polynomial (OrdinaryCohomologyRing F ℂ),
      (∀ x m, u x m = 0 → v x m = 0) ∧
      (∀ x m k n, ((v x m).coeff k) n ≠ 0 → ((u x m).coeff k) n ≠ 0) ∧
      (∀ x m, u x m = Polynomial.C (s • (1 : OrdinaryCohomologyRing F ℂ)) → v x m = 1) ∧
      (fun x m => s • v x m) = u := by
  refine ⟨fun x m => s⁻¹ • u x m, fun x m h => ?_, fun x m k n h h0 => h ?_, fun x m h => ?_,
    funext fun x => funext fun m => ?_⟩
  · dsimp only
    rw [h, smul_zero]
  · dsimp only
    rw [Polynomial.coeff_smul, DirectSum.smul_apply, h0, smul_zero]
  · dsimp only
    rw [h, Polynomial.smul_C, smul_smul, inv_mul_cancel₀ hs, one_smul, Polynomial.C_1]
  · rw [smul_smul, mul_inv_cancel₀ hs, one_smul]

/-- The factorization of the full branch transform of the restricted J-function at the center exists. -/
theorem nonempty_iritaniActualCenterFourierFactorization
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    {N : ℕ} (frame : MasterEquivariantFrame X I g N) :
    Nonempty (IritaniActualCenterFourierFactorization X I r hr codimension g frame) := by
  classical
  obtain ⟨f, series, hfib, hf, hseries, hj⟩ :=
    exists_masterCenterFactors X I r hr codimension g frame
  choose σ u hsupp hσ hu hσ0 hu0 hval using hj
  have hs : ∀ j : Fin (r - 1), Complex.ofReal (qAmplitude r) * qPhase r j.val ≠ 0 := fun j =>
    centerBranchScalar_ne_zero r hr j.val
  choose v hv0 hvdeg hv1 hvs using fun j => exists_unscaled_family (ComplexPoint Zover[X.over,I])
    _ (hs j) (u j)
  refine ⟨{ factors := fun j =>
              { primary := σ j, regular := v j
                support := ?_, primary_degree := hσ j, regular_degree := ?_ }
            primary_initial := hσ0, regular_initial := ?_, factorization := ?_ }⟩
  · intro d m h
    have h1 := hsupp j d m (h.imp_left fun h h' => h ⟨h', Set.mem_univ _⟩)
    exact ⟨h1.1, hv0 j d m h1.2⟩
  · exact fun d m k n h => hu j d m k n (hvdeg j d m k n h)
  · intro j k hk
    have h1 := hu0 j k hk
    by_cases h : k = 0
    · rw [ite_eq_left h] at h1 ⊢
      exact hv1 j _ _ h1
    · rw [ite_eq_right h] at h1 ⊢
      exact hv0 j _ _ h1
  · have hreg : (fun (j : Fin (r - 1)) => centerRamifiedReindex r hr (centerAmplitudePower r hr)
        (fun x m => (Complex.ofReal (qAmplitude r) * qPhase r j.val) • v j x m)) =
        fun j => centerRamifiedReindex r hr (centerAmplitudePower r hr) (u j) :=
      funext fun j => congrArg (centerRamifiedReindex r hr (centerAmplitudePower r hr)) (hvs j)
    refine Eq.mpr (congrArg (MasterCenterFourierIdentity X I r hr codimension g frame _) hreg) ?_
    rw [masterCenterFourierIdentity_def]
    refine ⟨f, hf, fun j x m => ∑ d ∈ (hfib x.1).toFinset,
      (masterCenterChernGaussian X I r hr codimension j (series d m)).coeff x.2, ?_, fun j =>
        ⟨_, ordinaryFourierSolutionConvergentValue_reindex _ _ r hr (centerAmplitudePower r hr) _
          (hval j), fun x m i z => ?_⟩⟩
    · rw [masterCenterNormalizedTransform_def]
      refine ⟨series, hseries, fun j x m => ?_⟩
      dsimp only
      letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
      have hsub : (Function.support fun d => if (equivariantCurveLattice ℂ X.over I r hr codimension _
          g).1.2.1 (masterBlowupCurveEquiv X.over I d.val) = x.1 then
            (masterCenterChernGaussian X I r hr codimension j (series d m)).coeff x.2 else 0) ⊆
          (hfib x.1).toFinset := by
        intro d hd
        rw [Set.Finite.coe_toFinset]
        by_contra h
        exact hd (ite_eq_right h)
      refine ⟨(hfib x.1).toFinset.finite_toSet.subset hsub, ?_⟩
      refine Eq.trans ?_ (finsum_eq_sum_of_support_subset _ hsub).symm
      exact Finset.sum_congr rfl fun d hd =>
        (ite_eq_left ((hfib x.1).mem_toFinset.mp hd)).symm
    · exact masterCenterLogPrefactor_mul_branchTransform_coeff X I r hr codimension j _ x m i z

end HodgeAtoms
