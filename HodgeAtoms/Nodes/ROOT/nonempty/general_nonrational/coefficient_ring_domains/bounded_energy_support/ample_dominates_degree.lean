module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_ring_domains.bounded_energy_support.ample_dominates_degree.uniform_affine_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_ring_domains.bounded_energy_support.ample_dominates_degree.eventual_twist_globally_generated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_ring_domains.bounded_energy_support.ample_dominates_degree.curve_degree_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_ring_domains.bounded_energy_support.ample_dominates_degree.pullback_twist_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pairing_on_curve
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Pullback
public import HodgeAtoms.Nodes.def.geometry.ample_invertible_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing
import Hironaka.AnalyticSpace.KSpace

@[expose] public section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

universe u

/-- On a scheme proper over a field, the degree of any invertible sheaf on integral curves is
bounded in absolute value by a fixed multiple of the degree of an ample invertible sheaf. -/
@[blueprint "ROOT.nonempty.general_nonrational.coefficient_ring_domains.bounded_energy_support.ample_dominates_degree"]
theorem HodgeAtoms.exists_abs_degree_le_ample_degree
    {k : Type u} [Field k] {Y : Scheme.{u}} (f : Y ⟶ Spec (.of k)) [IsProper f]
    (A M : TauCeti.AlgebraicGeometry.InvertibleSheaf Y) (hA : HodgeAtoms.IsAmple Y A) :
    letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace f
    ∃ n : ℕ, ∀ x : {x : Y // Order.height x = 1},
      |oneCyclePairing f M ((curveEquivalence Y).symm (Finsupp.single x 1))| ≤
        n * oneCyclePairing f A ((curveEquivalence Y).symm (Finsupp.single x 1)) := by
  classical
  letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨N, hN, hcover⟩ := HodgeAtoms.ample_dominates_degree_uniform_affine_cover A hA
  obtain ⟨n0, hn0⟩ := HodgeAtoms.ample_dominates_degree_eventual_twist_globally_generated A hA N hN hcover M
  obtain ⟨n1, hn1⟩ := HodgeAtoms.ample_dominates_degree_eventual_twist_globally_generated A hA N hN hcover M.dual
  let nmax : ℕ := max n0 n1
  -- concrete n to use
  let n : ℕ := N * nmax
  refine ⟨n, fun x => ?_⟩
  -- representative integral curve for x
  obtain ⟨C, hO, hC, i, hClosed, hf, hgen⟩ :=
    exists_integral_curve_representative f x.1 x.2
  -- abbreviations for degrees
  let PA : TauCeti.AlgebraicGeometry.InvertibleSheaf C := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj A
  let PM : TauCeti.AlgebraicGeometry.InvertibleSheaf C := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj M
  let PMd : TauCeti.AlgebraicGeometry.InvertibleSheaf C := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj M.dual
  have hPA := HodgeAtoms.oneCyclePairing_single_eq_eulerDegree f A x.1 x.2 C i hf hgen
  have hPM := HodgeAtoms.oneCyclePairing_single_eq_eulerDegree f M x.1 x.2 C i hf hgen
  -- note: PA, PM are exactly pullbacks
  letI : C.Over (Spec (.of k)) := hO
  letI : C.IsCurveOver k := hC
  -- degree laws on C
  obtain ⟨hadd, hpow, hdual, hgg, hsec⟩ := HodgeAtoms.ample_dominates_degree_curve_degree_laws (k := k) (C := C)
  -- global generation of the two twists after pullback
  have hgenM : ((TauCeti.tensorPow A (N * nmax)).tensorProduct M).IsGloballyGenerated := hn0 nmax (le_max_left _ _)
  have hgenMd : ((TauCeti.tensorPow A (N * nmax)).tensorProduct M.dual).IsGloballyGenerated := hn1 nmax (le_max_right _ _)
  have hgenM_pb := hgenM.pullback i
  have hgenMd_pb := hgenMd.pullback i
  -- identify pullback of twisted sheaf with tensor of pullbacks up to iso
  have hdegM : 0 ≤ (((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj ((TauCeti.tensorPow A (N * nmax)).tensorProduct M)).eulerDegree k) :=
    hgg _ hgenM_pb
  have hdegMd : 0 ≤ (((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj ((TauCeti.tensorPow A (N * nmax)).tensorProduct M.dual)).eulerDegree k) :=
    hgg _ hgenMd_pb
  -- degree of pullback twist equals sum of degrees, via the pullback-twist child
  obtain ⟨hcalcM, hcalcMd⟩ := HodgeAtoms.ample_dominates_degree_pullback_twist_degree (k := k) (C := C) i A M (N * nmax)
  -- degree of dual pullback is negative of degree of M, via Picard classes
  have hdualEq : PMd.eulerDegree k = - (PM.eulerDegree k) := by
    have h1 : TauCeti.AlgebraicGeometry.LineBundleClass.mk PMd = (TauCeti.AlgebraicGeometry.LineBundleClass.mk PM)⁻¹ := by
      have ha : TauCeti.AlgebraicGeometry.LineBundleClass.mk PMd = TauCeti.AlgebraicGeometry.LineBundleClass.pullback i (TauCeti.AlgebraicGeometry.LineBundleClass.mk M.dual) := by
        rw [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk]
      have hb : TauCeti.AlgebraicGeometry.LineBundleClass.mk M.dual = (TauCeti.AlgebraicGeometry.LineBundleClass.mk M)⁻¹ := by
        rw [TauCeti.AlgebraicGeometry.LineBundleClass.inv_mk]
      have hc : TauCeti.AlgebraicGeometry.LineBundleClass.pullback i (TauCeti.AlgebraicGeometry.LineBundleClass.mk M) = TauCeti.AlgebraicGeometry.LineBundleClass.mk PM := by
        rw [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk]
      rw [ha, hb, TauCeti.AlgebraicGeometry.LineBundleClass.pullback_inv, hc]
    have h2 : TauCeti.AlgebraicGeometry.LineBundleClass.mk PMd = TauCeti.AlgebraicGeometry.LineBundleClass.mk (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual PM) := by
      rw [h1, TauCeti.AlgebraicGeometry.LineBundleClass.inv_mk]
    obtain ⟨e⟩ := TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff.mp h2
    have h3 : PMd.eulerDegree k = (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual PM).eulerDegree k :=
      TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree_congr k e
    rw [h3, hdual PM]
  -- rewrite the goal using hPA, hPM
  rw [hPM]
  have hdegA : oneCyclePairing f A ((curveEquivalence Y).symm (Finsupp.single x 1)) = PA.eulerDegree k := hPA
  rw [hdegA]
  -- inequalities: n·dA + dM ≥ 0 and n·dA - dM ≥ 0
  have hineq1 : (0:ℤ) ≤ ((N * nmax : ℕ) : ℤ) * PA.eulerDegree k + PM.eulerDegree k := by
    linarith [hdegM, hcalcM]
  have hineq2 : (0:ℤ) ≤ ((N * nmax : ℕ) : ℤ) * PA.eulerDegree k - PM.eulerDegree k := by
    have h := hdegMd
    rw [hcalcMd, hdualEq] at h
    linarith [h]
  -- combine to absolute value
  have habs : |PM.eulerDegree k| ≤ ((N * nmax : ℕ) : ℤ) * PA.eulerDegree k := by
    apply abs_le.mpr
    constructor <;> linarith [hineq1, hineq2]
  -- transfer to the pairing form: n * (A·C) = (N*nmax) * dA
  have hn_eq : (n : ℤ) = ((N * nmax : ℕ) : ℤ) := by simp [n]
  calc
    |PM.eulerDegree k| ≤ ((N * nmax : ℕ) : ℤ) * PA.eulerDegree k := habs
    _ = (n : ℤ) * PA.eulerDegree k := by rw [← hn_eq]
