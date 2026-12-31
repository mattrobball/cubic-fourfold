module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.projective_subdivision
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.projective_cobordism_exists.graph_fan_exists.negative_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.projective_realization.exponents.linear_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.projective_realization.exponents.large_multiple
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.projective_realization.exponents.face_extension

/-!
# Exponents of a projective subdivision

A projective subdivision of a regular cone complex is given by a set of monomials on each cell,
compatible with the faces: the exponents which lie above a large multiple of the support function.
-/

public section

namespace HodgeAtoms

universe u

/-- A projective subdivision of a regular cone complex has a set of exponents on the rays of every
cell, compatible with the restriction to faces, such that on every cone `σ` of the subdivision one
exponent `a₀` is smallest and the differences `a - a₀` generate the integral linear forms which are
nonnegative on `σ`. -/
theorem ConeComplex.Subdivision.IsProjective.exists_exponents {K : ConeComplex.{u}}
    {Δ : K.Subdivision} (hproj : Δ.IsProjective) [∀ c : K.Cell, Fintype (K.rays c)] :
    ∃ A : ∀ c : K.Cell, Set (K.rays c → ℕ),
      (∀ (c d : K.Cell) (h : K.rays d ⊆ K.rays c), K.faceLE d c →
        (fun a r => a (Set.inclusion h r)) '' A c = A d) ∧
      ∀ c, ∀ σ ∈ (Δ.fan c).cones, ∃ a₀ ∈ A c,
        (∀ a ∈ A c, ∀ v ∈ σ, ∑ r, (a₀ r : ℝ) * v r ≤ ∑ r, (a r : ℝ) * v r) ∧
        ∀ u : K.rays c → ℤ, (∀ v ∈ σ, 0 ≤ ∑ r, (u r : ℝ) * v r) →
          u ∈ AddSubmonoid.closure ((fun a r => (a r : ℤ) - a₀ r) '' A c) := by
  classical
  obtain ⟨ψ, m, N, t, htclose, hface, hint, hm, hψneg, hgen⟩ := exists_exponents_data hproj
  obtain ⟨hcell, -, -, -, -, -, -, -⟩ := PreConeComplex.isRegular_iff.1 K.isRegular
  haveI : Finite K.Cell := hcell
  haveI : Fintype K.Cell := Fintype.ofFinite _
  have hsingle0 : ∀ (c : K.Cell) (r : K.rays c), (0 : K.rays c → ℝ) ≤ Pi.single r 1 := by
    intro c r s
    by_cases hs : s = r
    · subst hs
      rw [Pi.single_eq_same]
      exact zero_le_one
    · rw [Pi.single_eq_of_ne hs]
      exact le_refl 0
  have hsingle0' : ∀ (c : K.Cell) (r : K.rays c), (Pi.single r (1 : ℝ) : K.rays c → ℝ) ≠ 0 := by
    intro c r h0
    have h1 := congrFun h0 r
    rw [Pi.single_eq_same] at h1
    exact one_ne_zero h1
  refine ⟨fun c => {a : K.rays c → ℕ | ∀ v : K.rays c → ℝ, 0 ≤ v →
      (N : ℝ) * (-ψ c v) ≤ ∑ r, (a r : ℝ) * v r}, ?_, ?_⟩
  · intro c d h hdc
    exact face_restrict_image ψ m hface hm N c d h hdc
  · intro c σ hσ
    have ha₀' : ∀ r : K.rays c, ((N : ℝ) • (-m c σ hσ)) (Pi.single r 1) =
        (N : ℝ) * (-m c σ hσ) (Pi.single r 1) := by
      intro r
      rw [LinearMap.smul_apply, smul_eq_mul]
    obtain ⟨a₀, ha₀⟩ := exists_nat_apply_single_eq ((N : ℝ) • (-m c σ hσ)) (by
      intro r
      obtain ⟨k, hk⟩ := hint c σ hσ (Pi.single r 1)
      have hk' : m c σ hσ (Pi.single r (1 : ℝ)) = (k : ℝ) := by
        rw [← castAddHom_compLeft_single r]
        exact hk
      refine ⟨(N : ℤ) * (-k), ?_⟩
      rw [ha₀' r]
      simp only [LinearMap.neg_apply]
      rw [hk']
      push_cast
      ring) (by
      intro r
      have h1 := (hm c σ hσ (Pi.single r 1) (hsingle0 c r)).1
      have h2 : ψ c (Pi.single r (1 : ℝ)) < 0 := hψneg c _ (hsingle0 c r) (hsingle0' c r)
      rw [ha₀' r]
      have h3 : (0 : ℝ) ≤ (N : ℝ) * (-ψ c (Pi.single r (1 : ℝ))) :=
        mul_nonneg (Nat.cast_nonneg N) (by linarith)
      have h4 : (N : ℝ) * (-ψ c (Pi.single r (1 : ℝ))) ≤
          (N : ℝ) * (-m c σ hσ) (Pi.single r 1) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg N)
      linarith)
    have hsuma₀ : ∀ v : K.rays c → ℝ, ∑ r, (a₀ r : ℝ) * v r = (N : ℝ) * (-m c σ hσ) v := by
      intro v
      calc ∑ r, (a₀ r : ℝ) * v r
          = ∑ r, ((N : ℝ) • (-m c σ hσ)) (Pi.single r 1) * v r :=
            Finset.sum_congr rfl fun r _ => by rw [ha₀ r]
        _ = ∑ r, v r * ((N : ℝ) • (-m c σ hσ)) (Pi.single r 1) :=
            Finset.sum_congr rfl fun r _ => mul_comm _ _
        _ = ((N : ℝ) • (-m c σ hσ)) v := (linearMap_apply_eq_sum_single _ _).symm
        _ = (N : ℝ) * (-m c σ hσ) v := by rw [LinearMap.smul_apply, smul_eq_mul]
    refine ⟨a₀, ?_, ?_, ?_⟩
    · intro v hv
      rw [hsuma₀ v]
      exact mul_le_mul_of_nonneg_left (hm c σ hσ v hv).1 (Nat.cast_nonneg N)
    · intro a ha v hvσ
      have hv0 : 0 ≤ v := by
        have h1 : v ∈ (Δ.fan c).support := ((Δ.fan c).mem_support).2 ⟨σ, hσ, hvσ⟩
        rw [Δ.support_eq c] at h1
        exact (PointedCone.mem_positive ℝ _).1 h1
      have e1 : (-m c σ hσ) v = -ψ c v := (hm c σ hσ v hv0).2.2 hvσ
      rw [hsuma₀ v, e1]
      exact ha v hv0
    · intro u hu
      obtain ⟨Φ, hΦval, hΦform⟩ := exists_form_realCharacter_eq_sum (Δ.fan c).lattice u
      have hΦdual : Φ ∈ TauCeti.Toric.dualSemigroup (Δ.fan c).lattice σ := by
        rw [TauCeti.Toric.mem_dualSemigroup]
        intro x hx
        rw [hΦform x]
        exact hu x hx
      have ha₀'' : ∀ r : K.rays c, (a₀ r : ℝ) = (N : ℝ) * (-m c σ hσ) (Pi.single r 1) := by
        intro r
        rw [ha₀ r, ha₀' r]
      have hmain : ∀ x : TauCeti.Toric.dualSemigroup (Δ.fan c).lattice σ,
          x ∈ t c σ hσ → (fun r => x.1 (Pi.single r 1)) ∈
            AddSubmonoid.closure ((fun a r => (a r : ℤ) - (a₀ r : ℤ)) ''
              {a : K.rays c → ℕ | ∀ v : K.rays c → ℝ, 0 ≤ v →
                (N : ℝ) * (-ψ c v) ≤ ∑ r, (a r : ℝ) * v r}) := by
        intro x hx
        have hbnn : ∀ r : K.rays c, 0 ≤ (a₀ r : ℤ) + x.1 (Pi.single r 1) := by
          intro r
          have hG : (Δ.fan c).lattice.realCharacter x.1 (Pi.single r (1 : ℝ)) =
              (x.1 (Pi.single r 1) : ℝ) := by
            rw [← castAddHom_compLeft_single r]
            exact TauCeti.Toric.IsIntegralLattice.realCharacter_apply _ _ _
          have hcast : (((a₀ r : ℤ) + x.1 (Pi.single r 1) : ℤ) : ℝ) =
              (N : ℝ) * (-m c σ hσ) (Pi.single r 1) + (x.1 (Pi.single r 1) : ℝ) := by
            push_cast
            rw [ha₀'' r]
          have hnnℝ : (0 : ℝ) ≤ (((a₀ r : ℤ) + x.1 (Pi.single r 1) : ℤ) : ℝ) := by
            rw [hcast, ← hG]
            have hle := hgen c σ hσ x hx (Pi.single r 1) (hsingle0 c r)
            have hψpos : (0 : ℝ) < -ψ c (Pi.single r (1 : ℝ)) := by
              have h2 := hψneg c _ (hsingle0 c r) (hsingle0' c r)
              linarith
            have hN0 : (0 : ℝ) ≤ (N : ℝ) * (-ψ c (Pi.single r (1 : ℝ))) :=
              mul_nonneg (Nat.cast_nonneg N) hψpos.le
            linarith
          exact_mod_cast hnnℝ
        have hbcast : ∀ r : K.rays c,
            ((fun r => ((a₀ r : ℤ) + x.1 (Pi.single r 1)).toNat) r : ℤ) =
              (a₀ r : ℤ) + x.1 (Pi.single r 1) :=
          fun r => Int.toNat_of_nonneg (hbnn r)
        have hbA : (fun r => ((a₀ r : ℤ) + x.1 (Pi.single r 1)).toNat) ∈
            {a : K.rays c → ℕ | ∀ v : K.rays c → ℝ, 0 ≤ v →
              (N : ℝ) * (-ψ c v) ≤ ∑ r, (a r : ℝ) * v r} := by
          intro v hv
          have hsum : ∑ r, (((a₀ r : ℤ) + x.1 (Pi.single r 1)).toNat : ℝ) * v r =
              (N : ℝ) * (-m c σ hσ) v + (Δ.fan c).lattice.realCharacter x.1 v := by
            calc ∑ r, (((a₀ r : ℤ) + x.1 (Pi.single r 1)).toNat : ℝ) * v r
                = ∑ r, ((N : ℝ) * (-m c σ hσ) (Pi.single r 1) +
                    (x.1 (Pi.single r 1) : ℝ)) * v r :=
                  Finset.sum_congr rfl fun r _ => by
                    have e1 : (((a₀ r : ℤ) + x.1 (Pi.single r 1)).toNat : ℝ) =
                        (((a₀ r : ℤ) + x.1 (Pi.single r 1) : ℤ) : ℝ) := by
                      exact_mod_cast hbcast r
                    rw [e1]
                    push_cast
                    rw [ha₀'' r]
              _ = (∑ r, v r * ((N : ℝ) • (-m c σ hσ)) (Pi.single r 1)) +
                    ∑ r, (x.1 (Pi.single r 1) : ℝ) * v r := by
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun r _ => ?_
                  rw [ha₀' r]
                  ring
              _ = (N : ℝ) * (-m c σ hσ) v + (Δ.fan c).lattice.realCharacter x.1 v := by
                  rw [linearMap_apply_eq_sum_single, realCharacter_eq_sum_single]
                  simp only [LinearMap.smul_apply, smul_eq_mul]
                  rw [Finset.mul_sum]
                  congr 1
                  exact Finset.sum_congr rfl fun r _ => by ring
          rw [hsum]
          exact hgen c σ hσ x hx v hv
        have hdiff : (fun r => x.1 (Pi.single r 1)) =
            (fun a r => (a r : ℤ) - (a₀ r : ℤ))
              (fun r => ((a₀ r : ℤ) + x.1 (Pi.single r 1)).toNat) := by
          funext r
          show x.1 (Pi.single r 1) =
            (((a₀ r : ℤ) + x.1 (Pi.single r 1)).toNat : ℤ) - (a₀ r : ℤ)
          rw [hbcast r]
          omega
        rw [hdiff]
        exact AddSubmonoid.subset_closure ⟨_, hbA, rfl⟩
      have hΦmem : (⟨Φ, hΦdual⟩ : TauCeti.Toric.dualSemigroup (Δ.fan c).lattice σ) ∈
          AddSubmonoid.closure ↑(t c σ hσ) := by
        rw [htclose c σ hσ]
        exact AddSubmonoid.mem_top _
      have key : ∀ x : TauCeti.Toric.dualSemigroup (Δ.fan c).lattice σ,
          x ∈ AddSubmonoid.closure ↑(t c σ hσ) →
            (fun r => x.1 (Pi.single r 1)) ∈
              AddSubmonoid.closure ((fun a r => (a r : ℤ) - (a₀ r : ℤ)) ''
                {a : K.rays c → ℕ | ∀ v : K.rays c → ℝ, 0 ≤ v →
                  (N : ℝ) * (-ψ c v) ≤ ∑ r, (a r : ℝ) * v r}) := by
        intro x hx
        induction hx using AddSubmonoid.closure_induction with
        | mem x hx => exact hmain x (Finset.mem_coe.1 hx)
        | zero =>
          have hz : (fun r => ((0 : TauCeti.Toric.dualSemigroup (Δ.fan c).lattice σ).1)
              (Pi.single r 1)) = 0 := by
            funext r
            simp
          rw [hz]
          exact AddSubmonoid.zero_mem _
        | add x y _ _ ihx ihy =>
          have hadd : (fun r => (x + y).1 (Pi.single r 1)) =
              (fun r => x.1 (Pi.single r 1)) + (fun r => y.1 (Pi.single r 1)) := by
            funext r
            simp [AddSubmonoid.coe_add]
          rw [hadd]
          exact AddSubmonoid.add_mem _ ihx ihy
      have hres := key ⟨Φ, hΦdual⟩ hΦmem
      have hvalΦ : (fun r => Φ (Pi.single r 1)) = u := funext hΦval
      have hres' : (fun r => Φ (Pi.single r 1)) ∈
          AddSubmonoid.closure ((fun a r => (a r : ℤ) - (a₀ r : ℤ)) ''
            {a : K.rays c → ℕ | ∀ v : K.rays c → ℝ, 0 ≤ v →
              (N : ℝ) * (-ψ c v) ≤ ∑ r, (a r : ℝ) * v r}) := hres
      rw [hvalΦ] at hres'
      exact hres'

end HodgeAtoms
