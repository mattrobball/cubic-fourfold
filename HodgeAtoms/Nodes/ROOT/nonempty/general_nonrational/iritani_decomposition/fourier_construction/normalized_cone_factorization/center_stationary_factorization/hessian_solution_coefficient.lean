module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.coordinate_left_derivative
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series.coordinate_derivations.graded_completion_extension
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Order.Prod.Lex.Basic

import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.coordinate_left_derivative.api
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.coordinate_shift_flbc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.connection_reindex_aux

public noncomputable section

namespace HodgeAtoms

open scoped Classical in
/-- The coordinates of a positive power of `z⁻¹` in the genus-zero fundamental solution are the
Hessian of the potential contracted with the dual basis. The hypothesis `hess` is the comparison of
the pairing with the second left derivatives in the finite jet coordinates. -/
theorem fundamentalSolution_repr_eq_hessian
    {H D : Type} [AddCommGroup H] [Module ℂ H] [Zero D] {L : ℕ}
    (b : Module.Basis (Fin L) ℂ H) (degree : Fin L → ℕ) (dim : ℕ)
    (B : H ≃ₗ[ℂ] Module.Dual ℂ H) (cor : D → ℕ → List H → Module.Dual ℂ H)
    (dual : (Fin L → ℂ) ≃ₗ[ℂ] (Fin L → ℂ))
    (hdual : ∀ a c, (∑ i, B (b c) (b i) * dual (Pi.single a 1) i) = if c = a then 1 else 0)
    (hdeg : ∀ a c, dual (Pi.single a 1) c ≠ 0 → degree a + degree c = 2 * dim)
    (hsymm : ∀ a c, dual (Pi.single a 1) c =
      (-1 : ℂ) ^ ((degree a : ZMod 2).val * (degree c : ZMod 2).val) * dual (Pi.single c 1) a)
    (f : ((ℕ ×ₗ Fin L) →₀ ℕ) → D → ℂ)
    (hess : ∀ (d : D) (m : Fin L →₀ ℕ) (a c : Fin L) (k : ℕ),
      let L2 := Fin (k + 1) ×ₗ Fin L
      let primary (i : Fin L) : L2 := (0, i)
      let parity (j : L2) : ZMod 2 := degree j.2
      let includeJet (j : L2) : ℕ ×ₗ Fin L := (j.1.val, j.2)
      let jet (v : {v : L2 →₀ ℕ // ∀ j, parity j = 1 → v j ≤ 1}) :=
        f (Finsupp.mapDomain includeJet v.val) d
      let index := Finsupp.mapDomain primary m
      B (genusZeroFundamentalSolution B b (fun a => decide (degree a % 2 = 1)) cor (b a)
          (decide (degree a % 2 = 1)) d m (k + 1)) (b c) =
        if h : ∀ j, parity j = 1 → index j ≤ 1 then
          (-1 : ℂ) ^ k * coordinateShift parity (primary a)
            (coordinateShift parity (Fin.last k, c) jet) ⟨index, h⟩ else 0)
    (d : D) (P : Fin L →₀ ℕ) (t a : Fin L) (k : ℕ) :
    let θ : ℕ ×ₗ Fin L → ℤ := fun j => (degree (ofLex j).2 : ℤ)
    b.repr (genusZeroFundamentalSolution B b (fun a => decide (degree a % 2 = 1)) cor (b t)
        (decide (degree t % 2 = 1)) d P (k + 1)) a =
      ∑ c, dual (Pi.single c 1) a * (-1 : ℂ) ^ (k + degree c) *
        coordinateLeftDerivative θ (toLex (0, t))
          (coordinateLeftDerivative θ (toLex (k, c)) fun m => f m d)
          (P.mapDomain fun i => toLex (0, i)) := by
  classical
  let d0 : D := ‹D›
  dsimp only
  let L2 := Fin (k + 1) ×ₗ Fin L
  let primary : Fin L → L2 := fun i => (0, i)
  let degK : L2 → ℕ := fun j => degree j.2
  let θ : ℕ ×ₗ Fin L → ℤ := fun j => (degree (ofLex j).2 : ℤ)
  let incFun : L2 → ℕ ×ₗ Fin L := fun j => (j.1.val, j.2)
  let incEmb : L2 ↪ ℕ ×ₗ Fin L := ⟨incFun, by
    intro x y hxy
    exact Prod.ext (Fin.ext (congrArg (fun z : ℕ ×ₗ Fin L => z.1) hxy))
      (congrArg (fun z : ℕ ×ₗ Fin L => z.2) hxy)⟩
  have incStrict : StrictMono (incEmb : L2 → ℕ ×ₗ Fin L) := by
    intro x y hxy
    change toLex (x.1.val, x.2) < toLex (y.1.val, y.2)
    rw [Prod.Lex.toLex_lt_toLex]
    rcases (Prod.Lex.lt_iff.mp hxy) with hx | ⟨hx, hy⟩
    · exact Or.inl (Fin.lt_def.mp hx)
    · exact Or.inr ⟨congrArg (fun z : Fin (k + 1) => z.val) hx, hy⟩
  let primFun : Fin L → ℕ ×ₗ Fin L := fun i => toLex (0, i)
  let primEmb : Fin L ↪ ℕ ×ₗ Fin L := ⟨primFun, by
    intro x y hxy
    have h := congrArg (fun z : ℕ ×ₗ Fin L => (ofLex z).2) hxy
    simpa [primFun] using h⟩
  have primStrict : StrictMono (primEmb : Fin L → ℕ ×ₗ Fin L) := by
    intro x y hxy
    change toLex (0, x) < toLex (0, y)
    rw [Prod.Lex.toLex_lt_toLex]
    exact Or.inr ⟨rfl, hxy⟩
  let θK : L2 → ℤ := fun j => (degK j : ℤ)
  have hθinc : ∀ j : L2, Odd (θ (incEmb j)) ↔ Odd (θK j) := by
    intro j
    rfl
  have hθprim : ∀ j : Fin L, Odd (θ (primEmb j)) ↔ Odd ((degree j : ℤ)) := by
    intro j
    rfl
  let x := genusZeroFundamentalSolution B b (fun a => decide (degree a % 2 = 1)) cor (b t)
      (decide (degree t % 2 = 1)) d0 P (k + 1)
  let index : L2 →₀ ℕ := Finsupp.mapDomain primary P
  let P0 : ℕ ×ₗ Fin L →₀ ℕ := P.mapDomain (fun i => toLex (0, i))
  let Idx := {v : L2 →₀ ℕ // ∀ j : L2, (degK j : ZMod 2) = 1 → v j ≤ 1}
  let jet : Idx → ℂ := fun v => f (Finsupp.mapDomain incEmb v.val) d0
  let j1 : L2 := primary t
  let P1 : ℕ ×ₗ Fin L →₀ ℕ := P0 + Finsupp.single (toLex (0, t)) 1
  have hBx (i : Fin L) :
      B x (b i) = ∑ c : Fin L, b.repr x c * B (b c) (b i) := by
    have hsum := b.sum_repr x
    calc
      B x (b i) = B (∑ c : Fin L, b.repr x c • b c) (b i) := by rw [hsum]
      _ = (∑ c : Fin L, B (b.repr x c • b c)) (b i) := by
            have hm := map_sum (B : H →ₗ[ℂ] Module.Dual ℂ H)
              (fun c : Fin L => b.repr x c • b c) Finset.univ
            simpa using congrArg (fun g : Module.Dual ℂ H => g (b i)) hm
      _ = ∑ c : Fin L, B (b.repr x c • b c) (b i) := by
            simpa using LinearMap.sum_apply Finset.univ
              (fun c : Fin L => B (b.repr x c • b c)) (b i)
      _ = ∑ c : Fin L, b.repr x c * B (b c) (b i) := by
            apply Finset.sum_congr rfl
            intro c _
            change (B : H →ₗ[ℂ] Module.Dual ℂ H) (b.repr x c • b c) (b i) =
              b.repr x c * (B (b c)) (b i)
            rw [map_smul (B : H →ₗ[ℂ] Module.Dual ℂ H), LinearMap.smul_apply, smul_eq_mul]
            rfl
  have hrepr : b.repr x a =
      ∑ i : Fin L, B x (b i) * dual (Pi.single a 1) i := by
    symm
    calc
      (∑ i : Fin L, B x (b i) * dual (Pi.single a 1) i)
          = ∑ i : Fin L, (∑ c : Fin L, b.repr x c * B (b c) (b i)) *
              dual (Pi.single a 1) i := by
                apply Finset.sum_congr rfl
                intro i _
                rw [hBx i]
      _ = ∑ i : Fin L, ∑ c : Fin L,
              (b.repr x c * B (b c) (b i)) * dual (Pi.single a 1) i := by
                apply Finset.sum_congr rfl
                intro i _
                rw [Finset.sum_mul]
      _ = ∑ c : Fin L, ∑ i : Fin L,
              (b.repr x c * B (b c) (b i)) * dual (Pi.single a 1) i := by
                rw [Finset.sum_comm]
      _ = ∑ c : Fin L, b.repr x c *
              (∑ i : Fin L, B (b c) (b i) * dual (Pi.single a 1) i) := by
                apply Finset.sum_congr rfl
                intro c _
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro i _
                ring
      _ = ∑ c : Fin L, b.repr x c * (if c = a then (1 : ℂ) else 0) := by
                apply Finset.sum_congr rfl
                intro c _
                rw [hdual a c]
      _ = ∑ c : Fin L, if c = a then b.repr x c else 0 := by
                apply Finset.sum_congr rfl
                intro c _
                split_ifs with hca
                · subst hca
                  simp
                · simp
      _ = b.repr x a := by
                simp
  have hsign_val (n : ℕ) :
      (-1 : ℂ) ^ ((n : ZMod 2).val) = (-1 : ℂ) ^ n := by
    rw [ZMod.val_natCast 2 n]
    exact (neg_one_pow_eq_pow_mod_two (R := ℂ) n).symm
  have hpar_prod (a c : Fin L) (hsum : degree a + degree c = 2 * dim) :
      (degree a : ZMod 2).val * (degree c : ZMod 2).val =
        (degree c : ZMod 2).val := by
    have hmod : degree a % 2 = degree c % 2 := by omega
    have hva : (degree a : ZMod 2).val = degree a % 2 := ZMod.val_natCast 2 (degree a)
    have hvc : (degree c : ZMod 2).val = degree c % 2 := ZMod.val_natCast 2 (degree c)
    rw [hva, hvc, hmod]
    have hlt : degree c % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have hcases : degree c % 2 = 0 ∨ degree c % 2 = 1 := by omega
    rcases hcases with h0 | h1
    · simp [h0]
    · simp [h1]
  have hterm_swap (i : Fin L) :
      B x (b i) * dual (Pi.single a 1) i =
        B x (b i) * ((-1 : ℂ) ^ (degree i) * dual (Pi.single i 1) a) := by
    by_cases hz : dual (Pi.single i 1) a = 0
    · have hza : dual (Pi.single a 1) i = 0 := by
        rw [hsymm a i, hz, mul_zero]
      simp [hza, hz]
    · have hsum := hdeg i a hz
      have hsum' : degree a + degree i = 2 * dim := by omega
      have hsign := hpar_prod a i hsum'
      have hpow : (-1 : ℂ) ^ ((degree a : ZMod 2).val * (degree i : ZMod 2).val) =
          (-1 : ℂ) ^ (degree i) := by
        rw [hsign, hsign_val (degree i)]
      rw [hsymm a i, hpow]
  have hrepr_swapped : b.repr x a =
      ∑ i : Fin L, B x (b i) * ((-1 : ℂ) ^ (degree i) * dual (Pi.single i 1) a) := by
    rw [hrepr]
    apply Finset.sum_congr rfl
    intro i _
    exact hterm_swap i
  have hinc_j1 : incEmb j1 = toLex (0, t) := by
    change incFun j1 = toLex (0, t)
    rfl
  have hmap_index : Finsupp.mapDomain incEmb index = P0 := by
    change Finsupp.mapDomain incEmb (Finsupp.mapDomain primary P) =
      Finsupp.mapDomain (fun i : Fin L => toLex (0, i)) P
    rw [← Finsupp.mapDomain_comp]
    rfl
  have hmap_add_j1 : Finsupp.mapDomain incEmb (index + Finsupp.single j1 1) = P1 := by
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, hmap_index, hinc_j1]
  have flbc_zero_of_bad : ∀ (j : L2) (m : L2 →₀ ℕ),
      ¬ (∀ t : L2, (degK t : ZMod 2) = 1 →
          m t + Finsupp.single j 1 t ≤ 1) →
      fourierLeftBulkCoefficient θK j m = 0 := by
    intro j m hbad
    have hex : ∃ t : L2, (degK t : ZMod 2) = 1 ∧
        1 < m t + Finsupp.single j (1 : ℕ) t := by
      by_contra hno
      apply hbad
      intro t ht
      by_contra hle
      exact hno ⟨t, ht, by omega⟩
    obtain ⟨t, htpar, htgt⟩ := hex
    apply fourierLeftBulkCoefficient_eq_zero_of_repeated_odd θK j m
    refine ⟨t, ?_, htgt⟩
    have hodd : Odd (degK t) := (zmod2_natCast_eq_one_iff_odd (degK t)).mp htpar
    simpa [θK] using (Int.odd_natCast (degK t)).mpr hodd
  have flbc_out_zero_of_bad :
      ¬ (∀ t : L2, (degK t : ZMod 2) = 1 →
          index t + Finsupp.single j1 1 t ≤ 1) →
      fourierLeftBulkCoefficient θ (toLex (0, t)) P0 = 0 := by
    intro hbad
    have hzeroK := flbc_zero_of_bad j1 index hbad
    have hmap := fourierLeftBulkCoefficient_mapDomain incEmb incStrict θK θ hθinc j1 index
    rw [hinc_j1, hmap_index, hzeroK] at hmap
    exact hmap
  have step : ∀ (G : Idx → ℂ) (I0 : Idx) (j : L2),
      coordinateShift (fun t : L2 => (degK t : ZMod 2)) j G I0 =
        (fourierLeftBulkCoefficient θ (incEmb j)
          (Finsupp.mapDomain incEmb I0.val) : ℂ) *
          (if h : ∀ t : L2, (degK t : ZMod 2) = 1 →
              I0.val t + Finsupp.single j 1 t ≤ 1 then
            G ⟨I0.val + Finsupp.single j 1, h⟩ else 0) := by
    intro G I0 j
    by_cases h : ∀ t : L2, (degK t : ZMod 2) = 1 →
        I0.val t + Finsupp.single j 1 t ≤ 1
    · rw [dif_pos h]
      have h1 := coordinateShift_eq_fourierLeftBulkCoefficient (R := ℂ) degK j G I0 h
      have h2 := fourierLeftBulkCoefficient_mapDomain incEmb incStrict θK θ hθinc j I0.val
      rw [h1, h2]
    · rw [dif_neg h]
      have hzero : coordinateShift (fun t : L2 => (degK t : ZMod 2)) j G I0 = 0 := by
        rw [coordinateShift_apply]
        have hnc : ¬ (∀ t : L2, (degK t : ZMod 2) = 1 →
            (((I0.val + Finsupp.single j (1 : ℕ)) : L2 →₀ ℕ) t) ≤ 1) := by
          intro hc
          apply h
          intro t ht
          have := hc t ht
          simpa only [Finsupp.add_apply] using this
        simp only [dite_eq_right hnc]
      rw [hzero, mul_zero]
  have hhess : ∀ i : Fin L,
      B x (b i) =
        if h : ∀ j : L2, (degK j : ZMod 2) = 1 → index j ≤ 1 then
          (-1 : ℂ) ^ k *
            coordinateShift (fun j : L2 => (degK j : ZMod 2)) (primary t)
              (coordinateShift (fun j : L2 => (degK j : ZMod 2)) (Fin.last k, i) jet)
              ⟨index, h⟩
        else 0 := by
    intro i
    have h := hess d0 P t i k
    dsimp only at h
    exact h
  by_cases hP : ∀ j : L2, (degK j : ZMod 2) = 1 → index j ≤ 1
  · have hcompare : ∀ i : Fin L,
        coordinateShift (fun j : L2 => (degK j : ZMod 2)) (primary t)
          (coordinateShift (fun j : L2 => (degK j : ZMod 2)) (Fin.last k, i) jet)
          ⟨index, hP⟩ =
        coordinateLeftDerivative θ (toLex (0, t))
          (coordinateLeftDerivative θ (toLex (k, i)) fun m => f m d0) P0 := by
      intro i
      let j2 : L2 := (Fin.last k, i)
      let G : Idx → ℂ := coordinateShift (fun j : L2 => (degK j : ZMod 2)) j2 jet
      change coordinateShift (fun j : L2 => (degK j : ZMod 2)) j1 G ⟨index, hP⟩ =
        coordinateLeftDerivative θ (toLex (0, t))
          (coordinateLeftDerivative θ (toLex (k, i)) fun m => f m d0) P0
      have hinc_j2 : incEmb j2 = toLex (k, i) := by
        change incFun j2 = toLex (k, i)
        rfl
      have houter := step G ⟨index, hP⟩ j1
      rw [hinc_j1, hmap_index] at houter
      by_cases hOut : ∀ t : L2, (degK t : ZMod 2) = 1 →
          index t + Finsupp.single j1 1 t ≤ 1
      · rw [dif_pos hOut] at houter
        let I1 : Idx := ⟨index + Finsupp.single j1 1, hOut⟩
        have hmap_I1 : Finsupp.mapDomain incEmb I1.val = P1 := by
          change Finsupp.mapDomain incEmb (index + Finsupp.single j1 1) = P1
          exact hmap_add_j1
        have hmap_I1_j2 : Finsupp.mapDomain incEmb (I1.val + Finsupp.single j2 1) =
            P1 + Finsupp.single (toLex (k, i)) 1 := by
          change Finsupp.mapDomain incEmb
              ((index + Finsupp.single j1 1) + Finsupp.single j2 1) =
            P1 + Finsupp.single (toLex (k, i)) 1
          rw [Finsupp.mapDomain_add, hmap_add_j1, Finsupp.mapDomain_single, hinc_j2]
        have hinner := step jet I1 j2
        rw [hinc_j2, hmap_I1] at hinner
        by_cases hIn : ∀ t : L2, (degK t : ZMod 2) = 1 →
            I1.val t + Finsupp.single j2 1 t ≤ 1
        · rw [dif_pos hIn] at hinner
          have hjet : jet ⟨I1.val + Finsupp.single j2 1, hIn⟩ =
              f (P1 + Finsupp.single (toLex (k, i)) 1) d0 := by
            dsimp [jet]
            rw [hmap_I1_j2]
          have hLHS :
              coordinateShift (fun j : L2 => (degK j : ZMod 2)) j1 G ⟨index, hP⟩ =
                (fourierLeftBulkCoefficient θ (toLex (0, t)) P0 : ℂ) *
                  ((fourierLeftBulkCoefficient θ (toLex (k, i)) P1 : ℂ) *
                    f (P1 + Finsupp.single (toLex (k, i)) 1) d0) := by
            calc
              coordinateShift (fun j : L2 => (degK j : ZMod 2)) j1 G ⟨index, hP⟩
                  = (fourierLeftBulkCoefficient θ (toLex (0, t)) P0 : ℂ) *
                      G ⟨index + Finsupp.single j1 1, hOut⟩ := houter
              _ = (fourierLeftBulkCoefficient θ (toLex (0, t)) P0 : ℂ) *
                      coordinateShift (fun j : L2 => (degK j : ZMod 2)) j2 jet I1 := by
                    rfl
              _ = (fourierLeftBulkCoefficient θ (toLex (0, t)) P0 : ℂ) *
                      ((fourierLeftBulkCoefficient θ (toLex (k, i)) P1 : ℂ) *
                        jet ⟨I1.val + Finsupp.single j2 1, hIn⟩) := by rw [hinner]
              _ = (fourierLeftBulkCoefficient θ (toLex (0, t)) P0 : ℂ) *
                      ((fourierLeftBulkCoefficient θ (toLex (k, i)) P1 : ℂ) *
                        f (P1 + Finsupp.single (toLex (k, i)) 1) d0) := by rw [hjet]
          have hRHS :
              coordinateLeftDerivative θ (toLex (0, t))
                  (coordinateLeftDerivative θ (toLex (k, i)) fun m => f m d0) P0 =
                (fourierLeftBulkCoefficient θ (toLex (0, t)) P0 : ℂ) *
                  ((fourierLeftBulkCoefficient θ (toLex (k, i)) P1 : ℂ) *
                    f (P1 + Finsupp.single (toLex (k, i)) 1) d0) := by
            simp only [coordinateLeftDerivative_apply, zsmul_eq_mul]
            dsimp only [P1]
          rw [hLHS, hRHS]
        · rw [dif_neg hIn] at hinner
          have hflbcIn_zero : fourierLeftBulkCoefficient θ (toLex (k, i)) P1 = 0 := by
            have hzeroK := flbc_zero_of_bad j2 I1.val hIn
            have hmap := fourierLeftBulkCoefficient_mapDomain incEmb incStrict θK θ hθinc j2 I1.val
            rw [hinc_j2, hmap_I1, hzeroK] at hmap
            exact hmap
          have hGzero : G ⟨index + Finsupp.single j1 1, hOut⟩ = 0 := by
            change coordinateShift (fun j : L2 => (degK j : ZMod 2)) j2 jet I1 = 0
            rw [hinner]
            simp
          have hLHSzero :
              coordinateShift (fun j : L2 => (degK j : ZMod 2)) j1 G ⟨index, hP⟩ = 0 := by
            rw [houter, hGzero, mul_zero]
          have hRHSzero :
              coordinateLeftDerivative θ (toLex (0, t))
                  (coordinateLeftDerivative θ (toLex (k, i)) fun m => f m d0) P0 = 0 := by
            have hfl := hflbcIn_zero
            dsimp only [P1] at hfl
            simp only [coordinateLeftDerivative_apply, hfl, zero_smul, smul_zero]
          rw [hLHSzero, hRHSzero]
      · rw [dif_neg hOut] at houter
        have hLHSzero :
            coordinateShift (fun j : L2 => (degK j : ZMod 2)) j1 G ⟨index, hP⟩ = 0 := by
          simpa using houter
        have hRHSzero :
            coordinateLeftDerivative θ (toLex (0, t))
                (coordinateLeftDerivative θ (toLex (k, i)) fun m => f m d0) P0 = 0 := by
          have hfl := flbc_out_zero_of_bad hOut
          simp only [coordinateLeftDerivative_apply, hfl, zero_smul, smul_zero]
        rw [hLHSzero, hRHSzero]
    have hcalc :
        b.repr x a =
          ∑ i : Fin L, dual (Pi.single i 1) a * (-1 : ℂ) ^ (k + degree i) *
            coordinateLeftDerivative θ (toLex (0, t))
              (coordinateLeftDerivative θ (toLex (k, i)) fun m => f m d0) P0 := by
      calc
        b.repr x a
            = ∑ i : Fin L, dual (Pi.single i 1) a * (-1 : ℂ) ^ (degree i) * B x (b i) := by
                rw [hrepr_swapped]
                apply Finset.sum_congr rfl
                intro i _
                ring
        _ = ∑ i : Fin L, dual (Pi.single i 1) a * (-1 : ℂ) ^ (degree i) *
                ((-1 : ℂ) ^ k *
                  coordinateShift (fun j : L2 => (degK j : ZMod 2)) (primary t)
                    (coordinateShift (fun j : L2 => (degK j : ZMod 2)) (Fin.last k, i) jet)
                    ⟨index, hP⟩) := by
                apply Finset.sum_congr rfl
                intro i _
                rw [hhess i, dif_pos hP]
        _ = ∑ i : Fin L, dual (Pi.single i 1) a * (-1 : ℂ) ^ (k + degree i) *
                coordinateLeftDerivative θ (toLex (0, t))
                  (coordinateLeftDerivative θ (toLex (k, i)) fun m => f m d0) P0 := by
                apply Finset.sum_congr rfl
                intro i _
                rw [hcompare i]
                ring_nf
    exact hcalc
  · have hLHSzero : b.repr x a = 0 := by
      rw [hrepr]
      apply Finset.sum_eq_zero
      intro i _
      rw [hhess i, dif_neg hP]
      simp
    have hbad : ¬ (∀ t : L2, (degK t : ZMod 2) = 1 →
        index t + Finsupp.single j1 1 t ≤ 1) := by
      intro hgood
      apply hP
      intro t ht
      have h := hgood t ht
      omega
    have hRHSzero : ∀ i : Fin L,
        coordinateLeftDerivative θ (toLex (0, t))
          (coordinateLeftDerivative θ (toLex (k, i)) fun m => f m d0) P0 = 0 := by
      intro i
      have hfl := flbc_out_zero_of_bad hbad
      simp only [coordinateLeftDerivative_apply, hfl, zero_smul, smul_zero]
    have hfun :
        (∑ i : Fin L, dual (Pi.single i 1) a * (-1 : ℂ) ^ (k + degree i) *
            coordinateLeftDerivative θ (toLex (0, t))
              (coordinateLeftDerivative θ (toLex (k, i)) fun m => f m d0) P0) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      simp [hRHSzero i]
    rw [hLHSzero, hfun]

end HodgeAtoms
