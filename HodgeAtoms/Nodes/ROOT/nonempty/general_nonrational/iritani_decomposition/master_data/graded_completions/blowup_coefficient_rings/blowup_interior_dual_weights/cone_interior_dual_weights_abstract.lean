module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Group.Submonoid.Operations
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Rat.Cast.Order
import Mathlib.RingTheory.Int.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

public section

namespace HodgeAtoms.BlowupCoefficientRings

universe u

/-- Abstract construction of strictly positive interior dual weights `ℓX` and `ℓXt` on
`A × (Fin 3 → ℤ)` for the two blowup cones `C_X` and `C_X̃` built from an effective monoid `QW`,
given a finite integer-coordinate embedding of `A` and a linear energy functional `e₀` on `QW`
that dominates all coordinates. -/
@[blueprint "blowup_cone_interior_dual_weights_abstract"]
theorem coneInteriorDualWeights_abstract
    {A : Type u} [AddCommGroup A]
    {b : ℕ} (φ : A →+ (Fin b → ℤ)) (hφ : Function.Injective φ)
    (QW : AddSubmonoid (A × (Fin 3 → ℤ)))
    (hQW2 : ∀ q ∈ QW, q.2 2 = 0)
    (hf1 : (0, (![1, -1, 0] : Fin 3 → ℤ)) ∈ QW)
    (hf2 : (0, (![0, 1, 0] : Fin 3 → ℤ)) ∈ QW)
    (e₀ : (A × (Fin 3 → ℤ)) →+ ℤ)
    (he₀_m : e₀ (0, ![0, 0, 1]) = 0)
    (he₀_nonneg : ∀ q ∈ QW, 0 ≤ e₀ q)
    (he₀_pos : ∀ q ∈ QW, q ≠ 0 → 0 < e₀ q)
    (C : ℕ)
    (hbound_A : ∀ q ∈ QW, ∀ j : Fin b, |φ q.1 j| ≤ (C : ℤ) * e₀ q)
    (hbound_0 : ∀ q ∈ QW, |q.2 0| ≤ (C : ℤ) * e₀ q)
    (hbound_1 : ∀ q ∈ QW, |q.2 1| ≤ (C : ℤ) * e₀ q) :
    let CX : AddSubmonoid (A × (Fin 3 → ℤ)) :=
      QW ⊔ AddSubmonoid.closure {(0, ![1, 0, -1])} ⊔ AddSubmonoid.closure {(0, ![0, -1, 1])}
    let CXt : AddSubmonoid (A × (Fin 3 → ℤ)) :=
      QW ⊔ AddSubmonoid.closure {(0, ![0, 1, -1])} ⊔ AddSubmonoid.closure {(0, ![0, 0, 1])}
    ∃ (ℓX : (A × (Fin 3 → ℤ)) →+ ℝ)
      (_ : ∀ x ∈ CX, x ≠ 0 → 0 < ℓX x)
      (_ : ℓX ∈ @interior _
        (TopologicalSpace.induced (fun f : (A × (Fin 3 → ℤ)) →+ ℝ => (f : _ → ℝ)) inferInstance)
        {f | ∀ c : CX, 0 ≤ f c.val})
      (ℓXt : (A × (Fin 3 → ℤ)) →+ ℝ)
      (_ : ∀ x ∈ CXt, x ≠ 0 → 0 < ℓXt x),
      ℓXt ∈ @interior _
        (TopologicalSpace.induced (fun f : (A × (Fin 3 → ℤ)) →+ ℝ => (f : _ → ℝ)) inferInstance)
        {f | ∀ c : CXt, 0 ≤ f c.val} := by
  classical
  intro CX CXt
  -- Step 1: Positivity inequalities a > p ≥ 1 for a = e₀(0,1,0,0) and p = e₀(0,0,1,0)
  let a : ℤ := e₀ ((0 : A), ![1, 0, 0])
  let p : ℤ := e₀ ((0 : A), ![0, 1, 0])
  have hp_pos : (0 : ℤ) < p := by
    apply he₀_pos _ hf2
    intro h0
    have h1 := congrFun (congrArg Prod.snd h0) 1
    simp at h1
  have hap_pos : (0 : ℤ) < a - p := by
    have hsum : ((0 : A), (![1, -1, 0] : Fin 3 → ℤ)) + ((0 : A), ![0, 1, 0]) =
        ((0 : A), ![1, 0, 0]) := by
      apply Prod.ext; · simp
      · funext i; fin_cases i <;> simp
    have h1 : e₀ ((0 : A), ![1, -1, 0]) + p = a := by
      have h := congrArg e₀ hsum
      rw [map_add] at h
      exact h
    have hpos : 0 < e₀ ((0 : A), ![1, -1, 0]) := by
      apply he₀_pos _ hf1
      intro h0
      have := congrFun (congrArg Prod.snd h0) 0
      simp at this
    omega
  -- Step 2: Finite ℤ-basis of A via Submodule.basisOfPid on range φ
  let φL : A →ₗ[ℤ] (Fin b → ℤ) := φ.toIntLinearMap
  have hφL_inj : Function.Injective φL := hφ
  let Rsub : Submodule ℤ (Fin b → ℤ) := LinearMap.range φL
  let pidB := Submodule.basisOfPid (Pi.basisFun ℤ (Fin b)) Rsub
  let s : ℕ := pidB.1
  let eAR : A ≃ₗ[ℤ] Rsub := LinearEquiv.ofInjective φL hφL_inj
  let B : Module.Basis (Fin s) ℤ A := pidB.2.map eAR.symm
  -- Step 3: Left inverse over ℚ for coordinate matrix T : (Fin s → ℚ) →ₗ[ℚ] (Fin b → ℚ)
  let T : (Fin s → ℚ) →ₗ[ℚ] (Fin b → ℚ) :=
    { toFun := fun x j => ∑ i : Fin s, x i * (φ (B i) j : ℚ)
      map_add' := fun x y => by
        funext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        funext j; simp [Finset.mul_sum, mul_assoc] }
  have hT_ker : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    let D : ℕ := ∏ i : Fin s, (x i).den
    have hD_pos : 0 < D :=
      Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => (x i).pos.ne')
    have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    have hdiv : ∀ i : Fin s, ∃ z : ℤ, (z : ℚ) = (D : ℚ) * x i := by
      intro i
      have hdvd : (x i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      obtain ⟨k, hk⟩ := hdvd
      refine ⟨(k : ℤ) * (x i).num, ?_⟩
      have hden_ne : ((x i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (x i).pos.ne'
      have hx_eq : ((x i).den : ℚ) * x i = ((x i).num : ℚ) := by
        conv_lhs => arg 2; rw [← Rat.num_div_den (x i)]
        exact mul_div_cancel₀ _ hden_ne
      have hmul : (D : ℚ) * x i = (k : ℚ) * ((x i).num : ℚ) := by
        rw [hk, Nat.cast_mul, mul_comm ((x i).den : ℚ) (k : ℚ), mul_assoc, hx_eq]
      rw [hmul]
      push_cast
      rfl
    choose z hz using hdiv
    let d : A := ∑ i : Fin s, z i • B i
    have hφd : φ d = 0 := by
      funext j
      have hq : (φ d j : ℚ) = 0 := by
        have h1 : (φ d j : ℚ) = ∑ i : Fin s, (z i : ℚ) * (φ (B i) j : ℚ) := by
          simp [d, map_sum, Finset.sum_apply, map_zsmul, Int.cast_sum, Int.cast_mul]
        rw [h1]
        have h2 : ∑ i : Fin s, (z i : ℚ) * (φ (B i) j : ℚ) = (D : ℚ) * T x j := by
          simp [T, hz, Finset.mul_sum, mul_assoc]
        rw [h2, hx]; simp
      exact_mod_cast hq
    have hd0 : d = 0 := hφ (by rw [hφd, map_zero])
    have hz0 : ∀ i : Fin s, z i = 0 := by
      intro i
      have hrep := congrArg (fun u => B.repr u i) hd0
      simpa [d, map_sum, map_zsmul, B.repr_self, Finsupp.single_apply] using hrep
    funext i
    have hxi : (D : ℚ) * x i = 0 := by rw [← hz i, hz0 i]; simp
    exact (mul_eq_zero.mp hxi).resolve_left hD_ne
  obtain ⟨Linv, hLinv⟩ := LinearMap.exists_leftInverse_of_injective T hT_ker
  -- Step 4: Linear coordinate bound on QW
  let M : ℝ := 1 + ∑ i : Fin s, ∑ j : Fin b, |(Linv (Pi.single j 1) i : ℝ)|
  have hM_nonneg : 0 ≤ M :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hcoord_bound : ∀ q ∈ QW,
      (∑ i : Fin s, |(B.repr q.1 i : ℝ)|) + (∑ j : Fin 3, |(q.2 j : ℝ)|) ≤
        ((M + 2) * (C : ℝ) + 1) * (e₀ q : ℝ) := by
    intro q hq
    have he0 : (0 : ℝ) ≤ (e₀ q : ℝ) := by exact_mod_cast he₀_nonneg q hq
    have hTx : T (fun i => (B.repr q.1 i : ℚ)) = fun j => (φ q.1 j : ℚ) := by
      funext j
      have hdecomp : q.1 = ∑ i : Fin s, (B.repr q.1 i) • B i := (B.sum_repr q.1).symm
      have hφq : φ q.1 j = ∑ i : Fin s, (B.repr q.1 i) * φ (B i) j := by
        conv_lhs => rw [hdecomp]
        rw [map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_zsmul, Pi.smul_apply, zsmul_eq_mul, Int.cast_id]
      rw [hφq]
      simp [T, Int.cast_sum, Int.cast_mul]
    have hrepr_eq : ∀ i : Fin s,
        (B.repr q.1 i : ℚ) = ∑ j : Fin b, (φ q.1 j : ℚ) * Linv (Pi.single j 1) i := by
      intro i
      have h1 : (fun i => (B.repr q.1 i : ℚ)) = Linv (fun j => (φ q.1 j : ℚ)) := by
        rw [← hTx]
        exact (LinearMap.congr_fun hLinv (fun i => (B.repr q.1 i : ℚ))).symm
      have h2 : (fun j : Fin b => (φ q.1 j : ℚ)) = ∑ j : Fin b, (φ q.1 j : ℚ) • Pi.single j 1 := by
        funext k; simp [Finset.sum_apply, Pi.single_apply]
      have h3 := congrFun h1 i
      rw [h2, map_sum] at h3
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h3
    have hsumA : ∑ i : Fin s, |(B.repr q.1 i : ℝ)| ≤ M * ((C : ℝ) * (e₀ q : ℝ)) := by
      have hterm : ∀ i : Fin s, |(B.repr q.1 i : ℝ)| ≤
          (∑ j : Fin b, |(Linv (Pi.single j 1) i : ℝ)|) * ((C : ℝ) * (e₀ q : ℝ)) := by
        intro i
        have hcast : (B.repr q.1 i : ℝ) =
            ∑ j : Fin b, (φ q.1 j : ℝ) * (Linv (Pi.single j 1) i : ℝ) := by
          have := congrArg (Rat.cast (K := ℝ)) (hrepr_eq i)
          simpa [Rat.cast_sum, Rat.cast_mul] using this
        rw [hcast]
        calc |∑ j : Fin b, (φ q.1 j : ℝ) * (Linv (Pi.single j 1) i : ℝ)|
            ≤ ∑ j : Fin b, |(φ q.1 j : ℝ) * (Linv (Pi.single j 1) i : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : Fin b, |(φ q.1 j : ℝ)| * |(Linv (Pi.single j 1) i : ℝ)| := by
              simp [abs_mul]
          _ ≤ ∑ j : Fin b, ((C : ℝ) * (e₀ q : ℝ)) * |(Linv (Pi.single j 1) i : ℝ)| := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hj : |(φ q.1 j : ℝ)| ≤ (C : ℝ) * (e₀ q : ℝ) := by
                have := hbound_A q hq j
                exact_mod_cast this
              exact mul_le_mul_of_nonneg_right hj (abs_nonneg _)
          _ = (∑ j : Fin b, |(Linv (Pi.single j 1) i : ℝ)|) * ((C : ℝ) * (e₀ q : ℝ)) := by
              rw [← Finset.mul_sum, mul_comm]
      calc ∑ i : Fin s, |(B.repr q.1 i : ℝ)|
          ≤ ∑ i : Fin s, (∑ j : Fin b, |(Linv (Pi.single j 1) i : ℝ)|) * ((C : ℝ) * (e₀ q : ℝ)) :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = (∑ i : Fin s, ∑ j : Fin b, |(Linv (Pi.single j 1) i : ℝ)|) * ((C : ℝ) * (e₀ q : ℝ)) := by
            rw [← Finset.sum_mul]
        _ ≤ M * ((C : ℝ) * (e₀ q : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Nat.cast_nonneg C) he0)
            dsimp [M]; linarith
    have hsum3 : ∑ j : Fin 3, |(q.2 j : ℝ)| ≤ 2 * ((C : ℝ) * (e₀ q : ℝ)) := by
      have h0 : |(q.2 0 : ℝ)| ≤ (C : ℝ) * (e₀ q : ℝ) := by exact_mod_cast hbound_0 q hq
      have h1 : |(q.2 1 : ℝ)| ≤ (C : ℝ) * (e₀ q : ℝ) := by exact_mod_cast hbound_1 q hq
      have h2 : q.2 2 = 0 := hQW2 q hq
      rw [Fin.sum_univ_three, h2]
      simp only [Int.cast_zero, abs_zero, add_zero]
      linarith
    nlinarith
  -- Step 5: Generic builder for an additive weight ℓ(d, v) = e₀(d, v) + μ * v 2
  let Kconst : ℝ := (M + 2) * (C : ℝ) + 1
  have hK_pos : 0 < Kconst := by
    dsimp [Kconst]
    have : 0 ≤ (M + 2) * (C : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg C)
    linarith
  let buildWeight : ℝ → (A × (Fin 3 → ℤ)) →+ ℝ := fun μ =>
    { toFun := fun x => (e₀ x : ℝ) + μ * (x.2 2 : ℝ)
      map_zero' := by simp
      map_add' := fun x y => by simp [map_add]; ring }
  have hopen_of_pos_gens : ∀ (μ : ℝ) (v₁ v₂ : Fin 3 → ℤ),
      (1 / 2 : ℝ) ≤ buildWeight μ (0, v₁) →
      (1 / 2 : ℝ) ≤ buildWeight μ (0, v₂) →
      (∑ j : Fin 3, |(v₁ j : ℝ)|) ≤ 2 →
      (∑ j : Fin 3, |(v₂ j : ℝ)|) ≤ 2 →
      let cone := QW ⊔ AddSubmonoid.closure {(0, v₁)} ⊔ AddSubmonoid.closure {(0, v₂)}
      (∀ x ∈ cone, x ≠ 0 → 0 < buildWeight μ x) ∧
      buildWeight μ ∈ @interior _
        (TopologicalSpace.induced (fun f : (A × (Fin 3 → ℤ)) →+ ℝ => (f : _ → ℝ)) inferInstance)
        {f | ∀ c : cone, 0 ≤ f c.val} := by
    intro μ v₁ v₂ hv₁ hv₂ hv₁_norm hv₂_norm cone
    have hQW_eq : ∀ q ∈ QW, buildWeight μ q = (e₀ q : ℝ) := by
      intro q hq
      simp [buildWeight, hQW2 q hq]
    constructor
    · intro x hx hne
      rcases AddSubmonoid.mem_sup.mp hx with ⟨y, hy, g₂, hg₂, rfl⟩
      rcases AddSubmonoid.mem_sup.mp hy with ⟨q, hq, g₁, hg₁, rfl⟩
      obtain ⟨n₁, rfl⟩ := AddSubmonoid.mem_closure_singleton.mp hg₁
      obtain ⟨n₂, rfl⟩ := AddSubmonoid.mem_closure_singleton.mp hg₂
      rw [map_add, map_add, map_nsmul, map_nsmul, hQW_eq q hq]
      have hq0 : (0 : ℝ) ≤ (e₀ q : ℝ) := by exact_mod_cast he₀_nonneg q hq
      have h1_nonneg : 0 ≤ (n₁ : ℝ) * buildWeight μ (0, v₁) :=
        mul_nonneg (Nat.cast_nonneg n₁) (by linarith)
      have h2_nonneg : 0 ≤ (n₂ : ℝ) * buildWeight μ (0, v₂) :=
        mul_nonneg (Nat.cast_nonneg n₂) (by linarith)
      simp only [nsmul_eq_mul]
      by_cases hq_ne : q ≠ 0
      · have : (0 : ℝ) < (e₀ q : ℝ) := by exact_mod_cast he₀_pos q hq hq_ne
        linarith
      · push Not at hq_ne
        by_cases hn1 : n₁ ≠ 0
        · have : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn1)
          nlinarith
        · push Not at hn1
          have hn2 : n₂ ≠ 0 := by
            intro hn2
            apply hne
            simp [hq_ne, hn1, hn2]
          have : (0 : ℝ) < (n₂ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn2)
          nlinarith
    · let : TopologicalSpace ((A × (Fin 3 → ℤ)) →+ ℝ) :=
        TopologicalSpace.induced (fun f : (A × (Fin 3 → ℤ)) →+ ℝ => (f : _ → ℝ)) inferInstance
      let ε : ℝ := min (1 / (2 * Kconst)) (1 / 8)
      have hε_pos : 0 < ε := lt_min (by positivity) (by norm_num)
      have hεK : ε * Kconst ≤ 1 / 2 := by
        have h1 : ε ≤ 1 / (2 * Kconst) := min_le_left _ _
        have h2 := mul_le_mul_of_nonneg_right h1 hK_pos.le
        have h3 : 1 / (2 * Kconst) * Kconst = 1 / 2 := by field_simp [hK_pos.ne']
        linarith
      have hε8 : ε ≤ 1 / 8 := min_le_right _ _
      let U : Set ((A × (Fin 3 → ℤ)) →+ ℝ) :=
        (⋂ i : Fin s, {f | |f (B i, 0) - buildWeight μ (B i, 0)| < ε}) ∩
        (⋂ j : Fin 3, {f | |f (0, Pi.single j 1) - buildWeight μ (0, Pi.single j 1)| < ε})
      have heval_cont : ∀ z : A × (Fin 3 → ℤ),
          Continuous (fun f : (A × (Fin 3 → ℤ)) →+ ℝ => f z) := fun z =>
        (continuous_apply z).comp continuous_induced_dom
      have hU_open : IsOpen U := by
        refine IsOpen.inter ?_ ?_
        · refine isOpen_iInter_of_finite fun i => ?_
          have h1 : IsOpen (Set.Ioo (buildWeight μ (B i, 0) - ε) (buildWeight μ (B i, 0) + ε)) :=
            isOpen_Ioo
          convert h1.preimage (heval_cont (B i, 0)) using 1
          ext f
          simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioo, abs_sub_lt_iff]
          constructor <;> intro ⟨ha, hb⟩ <;> exact ⟨by linarith, by linarith⟩
        · refine isOpen_iInter_of_finite fun j => ?_
          have h1 : IsOpen (Set.Ioo (buildWeight μ (0, Pi.single j 1) - ε)
              (buildWeight μ (0, Pi.single j 1) + ε)) := isOpen_Ioo
          convert h1.preimage (heval_cont (0, Pi.single j 1)) using 1
          ext f
          simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioo, abs_sub_lt_iff]
          constructor <;> intro ⟨ha, hb⟩ <;> exact ⟨by linarith, by linarith⟩
      have hmemU : buildWeight μ ∈ U := by
        simp [U, hε_pos]
      have hU_sub : U ⊆ {f | ∀ c : cone, 0 ≤ f c.val} := by
        intro f hf c
        have hfA : ∀ i : Fin s, |f (B i, 0) - buildWeight μ (B i, 0)| < ε := by
          intro i; exact Set.mem_iInter.mp hf.1 i
        have hf3 : ∀ j : Fin 3, |f (0, Pi.single j 1) - buildWeight μ (0, Pi.single j 1)| < ε := by
          intro j; exact Set.mem_iInter.mp hf.2 j
        have hdiff_bound : ∀ z : A × (Fin 3 → ℤ),
            |f z - buildWeight μ z| ≤
              ε * ((∑ i : Fin s, |(B.repr z.1 i : ℝ)|) + (∑ j : Fin 3, |(z.2 j : ℝ)|)) := by
          intro z
          let g : (A × (Fin 3 → ℤ)) →+ ℝ := f - buildWeight μ
          have hz_decomp : z =
              (∑ i : Fin s, (B.repr z.1 i) • (B i, (0 : Fin 3 → ℤ))) +
              (∑ j : Fin 3, (z.2 j) • ((0 : A), Pi.single j 1)) := by
            apply Prod.ext
            · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, Finset.sum_const_zero,
                add_zero]
              exact (B.sum_repr z.1).symm
            · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_zero, Finset.sum_const_zero,
                zero_add]
              funext k
              simp [Finset.sum_apply, Pi.single_apply]
          have hgz : f z - buildWeight μ z =
              (∑ i : Fin s, (B.repr z.1 i : ℝ) * (f (B i, 0) - buildWeight μ (B i, 0))) +
              (∑ j : Fin 3, (z.2 j : ℝ) * (f (0, Pi.single j 1) - buildWeight μ (0, Pi.single j 1))) := by
            change g z = _
            conv_lhs => rw [hz_decomp]
            rw [map_add, map_sum, map_sum]
            simp only [map_zsmul, zsmul_eq_mul, g, AddMonoidHom.sub_apply]
          rw [hgz]
          have h1 : |∑ i : Fin s, (B.repr z.1 i : ℝ) * (f (B i, 0) - buildWeight μ (B i, 0))| ≤
              ε * ∑ i : Fin s, |(B.repr z.1 i : ℝ)| := by
            calc |∑ i : Fin s, (B.repr z.1 i : ℝ) * (f (B i, 0) - buildWeight μ (B i, 0))|
                ≤ ∑ i : Fin s, |(B.repr z.1 i : ℝ) * (f (B i, 0) - buildWeight μ (B i, 0))| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ = ∑ i : Fin s, |(B.repr z.1 i : ℝ)| * |f (B i, 0) - buildWeight μ (B i, 0)| := by
                  simp [abs_mul]
              _ ≤ ∑ i : Fin s, |(B.repr z.1 i : ℝ)| * ε :=
                  Finset.sum_le_sum fun i _ =>
                    mul_le_mul_of_nonneg_left (hfA i).le (abs_nonneg _)
              _ = ε * ∑ i : Fin s, |(B.repr z.1 i : ℝ)| := by
                  rw [← Finset.sum_mul, mul_comm]
          have h2 : |∑ j : Fin 3, (z.2 j : ℝ) * (f (0, Pi.single j 1) - buildWeight μ (0, Pi.single j 1))| ≤
              ε * ∑ j : Fin 3, |(z.2 j : ℝ)| := by
            calc |∑ j : Fin 3, (z.2 j : ℝ) * (f (0, Pi.single j 1) - buildWeight μ (0, Pi.single j 1))|
                ≤ ∑ j : Fin 3, |(z.2 j : ℝ) * (f (0, Pi.single j 1) - buildWeight μ (0, Pi.single j 1))| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ = ∑ j : Fin 3, |(z.2 j : ℝ)| * |f (0, Pi.single j 1) - buildWeight μ (0, Pi.single j 1)| := by
                  simp [abs_mul]
              _ ≤ ∑ j : Fin 3, |(z.2 j : ℝ)| * ε :=
                  Finset.sum_le_sum fun j _ =>
                    mul_le_mul_of_nonneg_left (hf3 j).le (abs_nonneg _)
              _ = ε * ∑ j : Fin 3, |(z.2 j : ℝ)| := by
                  rw [← Finset.sum_mul, mul_comm]
          calc |((∑ i : Fin s, (B.repr z.1 i : ℝ) * (f (B i, 0) - buildWeight μ (B i, 0))) +
                (∑ j : Fin 3, (z.2 j : ℝ) * (f (0, Pi.single j 1) - buildWeight μ (0, Pi.single j 1))))|
              ≤ |∑ i : Fin s, (B.repr z.1 i : ℝ) * (f (B i, 0) - buildWeight μ (B i, 0))| +
                |∑ j : Fin 3, (z.2 j : ℝ) * (f (0, Pi.single j 1) - buildWeight μ (0, Pi.single j 1))| :=
                abs_add_le _ _
            _ ≤ ε * ∑ i : Fin s, |(B.repr z.1 i : ℝ)| + ε * ∑ j : Fin 3, |(z.2 j : ℝ)| :=
                add_le_add h1 h2
            _ = ε * ((∑ i : Fin s, |(B.repr z.1 i : ℝ)|) + (∑ j : Fin 3, |(z.2 j : ℝ)|)) := by ring
        have hfQW : ∀ q ∈ QW, 0 ≤ f q := by
          intro q hq
          have hd := hdiff_bound q
          have hc := hcoord_bound q hq
          have he0 : (0 : ℝ) ≤ (e₀ q : ℝ) := by exact_mod_cast he₀_nonneg q hq
          have h1 : |f q - (e₀ q : ℝ)| ≤ (1 / 2 : ℝ) * (e₀ q : ℝ) := by
            conv_lhs => rw [← hQW_eq q hq]
            calc |f q - buildWeight μ q|
                ≤ ε * (Kconst * (e₀ q : ℝ)) := hd.trans (mul_le_mul_of_nonneg_left hc hε_pos.le)
              _ = (ε * Kconst) * (e₀ q : ℝ) := by ring
              _ ≤ (1 / 2 : ℝ) * (e₀ q : ℝ) := mul_le_mul_of_nonneg_right hεK he0
          linarith [(abs_le.mp h1).1]
        have hfgen : ∀ v : Fin 3 → ℤ, (1 / 2 : ℝ) ≤ buildWeight μ (0, v) →
            (∑ j : Fin 3, |(v j : ℝ)|) ≤ 2 → 0 ≤ f (0, v) := by
          intro v hv hvn
          have hd := hdiff_bound (0, v)
          dsimp only at hd
          simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply, Int.cast_zero, abs_zero,
            Finset.sum_const_zero, zero_add] at hd
          have h1 : |f (0, v) - buildWeight μ (0, v)| ≤ 1 / 4 := by
            calc |f (0, v) - buildWeight μ (0, v)|
                ≤ ε * (∑ j : Fin 3, |(v j : ℝ)|) := hd
              _ ≤ (1 / 8) * 2 := mul_le_mul hε8 hvn (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
              _ = 1 / 4 := by norm_num
          linarith [(abs_le.mp h1).1]
        rcases AddSubmonoid.mem_sup.mp c.2 with ⟨y, hy, g₂, hg₂, heq⟩
        rcases AddSubmonoid.mem_sup.mp hy with ⟨q, hq, g₁, hg₁, rfl⟩
        obtain ⟨n₁, rfl⟩ := AddSubmonoid.mem_closure_singleton.mp hg₁
        obtain ⟨n₂, rfl⟩ := AddSubmonoid.mem_closure_singleton.mp hg₂
        rw [← heq, map_add, map_add, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul]
        have hq' := hfQW q hq
        have hv1' := hfgen v₁ hv₁ hv₁_norm
        have hv2' := hfgen v₂ hv₂ hv₂_norm
        have hn1 : (0 : ℝ) ≤ (n₁ : ℝ) := Nat.cast_nonneg n₁
        have hn2 : (0 : ℝ) ≤ (n₂ : ℝ) := Nat.cast_nonneg n₂
        nlinarith
      exact mem_interior.mpr ⟨U, hU_sub, hU_open, hmemU⟩
  -- Step 6: Instantiate for C_X with μ = (a + p) / 2 and C_X̃ with μ = p / 2
  have he_10m1 : e₀ ((0 : A), ![1, 0, -1]) = a := by
    have h : ((0 : A), (![1, 0, -1] : Fin 3 → ℤ)) + ((0 : A), ![0, 0, 1]) =
        ((0 : A), ![1, 0, 0]) := by
      apply Prod.ext; · simp
      · funext i; fin_cases i <;> simp
    have h' := congrArg e₀ h
    rw [map_add, he₀_m, add_zero] at h'
    exact h'
  have he_0m11 : e₀ ((0 : A), ![0, -1, 1]) = -p := by
    have h : ((0 : A), (![0, -1, 1] : Fin 3 → ℤ)) + ((0 : A), ![0, 1, 0]) =
        ((0 : A), ![0, 0, 1]) := by
      apply Prod.ext; · simp
      · funext i; fin_cases i <;> simp
    have h' := congrArg e₀ h
    rw [map_add, he₀_m] at h'
    change e₀ ((0 : A), ![0, -1, 1]) + p = 0 at h'
    omega
  have he_01m1 : e₀ ((0 : A), ![0, 1, -1]) = p := by
    have h : ((0 : A), (![0, 1, -1] : Fin 3 → ℤ)) + ((0 : A), ![0, 0, 1]) =
        ((0 : A), ![0, 1, 0]) := by
      apply Prod.ext; · simp
      · funext i; fin_cases i <;> simp
    have h' := congrArg e₀ h
    rw [map_add, he₀_m, add_zero] at h'
    exact h'
  have hCX := hopen_of_pos_gens (((a : ℝ) + (p : ℝ)) / 2) ![1, 0, -1] ![0, -1, 1]
    (by
      simp only [buildWeight, AddMonoidHom.coe_mk, ZeroHom.coe_mk, he_10m1, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, Int.cast_neg, Int.cast_one]
      have : (1 : ℝ) ≤ (a : ℝ) - (p : ℝ) := by exact_mod_cast hap_pos
      linarith)
    (by
      simp only [buildWeight, AddMonoidHom.coe_mk, ZeroHom.coe_mk, he_0m11, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, Int.cast_neg, Int.cast_one]
      have : (1 : ℝ) ≤ (a : ℝ) - (p : ℝ) := by exact_mod_cast hap_pos
      linarith)
    (by rw [Fin.sum_univ_three]; norm_num)
    (by rw [Fin.sum_univ_three]; norm_num)
  have hCXt := hopen_of_pos_gens ((p : ℝ) / 2) ![0, 1, -1] ![0, 0, 1]
    (by
      simp only [buildWeight, AddMonoidHom.coe_mk, ZeroHom.coe_mk, he_01m1, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, Int.cast_neg, Int.cast_one]
      have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pos
      linarith)
    (by
      simp only [buildWeight, AddMonoidHom.coe_mk, ZeroHom.coe_mk, he₀_m, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, Int.cast_zero, Int.cast_one]
      have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pos
      linarith)
    (by rw [Fin.sum_univ_three]; norm_num)
    (by rw [Fin.sum_univ_three]; norm_num)
  exact ⟨buildWeight (((a : ℝ) + (p : ℝ)) / 2), hCX.1, hCX.2,
    buildWeight ((p : ℝ) / 2), hCXt.1, hCXt.2⟩

end HodgeAtoms.BlowupCoefficientRings
