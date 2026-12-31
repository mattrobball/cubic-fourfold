module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.Data.Fintype.Powerset

public section

namespace HodgeAtoms

/-- An eigenline of all `T g`, preserved by the maps `S σ` that permute the `T g`, is orthogonal
to every simultaneous eigenvector whose character is not symmetric in the coordinates. -/
theorem line_orthogonal_of_symmetric {H : Type*} [AddCommGroup H] [Module ℂ H]
    (q : LinearMap.BilinForm ℂ H) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 3)
    (T : (Fin 6 → ZMod 3) → H →ₗ[ℂ] H) (hTq : ∀ g u v, q (T g u) (T g v) = q u v)
    (S : Equiv.Perm (Fin 6) → H ≃ₗ[ℂ] H)
    (hST : ∀ σ g, (S σ).toLinearMap ∘ₗ T g = T (g ∘ σ) ∘ₗ (S σ).toLinearMap)
    (K : Submodule ℂ H) (hK : Module.finrank ℂ K = 1)
    (hTK : ∀ g, K.map (T g) ≤ K) (hSK : ∀ σ, K.map (S σ).toLinearMap ≤ K)
    (r : H) (i j : Fin 6) (hi : T (Pi.single i 1) r = ζ ^ 2 • r)
    (hj : T (Pi.single j 1) r = ζ • r) (k : H) (hk : k ∈ K) : q k r = 0 := by
  obtain ⟨⟨k₀, hk₀⟩, hne, hspan⟩ := finrank_eq_one_iff'.mp hK
  have hne' : k₀ ≠ 0 := fun h => hne (Subtype.ext h)
  have hmul : ∀ x ∈ K, ∃ c : ℂ, x = c • k₀ := fun x hx => by
    obtain ⟨c, hc⟩ := hspan ⟨x, hx⟩
    exact ⟨c, (congrArg Subtype.val hc).symm⟩
  obtain ⟨a, ha⟩ := hmul _ (hTK (Pi.single i 1) (Submodule.mem_map_of_mem hk₀))
  obtain ⟨b, hb⟩ := hmul _ (hTK (Pi.single j 1) (Submodule.mem_map_of_mem hk₀))
  obtain ⟨c, hc⟩ := hmul _ (hSK (Equiv.swap i j) (Submodule.mem_map_of_mem hk₀))
  have hc' : S (Equiv.swap i j) k₀ = c • k₀ := hc
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc'
    exact hne' ((S (Equiv.swap i j)).map_eq_zero_iff.mp hc')
  have hswap : (Pi.single i 1 : Fin 6 → ZMod 3) ∘ (Equiv.swap i j) = Pi.single j 1 := by
    funext l
    simp only [Function.comp_apply, Pi.single_apply]
    congr 1
    exact propext (by rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left])
  have hab : a = b := by
    have h1 := LinearMap.congr_fun (hST (Equiv.swap i j) (Pi.single i 1)) k₀
    rw [hswap] at h1
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h1
    rw [ha, map_smul, hc', map_smul, hb, smul_smul, smul_smul, mul_comm c b] at h1
    exact mul_right_cancel₀ hc0 (smul_left_injective ℂ hne' h1)
  have h2 : a * ζ ^ 2 * q k₀ r = q k₀ r := by
    have := hTq (Pi.single i 1) k₀ r
    rw [ha, hi, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right] at this
    rw [mul_assoc]
    exact this
  have h3 : a * ζ * q k₀ r = q k₀ r := by
    have := hTq (Pi.single j 1) k₀ r
    rw [hb, hj, ← hab, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right] at this
    rw [mul_assoc]
    exact this
  have h0 : q k₀ r = 0 := by
    by_contra hq0
    have e2 : a * ζ ^ 2 = 1 := mul_right_cancel₀ hq0 (by rw [h2, one_mul])
    have e3 : a * ζ = 1 := mul_right_cancel₀ hq0 (by rw [h3, one_mul])
    have : ζ = 1 := by
      calc ζ = (a * ζ) * ζ := by rw [e3, one_mul]
        _ = a * ζ ^ 2 := by ring
        _ = 1 := e2
    exact hζ.ne_one (by norm_num) this
  obtain ⟨d, rfl⟩ := hmul k hk
  rw [map_smul, LinearMap.smul_apply, h0, smul_zero]

/-- **Orthogonality to the classes of the square-free cubic monomials.** Let `(ℤ/3)^6` act on a
complex vector space `H` of dimension 23 by isometries `T g` of a nondegenerate symmetric form
`q`, with maps `S σ` permuting the coordinates of `g`. Let `h ≠ 0` be invariant, and for each
three-element subset `s` of the six coordinates let `R s ≠ 0` be an eigenvector with character
`g ↦ ζ ^ (∑ i, g i + ∑ i ∈ s, g i)`, for a primitive cube root of unity `ζ`. If `K` and `K'` are
different lines stable under all `T g` and `S σ` and orthogonal to `h`, then every vector orthogonal
to `h` and to all `R s` lies in `K ⊔ K'`. -/
@[blueprint "nl_mem_sup_of_orthogonal_characters"]
theorem mem_sup_of_orthogonal_characters {H : Type*} [AddCommGroup H] [Module ℂ H]
    [FiniteDimensional ℂ H] (hdim : Module.finrank ℂ H = 23)
    (q : LinearMap.BilinForm ℂ H) (hq : q.Nondegenerate) (hs : q.IsSymm)
    (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 3)
    (T : (Fin 6 → ZMod 3) → H →ₗ[ℂ] H) (hTadd : ∀ g g', T (g + g') = T g ∘ₗ T g')
    (hTq : ∀ g u v, q (T g u) (T g v) = q u v)
    (S : Equiv.Perm (Fin 6) → H ≃ₗ[ℂ] H)
    (hST : ∀ σ g, (S σ).toLinearMap ∘ₗ T g = T (g ∘ σ) ∘ₗ (S σ).toLinearMap)
    (h : H) (hh : h ≠ 0) (hTh : ∀ g, T g h = h)
    (R : {s : Finset (Fin 6) // s.card = 3} → H) (hR0 : ∀ s, R s ≠ 0)
    (hR : ∀ s g, T g (R s) = ζ ^ (∑ i, g i + ∑ i ∈ s.1, g i).val • R s)
    (K K' : Submodule ℂ H) (hK : Module.finrank ℂ K = 1) (hK' : Module.finrank ℂ K' = 1)
    (hd : Disjoint K K')
    (hTK : ∀ g, K.map (T g) ≤ K) (hTK' : ∀ g, K'.map (T g) ≤ K')
    (hSK : ∀ σ, K.map (S σ).toLinearMap ≤ K) (hSK' : ∀ σ, K'.map (S σ).toLinearMap ≤ K')
    (hKh : ∀ k ∈ K ⊔ K', q k h = 0)
    (v : H) (hv : q v h = 0) (hvR : ∀ s, q v (R s) = 0) : v ∈ K ⊔ K' := by
  classical
  -- the character of `R s` on the `i`-th coordinate vector
  have hRe : ∀ (s : {s : Finset (Fin 6) // s.card = 3}) (i : Fin 6),
      T (Pi.single i 1) (R s) = (if i ∈ s.1 then ζ ^ 2 else ζ) • R s := by
    intro s i
    rw [hR, Finset.sum_pi_single', Finset.sum_pi_single', ite_eq_left (Finset.mem_univ i)]
    split_ifs
    · rw [show ((1 : ZMod 3) + 1).val = 2 from rfl]
    · rw [show ((1 : ZMod 3) + 0).val = 1 from rfl, pow_one]
  have hζ1 : ζ ≠ 1 := hζ.ne_one (by norm_num)
  have hζ2 : ζ ^ 2 ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have hζ12 : ζ ^ 2 ≠ ζ := fun e => hζ1 (mul_right_cancel₀ (hζ.ne_zero (by norm_num))
    (by rw [one_mul, ← sq, e]))
  -- both lines are orthogonal to all `R s`
  have horth : ∀ s, ∀ k ∈ K ⊔ K', q k (R s) = 0 := by
    intro s k hk
    obtain ⟨i, hi⟩ : s.1.Nonempty := Finset.card_pos.mp (by rw [s.2]; norm_num)
    obtain ⟨j, hj⟩ : ∃ j, j ∉ s.1 := by
      by_contra hall
      push Not at hall
      have : s.1 = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
      have hc := s.2
      rw [this] at hc
      simp at hc
    have ei : T (Pi.single i 1) (R s) = ζ ^ 2 • R s := by rw [hRe, ite_eq_left hi]
    have ej : T (Pi.single j 1) (R s) = ζ • R s := by rw [hRe, ite_eq_right hj]
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hk
    rw [map_add, LinearMap.add_apply,
      line_orthogonal_of_symmetric q ζ hζ T hTq S hST K hK hTK hSK (R s) i j ei ej x hx,
      line_orthogonal_of_symmetric q ζ hζ T hTq S hST K' hK' hTK' hSK' (R s) i j ei ej y hy,
      add_zero]
  -- `h` and the `R s` are linearly independent
  let f : Option {s : Finset (Fin 6) // s.card = 3} → H := fun o => o.elim h R
  let χ : Option {s : Finset (Fin 6) // s.card = 3} → Fin 6 → ℂ :=
    fun o i => o.elim 1 fun s => if i ∈ s.1 then ζ ^ 2 else ζ
  have hf0 : ∀ o, f o ≠ 0 := by
    rintro (_ | s)
    · exact hh
    · exact hR0 s
  have hfχ : ∀ o i, T (Pi.single i 1) (f o) = χ o i • f o := by
    rintro (_ | s) i
    · exact (hTh _).trans (one_smul ℂ h).symm
    · exact hRe s i
  have hχ : Function.Injective χ := by
    rintro (_ | s) (_ | t) hst
    · rfl
    · have h0 : (1 : ℂ) = if (0 : Fin 6) ∈ t.1 then ζ ^ 2 else ζ := congrFun hst 0
      split_ifs at h0
      · exact absurd h0.symm hζ2
      · exact absurd h0.symm hζ1
    · have h0 : (if (0 : Fin 6) ∈ s.1 then ζ ^ 2 else ζ) = 1 := congrFun hst 0
      split_ifs at h0
      · exact absurd h0 hζ2
      · exact absurd h0 hζ1
    · refine congrArg some (Subtype.ext (Finset.ext fun i => ?_))
      have h0 : (if i ∈ s.1 then ζ ^ 2 else ζ) = if i ∈ t.1 then ζ ^ 2 else ζ := congrFun hst i
      by_cases hi : i ∈ s.1 <;> by_cases hj : i ∈ t.1 <;> simp only [hi, hj, ite_true, ite_false]
        at h0 ⊢
      · exact absurd h0 hζ12
      · exact absurd h0.symm hζ12
  have hcomm : ∀ i j : Fin 6, Commute (T (Pi.single i 1) : Module.End ℂ H) (T (Pi.single j 1)) := by
    intro i j
    change T (Pi.single i 1) ∘ₗ T (Pi.single j 1) = T (Pi.single j 1) ∘ₗ T (Pi.single i 1)
    rw [← hTadd, ← hTadd, add_comm]
  have hind := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo
    (fun i : Fin 6 => (T (Pi.single i 1) : Module.End ℂ H))
    (fun i j φ => Module.End.mapsTo_maxGenEigenspace_of_comm (hcomm j i) φ)
  have hli : LinearIndependent ℂ f := by
    refine (hind.comp hχ).linearIndependent _ (fun o => ?_) hf0
    refine (Submodule.mem_iInf _).mpr fun i => ?_
    refine (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨1, ?_⟩
    rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, hfχ, sub_self]
  let W : Submodule ℂ H := Submodule.span ℂ (Set.range f)
  have hW : Module.finrank ℂ W = 21 := by
    rw [finrank_span_eq_card hli, Fintype.card_option, Fintype.card_finset_len, Fintype.card_fin]
    rfl
  have hmem : ∀ x : H, q x h = 0 → (∀ s, q x (R s) = 0) → x ∈ q.orthogonal W := by
    intro x hx hxR
    have hle : W ≤ LinearMap.ker (q x) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨(_ | s), rfl⟩
      · exact hx
      · exact hxR s
    refine LinearMap.BilinForm.mem_orthogonal_iff.mpr fun n hn => ?_
    exact (hs.eq n x).trans (hle hn)
  have hKW : K ⊔ K' ≤ q.orthogonal W := fun k hk => hmem k (hKh k hk) fun s => horth s k hk
  have hsup : Module.finrank ℂ ↥(K ⊔ K') = 2 := by
    have := Submodule.finrank_sup_add_finrank_inf_eq K K'
    rw [hd.eq_bot, finrank_bot, hK, hK'] at this
    exact this
  have horthdim : Module.finrank ℂ ↥(q.orthogonal W) = 2 := by
    rw [LinearMap.BilinForm.finrank_orthogonal hq, hdim, hW]
  have heq : K ⊔ K' = q.orthogonal W :=
    Submodule.eq_of_le_of_finrank_eq hKW (hsup.trans horthdim.symm)
  rw [heq]
  exact hmem v hv hvR

end HodgeAtoms
