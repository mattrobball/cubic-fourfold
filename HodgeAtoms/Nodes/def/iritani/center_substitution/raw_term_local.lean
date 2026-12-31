module

public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term.api
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Algebra.BigOperators.Ring.List

public section

namespace HodgeAtoms

/-- The sum of a list of pairs in a product of additive commutative monoids is the pair of
the two component sums. -/
theorem list_sum_prod {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] (l : List (M × N)) :
    l.sum = ((l.map Prod.fst).sum, (l.map Prod.snd).sum) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.sum_cons, ih, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    rfl

/-- If `x` occurs in a list `l` whose every element lies in an additive submonoid `K` and
`a ∈ K`, then there is a complement `y ∈ K` with `x + y = a + l.sum`. -/
theorem addSubmonoid_list_sum_complement {M : Type*} [AddCommMonoid M]
    (K : AddSubmonoid M) {l : List M} {x : M} (hx : x ∈ l) (hl : ∀ z ∈ l, z ∈ K)
    {a : M} (ha : a ∈ K) : ∃ y ∈ K, x + y = a + l.sum := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hx
  refine ⟨a + s.sum + t.sum, ?_, ?_⟩
  · exact K.add_mem (K.add_mem ha (AddSubmonoid.list_sum_mem K (fun z hz =>
      hl z (List.mem_append_left _ hz))))
      (AddSubmonoid.list_sum_mem K (fun z hz =>
        hl z (List.mem_append_right s (List.mem_cons_of_mem x hz))))
  · rw [List.sum_append, List.sum_cons]
    ac_rfl

/-- A summand of the ordinary Fourier solution value at a fixed index depends only on the
values of the two inputs at the indices which divide it. All inputs and all curve monomials
are supported in one submonoid `K`. -/
theorem ordinaryFourierSolutionRawTerm_congr_of_parts
    {A H D I L J : Type*} [CommRing A] [Algebra ℚ A] [Ring H] [Module A H]
    [Zero D] [LinearOrder I] [AddCommMonoid L] [LinearOrder J]
    (bulkDegree : J → ℤ) (exponent : D → L) (character : D → A)
    (b : Module.Basis I A H) (deg : I → ℕ) (B : H ≃ₗ[A] Module.Dual A H)
    (cor : D → ℕ → List H → Module.Dual A H)
    (K : AddSubmonoid (L × (J →₀ ℕ))) (hexp : ∀ d, (exponent d, 0) ∈ K)
    {τ τ' : L → (J →₀ ℕ) → H} {v v' : L → (J →₀ ℕ) → Polynomial H}
    (hτ : ∀ x, x ∉ K → τ x.1 x.2 = 0) (hτ' : ∀ x, x ∉ K → τ' x.1 x.2 = 0)
    (hv : ∀ x, x ∉ K → v x.1 x.2 = 0) (hv' : ∀ x, x ∉ K → v' x.1 x.2 = 0)
    (p : L × (J →₀ ℕ))
    (hp : ∀ x ∈ K, (∃ y ∈ K, x + y = p) → τ x.1 x.2 = τ' x.1 x.2 ∧ v x.1 x.2 = v' x.1 x.2)
    (z : ℤ) (t : D × ℕ × I × (L × (J →₀ ℕ)) × List (I × (L × (J →₀ ℕ)))) :
    ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ v p.1 p.2 z t =
      ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ' v'
        p.1 p.2 z t := by
  obtain ⟨d, k, a, vIndex, factors⟩ := t
  rw [ordinaryFourierSolutionRawTerm_def, ordinaryFourierSolutionRawTerm_def]
  simp only []
  split_ifs with hguard
  · rfl
  · push Not at hguard
    obtain ⟨h1, h2, h3, h4, h5⟩ := hguard
    -- The guard fails: the curve exponent and the sum of the blocks add up to `p`.
    have hpsum : (exponent d, (0 : J →₀ ℕ)) + (vIndex :: factors.map Prod.snd).sum = p := by
      rw [list_sum_prod]
      refine Prod.ext ?_ ?_
      · show exponent d + ((vIndex :: factors.map Prod.snd).map Prod.fst).sum = p.1
        exact h1
      · show (0 : J →₀ ℕ) + ((vIndex :: factors.map Prod.snd).map Prod.snd).sum = p.2
        rw [zero_add]; exact h2
    by_cases hA : ∃ x ∈ (vIndex :: factors.map Prod.snd), x ∉ K
    · obtain ⟨xbad, hxbad_mem, hxbad⟩ := hA
      rcases List.mem_cons.mp hxbad_mem with hhead | hxbad_pos
      · -- The head block is not in `K`: the two `v` factors vanish.
        rw [← hhead]
        have hv0 : v xbad.1 xbad.2 = 0 := hv _ hxbad
        have hv0' : v' xbad.1 xbad.2 = 0 := hv' _ hxbad
        simp only [hv0, hv0', Polynomial.coeff_zero, map_zero, Finsupp.zero_apply,
          zero_mul, mul_zero, zero_smul]
      · -- Some factor position is not in `K`: the two `τ` products vanish.
        rcases List.mem_map.mp hxbad_pos with ⟨f, hf_mem, hf2⟩
        have hτ0 : τ xbad.1 xbad.2 = 0 := hτ _ hxbad
        have hτ0' : τ' xbad.1 xbad.2 = 0 := hτ' _ hxbad
        have hzero : (0 : A) ∈ factors.map fun x => b.repr (τ x.2.1 x.2.2) x.1 :=
          List.mem_map.mpr ⟨f, hf_mem, by rw [hf2, hτ0, map_zero]; exact Finsupp.zero_apply⟩
        have hzero' : (0 : A) ∈ factors.map fun x => b.repr (τ' x.2.1 x.2.2) x.1 :=
          List.mem_map.mpr ⟨f, hf_mem, by rw [hf2, hτ0', map_zero]; exact Finsupp.zero_apply⟩
        have hp0 : (factors.map fun x => b.repr (τ x.2.1 x.2.2) x.1).prod = 0 :=
          List.prod_eq_zero hzero
        have hp0' : (factors.map fun x => b.repr (τ' x.2.1 x.2.2) x.1).prod = 0 :=
          List.prod_eq_zero hzero'
        simp [hp0, hp0']
    · push Not at hA
      -- Every block is in `K`: each has a complement in `K`, so `hp` applies block by block.
      have compl : ∀ y ∈ (vIndex :: factors.map Prod.snd), ∃ w ∈ K, y + w = p := by
        intro y hy
        obtain ⟨w, hwK, hw⟩ := addSubmonoid_list_sum_complement K hy hA (hexp d)
        exact ⟨w, hwK, hw.trans hpsum⟩
      have hv_eq : v vIndex.1 vIndex.2 = v' vIndex.1 vIndex.2 := by
        obtain ⟨w, hwK, hw⟩ := compl vIndex List.mem_cons_self
        exact (hp vIndex (hA vIndex List.mem_cons_self) ⟨w, hwK, hw⟩).2
      have hτ_eq : ∀ f ∈ factors,
          b.repr (τ f.2.1 f.2.2) f.1 = b.repr (τ' f.2.1 f.2.2) f.1 := by
        intro f hf
        have hy : (f.2 : L × (J →₀ ℕ)) ∈ (vIndex :: factors.map Prod.snd) :=
          List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f, hf, rfl⟩)
        obtain ⟨w, hwK, hw⟩ := compl f.2 hy
        have h := (hp f.2 (hA f.2 hy) ⟨w, hwK, hw⟩).1
        rw [h]
      have hmap : factors.map (fun x => b.repr (τ x.2.1 x.2.2) x.1) =
          factors.map (fun x => b.repr (τ' x.2.1 x.2.2) x.1) :=
        List.map_congr_left fun f hf => hτ_eq f hf
      have hcoeff :
          ((b.repr ((v vIndex.1 vIndex.2).coeff k)) a) *
            (factors.map fun x => b.repr (τ x.2.1 x.2.2) x.1).prod =
          ((b.repr ((v' vIndex.1 vIndex.2).coeff k)) a) *
            (factors.map fun x => b.repr (τ' x.2.1 x.2.2) x.1).prod := by
        rw [hv_eq, hmap]
      rw [hcoeff]

end HodgeAtoms

