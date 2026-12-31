module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Filtration
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

public section

namespace HodgeAtoms

universe u v

/-- Graded pieces of a Noetherian graded ring are Noetherian over the degree-zero subring, and
the homogeneous ideals are cofinal with powers of the degree-zero ideal: if `J` is homogeneous
and `n` is its degree-zero part, with `B₀ ⧸ n^k` Artinian for all `k`, then for every `k` and
every degree `d` some power `J^j` meets the degree `d` piece inside `n^k` times that piece. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.graded_cofinality"]
theorem gradedPieceNoetherian_and_cofinal
    {B0 : Type u} {B : Type v} [CommRing B0] [CommRing B] [Algebra B0 B]
    [IsNoetherianRing B]
    (𝒝 : ℤ → Submodule B0 B) [GradedRing 𝒝] [DirectSum.Decomposition 𝒝]
    (halg0 : ∀ r : B0, algebraMap B0 B r ∈ 𝒝 0)
    (h0 : ∀ x ∈ 𝒝 0, ∃ r : B0, algebraMap B0 B r = x)
    (n : Ideal B0) (J : Ideal B)
    (hJhom : ∀ x ∈ J, ∀ d : ℤ, (DirectSum.decompose 𝒝 x d : B) ∈ J)
    (hn : J.comap (algebraMap B0 B) = n)
    (hfin : ∀ k : ℕ, IsArtinianRing (B0 ⧸ n^k)) :
    (∀ d : ℤ, IsNoetherian B0 (𝒝 d)) ∧
    (∀ (k : ℕ) (d : ℤ), ∃ j : ℕ, ∀ x ∈ 𝒝 d, x ∈ J^j → x ∈ (n^k) • 𝒝 d) := by
  classical
  -- Component helpers.
  have hproj_mem : ∀ (x : B) (d : ℤ), (DirectSum.decompose 𝒝 x d : B) ∈ 𝒝 d :=
    fun x d => (DirectSum.decompose 𝒝 x d).2
  have hproj_add : ∀ (x y : B) (d : ℤ),
      (DirectSum.decompose 𝒝 (x + y) d : B) =
        (DirectSum.decompose 𝒝 x d : B) + (DirectSum.decompose 𝒝 y d : B) := by
    intro x y d
    simp [map_add, DirectSum.add_apply]
  have hproj_sub : ∀ (x y : B) (d : ℤ),
      (DirectSum.decompose 𝒝 (x - y) d : B) =
        (DirectSum.decompose 𝒝 x d : B) - (DirectSum.decompose 𝒝 y d : B) := by
    intro x y d
    simp [map_sub, DirectSum.sub_apply]
  have hproj_zero : ∀ d : ℤ, (DirectSum.decompose 𝒝 (0 : B) d : B) = 0 := by
    intro d
    simp
  have hproj_sum : ∀ {ι : Type v} (s : Finset ι) (f : ι → B) (d : ℤ),
      (DirectSum.decompose 𝒝 (∑ i ∈ s, f i) d : B) = ∑ i ∈ s, (DirectSum.decompose 𝒝 (f i) d : B) := by
    intro ι s f d
    induction s using Finset.induction with
    | empty => simp [hproj_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, hproj_add, ih, Finset.sum_insert ha]
  have hproj_sumZ : ∀ (s : Finset ℤ) (f : ℤ → B) (d : ℤ),
      (DirectSum.decompose 𝒝 (∑ i ∈ s, f i) d : B) = ∑ i ∈ s, (DirectSum.decompose 𝒝 (f i) d : B) := by
    intro s f d
    induction s using Finset.induction with
    | empty => simp [hproj_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, hproj_add, ih, Finset.sum_insert ha]
  have hproj_of_mem : ∀ {e : ℤ} {x : B}, x ∈ 𝒝 e → ∀ d : ℤ,
      (DirectSum.decompose 𝒝 x d : B) = if d = e then x else 0 := by
    intro e x hx d
    by_cases hd : d = e
    · subst hd
      rw [if_pos rfl, DirectSum.decompose_of_mem 𝒝 hx, DirectSum.of_eq_same]
    · have h0 : (DirectSum.of (fun i => ↥(𝒝 i)) e (⟨x, hx⟩ : 𝒝 e)) d = 0 :=
        DirectSum.of_eq_of_ne e d _ hd
      rw [if_neg hd, DirectSum.decompose_of_mem 𝒝 hx, h0]
      rfl
  have hdecomp : ∀ x : B, x = ∑ i ∈ (DirectSum.decompose 𝒝 x).support,
      (DirectSum.decompose 𝒝 x i : B) :=
    fun x => (DirectSum.sum_support_decompose 𝒝 x).symm
  have hproj_notMem : ∀ (x : B) {d : ℤ}, d ∉ (DirectSum.decompose 𝒝 x).support →
      (DirectSum.decompose 𝒝 x d : B) = 0 := by
    intro x d hd
    rw [DFinsupp.notMem_support_iff.mp hd]
    rfl
  have hmul_mem : ∀ {i j : ℤ} {x y : B}, x ∈ 𝒝 i → y ∈ 𝒝 j → x * y ∈ 𝒝 (i + j) :=
    fun hx hy => SetLike.GradedMul.mul_mem hx hy
  have hproj_mul_homog_left : ∀ (s : B), s ∈ 𝒝 0 → ∀ (x : B) (d : ℤ),
      (DirectSum.decompose 𝒝 (s * x) d : B) = s * (DirectSum.decompose 𝒝 x d : B) := by
    intro s hs x d
    have hx2 : s * x = ∑ i ∈ (DirectSum.decompose 𝒝 x).support,
        s * (DirectSum.decompose 𝒝 x i : B) := by
      conv_lhs => rw [hdecomp x]
      rw [Finset.mul_sum]
    rw [hx2, hproj_sumZ]
    have hterm : ∀ i : ℤ, (DirectSum.decompose 𝒝 (s * (DirectSum.decompose 𝒝 x i : B)) d : B) =
        if i = d then s * (DirectSum.decompose 𝒝 x i : B) else 0 := by
      intro i
      have hmem : s * (DirectSum.decompose 𝒝 x i : B) ∈ 𝒝 i := by
        have h := hmul_mem hs (hproj_mem x i)
        simpa using h
      rw [hproj_of_mem hmem d]
      by_cases h : i = d
      · subst h; rw [if_pos rfl]
      · have hd : d ≠ i := fun hd => h hd.symm
        rw [if_neg hd, if_neg h]
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_ite_eq']
    by_cases hd : d ∈ (DirectSum.decompose 𝒝 x).support
    · rw [if_pos hd]
    · rw [if_neg hd, hproj_notMem x hd, mul_zero]
  have hproj_mul_of_mem_right : ∀ (x : B) {nn : ℤ} {m : B}, m ∈ 𝒝 nn → ∀ d : ℤ,
      (DirectSum.decompose 𝒝 (x * m) d : B) = (DirectSum.decompose 𝒝 x (d - nn) : B) * m := by
    intro x nn m hm d
    have hx2 : x * m = ∑ i ∈ (DirectSum.decompose 𝒝 x).support,
        (DirectSum.decompose 𝒝 x i : B) * m := by
      conv_lhs => rw [hdecomp x]
      rw [Finset.sum_mul]
    rw [hx2, hproj_sumZ]
    have hterm : ∀ i : ℤ, (DirectSum.decompose 𝒝 ((DirectSum.decompose 𝒝 x i : B) * m) d : B) =
        if i = d - nn then (DirectSum.decompose 𝒝 x i : B) * m else 0 := by
      intro i
      have hmem : (DirectSum.decompose 𝒝 x i : B) * m ∈ 𝒝 (i + nn) :=
        hmul_mem (hproj_mem x i) hm
      rw [hproj_of_mem hmem d]
      by_cases h : i = d - nn
      · have hd : d = i + nn := by omega
        rw [if_pos hd, if_pos h]
      · have hd : d ≠ i + nn := by omega
        rw [if_neg hd, if_neg h]
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_ite_eq']
    by_cases hd : d - nn ∈ (DirectSum.decompose 𝒝 x).support
    · rw [if_pos hd]
    · rw [if_neg hd, hproj_notMem x hd, zero_mul]
  -- Components of the ideal generated by `n^k` land in `n^k • 𝒝 d`.
  have hKcomp : ∀ (k : ℕ) (x : B), x ∈ (n^k).map (algebraMap B0 B) → ∀ d : ℤ,
      (DirectSum.decompose 𝒝 x d : B) ∈ (n^k) • 𝒝 d := by
    intro k x hx d
    have hx' : x ∈ Submodule.span B ((algebraMap B0 B) '' ((n^k : Ideal B0) : Set B0)) := hx
    rw [Finsupp.mem_span_iff_linearCombination] at hx'
    obtain ⟨l, hl⟩ := hx'
    rw [← hl, Finsupp.linearCombination_apply]
    change (DirectSum.decompose 𝒝 (∑ i ∈ l.support, l i • (i : B)) d : B) ∈ (n^k) • 𝒝 d
    rw [hproj_sum]
    apply Submodule.sum_mem
    intro i _
    obtain ⟨t, ht, hit⟩ := i.2
    have hterm : (DirectSum.decompose 𝒝 (l i • (i : B)) d : B) =
        algebraMap B0 B t * (DirectSum.decompose 𝒝 (l i) d : B) := by
      rw [smul_eq_mul, ← hit, mul_comm, hproj_mul_homog_left _ (halg0 t)]
    rw [hterm, ← Algebra.smul_def]
    exact Submodule.smul_mem_smul ht (hproj_mem (l i) d)
  have hKsub : ∀ (k : ℕ) (d : ℤ), (n^k) • 𝒝 d ≤ ((n^k).map (algebraMap B0 B)).restrictScalars B0 := by
    intro k d
    rw [Submodule.smul_le]
    intro t ht z hz
    rw [Algebra.smul_def]
    show algebraMap B0 B t * z ∈ (n^k).map (algebraMap B0 B)
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem (algebraMap B0 B) ht)
  -- (1a) Each piece is Noetherian over `B0`.
  have hkey : ∀ (d : ℤ) (M : Submodule B0 B), M ≤ 𝒝 d →
      ∀ x ∈ Ideal.span (M : Set B), (DirectSum.decompose 𝒝 x d : B) ∈ M := by
    intro d M hMd x hx
    have hx' : x ∈ Submodule.span B (M : Set B) := hx
    rw [Finsupp.mem_span_iff_linearCombination] at hx'
    obtain ⟨l, hl⟩ := hx'
    rw [← hl, Finsupp.linearCombination_apply]
    change (DirectSum.decompose 𝒝 (∑ i ∈ l.support, l i • (i : B)) d : B) ∈ M
    rw [hproj_sum]
    apply Submodule.sum_mem
    intro i _
    have him : (i : B) ∈ M := i.2
    have hterm : (DirectSum.decompose 𝒝 (l i • (i : B)) d : B) =
        (DirectSum.decompose 𝒝 (l i) 0 : B) * (i : B) := by
      rw [smul_eq_mul, hproj_mul_of_mem_right _ (hMd him) d, sub_self]
    rw [hterm]
    obtain ⟨r, hr⟩ := h0 _ (hproj_mem (l i) 0)
    rw [← hr, ← Algebra.smul_def]
    exact Submodule.smul_mem M r him
  have h1a : ∀ d : ℤ, IsNoetherian B0 (𝒝 d) := by
    intro d
    rw [isNoetherian_iff]
    have hmono : StrictMono (fun N : Submodule B0 (𝒝 d) =>
        Ideal.span ((N.map (𝒝 d).subtype) : Set B)) := by
      intro N₁ N₂ hlt
      have hle : Ideal.span ((N₁.map (𝒝 d).subtype) : Set B) ≤
          Ideal.span ((N₂.map (𝒝 d).subtype) : Set B) := by
        apply Ideal.span_mono
        exact SetLike.coe_subset_coe.mpr (Submodule.map_mono hlt.le)
      have hdet : ∀ N : Submodule B0 (𝒝 d),
          ∀ x : B, x ∈ N.map (𝒝 d).subtype ↔
            x ∈ Ideal.span ((N.map (𝒝 d).subtype) : Set B) ∧ x ∈ 𝒝 d := by
        intro N x
        constructor
        · intro hx
          refine ⟨Ideal.subset_span (SetLike.mem_coe.mpr hx), ?_⟩
          obtain ⟨y, -, rfl⟩ := Submodule.mem_map.mp hx
          exact y.2
        · rintro ⟨hxspan, hx𝒝⟩
          have hle : N.map (𝒝 d).subtype ≤ 𝒝 d := by
            intro z hz
            obtain ⟨y, -, rfl⟩ := Submodule.mem_map.mp hz
            exact y.2
          have h := hkey d (N.map (𝒝 d).subtype) hle x hxspan
          rwa [hproj_of_mem hx𝒝 d, if_pos rfl] at h
      refine lt_of_le_of_ne hle (fun heq => ?_)
      apply hlt.ne'
      have heq' : Ideal.span ((N₁.map (𝒝 d).subtype) : Set B) =
          Ideal.span ((N₂.map (𝒝 d).subtype) : Set B) := heq
      have hMN : N₁.map (𝒝 d).subtype = N₂.map (𝒝 d).subtype := by
        ext x
        rw [hdet N₁ x, hdet N₂ x, heq']
      have hinj : Function.Injective (𝒝 d).subtype := Submodule.injective_subtype _
      have := congrArg (fun S : Submodule B0 B => S.comap (𝒝 d).subtype) hMN
      rw [Submodule.comap_map_eq_of_injective hinj N₁,
        Submodule.comap_map_eq_of_injective hinj N₂] at this
      exact this.symm
    exact StrictMono.wellFoundedGT hmono
  -- (1b) Cofinality.
  have h1b : ∀ (k : ℕ) (d : ℤ), ∃ j : ℕ, ∀ x ∈ 𝒝 d, x ∈ J^j → x ∈ (n^k) • 𝒝 d := by
    intro k d
    set K : Ideal B := (n^k).map (algebraMap B0 B) with hKdef
    set π : B →ₐ[B0] (B ⧸ K) := Ideal.Quotient.mkₐ B0 K with hπdef
    have hπapply : ∀ x : B, π x = Ideal.Quotient.mk K x := by
      intro x
      simp [hπdef, Ideal.Quotient.mkₐ_eq_mk]
    have hπsurj : Function.Surjective (π : B →+* (B ⧸ K)) := by
      intro z
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact ⟨x, hπapply x⟩
    set Cd : Submodule B0 (B ⧸ K) := (𝒝 d).map π.toLinearMap with hCddef
    have hCd_noeth : IsNoetherian B0 (Cd) := by
      have hsurj : Function.Surjective
          ((π.toLinearMap.comp (𝒝 d).subtype).codRestrict Cd (fun x => ⟨x.1, x.2, rfl⟩)) := by
        intro y
        obtain ⟨x, hx, hxy⟩ := Submodule.mem_map.mp y.2
        exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
      haveI := h1a d
      exact isNoetherian_of_surjective _ (LinearMap.range_eq_top.mpr hsurj)
    have hann : ∀ (t : B0), t ∈ n^k → ∀ y : B ⧸ K, y ∈ Cd → t • y = 0 := by
      intro t ht y hy
      obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
      show t • π x = 0
      rw [← map_smul, Algebra.smul_def]
      rw [hπapply]
      have hmem : algebraMap B0 B t * x ∈ K :=
        Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem (algebraMap B0 B) ht)
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    have hCd_art : IsArtinian B0 (Cd) := by
      haveI : IsArtinianRing (B0 ⧸ n^k) := hfin k
      have htors : Module.IsTorsionBySet B0 (Cd) ((n^k : Ideal B0) : Set B0) :=
        fun {y} {t} => Subtype.ext (hann (t : B0) t.2 y.1 y.2)
      letI : Module (B0 ⧸ n^k) (Cd) := Module.IsTorsionBySet.module htors
      -- transfer along the semilinear identity
      let l : (Cd) →ₛₗ[Ideal.Quotient.mk (n^k)] (Cd) :=
        { toFun := id
          map_add' := fun x y => rfl
          map_smul' := fun r x => (Module.IsTorsionBySet.mk_smul htors r x).symm }
      haveI := hCd_noeth
      haveI : Module.Finite B0 (Cd) := inferInstance
      haveI : Module.Finite (B0 ⧸ n^k) (Cd) := Module.Finite.of_surjective l Function.surjective_id
      have heart_quot : IsArtinian (B0 ⧸ n^k) (Cd) := by infer_instance
      exact (LinearMap.isArtinian_iff_of_bijective l
        (Function.bijective_iff_has_inverse.mpr ⟨id, fun x => rfl, fun x => rfl⟩)).mpr heart_quot
    set πr : B →+* (B ⧸ K) := (π : B →+* (B ⧸ K)) with hπrdef
    set D : ℕ → Submodule B0 (Cd) := fun j =>
      (((J^j).map πr).restrictScalars B0).comap Cd.subtype with hDdef
    have hDanti : Antitone D := by
      intro a b hab x hx
      exact Ideal.map_mono (Ideal.pow_le_pow_right hab) hx
    have hvanish : ∀ y : (B ⧸ K), y ∈ Cd → (∀ j, y ∈ (J^j).map πr) → y = 0 := by
      intro y hyCd hy
      haveI : IsNoetherianRing (B ⧸ K) := by
        let f : B →ₛₗ[Ideal.Quotient.mk K] (B ⧸ K) :=
          { toFun := fun x => Ideal.Quotient.mk K x
            map_add' := fun x y => map_add (Ideal.Quotient.mk K) x y
            map_smul' := fun r x => by
              rw [smul_eq_mul, smul_eq_mul, map_mul] }
        exact isNoetherian_of_surjective f
          (LinearMap.range_eq_top.mpr Ideal.Quotient.mk_surjective)
      have hmem : y ∈ ⨅ j, ((J.map πr)^j) • (⊤ : Submodule (B ⧸ K) (B ⧸ K)) := by
        rw [Submodule.mem_iInf]
        intro j
        have eTop : ((J.map πr)^j) • (⊤ : Submodule (B ⧸ K) (B ⧸ K)) =
            (((J^j).map πr).restrictScalars (B ⧸ K)) := by
          rw [Ideal.smul_top_eq_map, Algebra.algebraMap_self, Ideal.map_id, ← Ideal.map_pow]
        rw [eTop]
        exact hy j
      obtain ⟨r, hr⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff (J.map πr) y).mp hmem
      obtain ⟨x, hxCd, hx⟩ := Submodule.mem_map.mp hyCd
      obtain ⟨a, haJ, har⟩ := (Ideal.mem_map_iff_of_surjective πr hπsurj).mp r.2
      have heq : π (a * x) = π x := by
        have h1 : π a * π x = π x := by
          have h2 := hr
          rw [smul_eq_mul, ← hx, ← har] at h2
          exact h2
        rwa [← map_mul] at h1
      have hmemK : a * x - x ∈ K := by
        rw [hπapply, hπapply] at heq
        exact Ideal.Quotient.eq.mp heq
      obtain ⟨t, ht0⟩ := h0 _ (hproj_mem a 0)
      have htJ : t ∈ n := by
        rw [← hn, Ideal.mem_comap, ht0]
        exact hJhom a haJ 0
      have htk : t^k ∈ n^k := Ideal.pow_mem_pow htJ k
      have hpm : (DirectSum.decompose 𝒝 (a * x) d : B) =
          (DirectSum.decompose 𝒝 a 0 : B) * x := by
        have h := hproj_mul_of_mem_right a hxCd d
        rwa [sub_self] at h
      have hcomp : algebraMap B0 B t * x - x ∈ (n^k) • 𝒝 d := by
        have h1 : (DirectSum.decompose 𝒝 (a * x - x) d : B) ∈ (n^k) • 𝒝 d :=
          hKcomp k _ hmemK d
        rw [hproj_sub, hpm, hproj_of_mem hxCd d, if_pos rfl, ← ht0] at h1
        exact h1
      have hiter : ∀ j : ℕ, (algebraMap B0 B t)^j * x - x ∈ (n^k) • 𝒝 d := by
        intro j
        induction j with
        | zero =>
          simp only [pow_zero, one_mul, sub_self]
          exact Submodule.zero_mem _
        | succ j ih =>
          have e : (algebraMap B0 B t)^(j+1) * x - x =
              algebraMap B0 B t * ((algebraMap B0 B t)^j * x - x) +
                (algebraMap B0 B t * x - x) := by
            rw [pow_succ]; ring
          rw [e]
          apply Submodule.add_mem
          · rw [← Algebra.smul_def]
            exact Submodule.smul_mem _ t ih
          · exact hcomp
      have hxmem : x ∈ (n^k) • 𝒝 d := by
        have h3 : (algebraMap B0 B t)^k * x ∈ (n^k) • 𝒝 d := by
          have e : (algebraMap B0 B t)^k * x = (t^k) • x := by
            rw [← map_pow, Algebra.smul_def]
          rw [e]
          exact Submodule.smul_mem_smul htk hxCd
        have h4 := Submodule.sub_mem _ h3 (hiter k)
        rwa [show (algebraMap B0 B t)^k * x - ((algebraMap B0 B t)^k * x - x) = x by ring] at h4
      have hxK : x ∈ K := hKsub k d hxmem
      have hπx : π x = 0 := by
        rw [hπapply]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hxK
      rw [← hx]
      exact hπx
    haveI := hCd_art
    have hwf : WellFounded (fun x y : Submodule B0 (Cd) => x < y) := inferInstance
    obtain ⟨m, ⟨j0, rfl⟩, hm⟩ := WellFounded.has_min hwf (Set.range D) (Set.range_nonempty D)
    have hstab : ∀ j, j0 ≤ j → D j = D j0 := by
      intro j hj
      have hle : D j ≤ D j0 := hDanti hj
      by_contra hne
      exact hm (D j) ⟨j, rfl⟩ (lt_of_le_of_ne hle hne)
    have hDi : D j0 = ⨅ j, D j := by
      apply le_antisymm
      · apply le_iInf
        intro j
        by_cases hj : j0 ≤ j
        · rw [hstab j hj]
        · exact hDanti (le_of_not_ge hj)
      · exact iInf_le _ j0
    refine ⟨j0, ?_⟩
    intro x hxCd hxJ
    have hπxCd : π x ∈ Cd := Submodule.mem_map.mpr ⟨x, hxCd, rfl⟩
    have h1 : (⟨π x, hπxCd⟩ : Cd) ∈ D j0 := Ideal.mem_map_of_mem πr hxJ
    rw [hDi] at h1
    have hall : ∀ j, π x ∈ (J^j).map πr := by
      intro j
      have hj := h1
      rw [Submodule.mem_iInf] at hj
      exact hj j
    have h0x : π x = 0 := hvanish _ hπxCd hall
    have hxK : x ∈ K := by
      rw [hπapply] at h0x
      exact Ideal.Quotient.eq_zero_iff_mem.mp h0x
    have hcomp2 := hKcomp k x hxK d
    rwa [hproj_of_mem hxCd d, if_pos rfl] at hcomp2
  exact ⟨h1a, h1b⟩

end HodgeAtoms
