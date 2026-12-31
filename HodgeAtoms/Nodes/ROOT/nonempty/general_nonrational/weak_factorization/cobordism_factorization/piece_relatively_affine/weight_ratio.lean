module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.dt_open
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.weight_monomial_span
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_character_weights
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_chart_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_character_weights.api
import TauCeti.LinearAlgebra.SymmetricAlgebra.Homogeneous

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

local notation "S[" R "]" => Spec (CommRingCat.of R)
local notation "G[" R "]" => Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))

/-- The product of two weight monomials is a weight monomial of the summed degree and
weight. -/
theorem weightMonomialSpan_mul_mem {R : Type} [CommRing R] {X : Scheme}
    (p : X ⟶ S[R]) [ModObj (G[R]) (Over.mk p)] (E : X.Modules) [E.IsQuasicoherent]
    (L : CoherentLinearizationGeneral (G := G[R]) p E)
    (haq : (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) =
      (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
    (Wd : CharacterWeightDecomposition p E L haq) (W : X.AffineZariskiSite)
    {d e : ℕ} {k l : ℤ} {x y : SymmetricAlgebra Γ(X, W.toOpens) Γ(E, W.toOpens)}
    (hx : x ∈ weightMonomialSpan p E L haq Wd W d k)
    (hy : y ∈ weightMonomialSpan p E L haq Wd W e l) :
    x * y ∈ weightMonomialSpan p E L haq Wd W (d + e) (k + l) := by
  simp only [weightMonomialSpan_eq_span] at hx hy ⊢
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨l1, hl1, hsum1, hprod1⟩ := hz
    induction hy using Submodule.span_induction with
    | mem z2 hz2 =>
      obtain ⟨l2, hl2, hsum2, hprod2⟩ := hz2
      apply Submodule.subset_span
      refine ⟨l1 ++ l2, by simp [hl1, hl2], by simp [hsum1, hsum2, List.sum_append], ?_⟩
      simp [List.map_append, List.prod_append, hprod1, hprod2]
    | zero => simp
    | add y1 y2 _ _ ih1 ih2 =>
      rw [mul_add]
      exact Submodule.add_mem _ ih1 ih2
    | smul r y _ ih =>
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ r ih
  | zero => simp
  | add x1 x2 _ _ ih1 ih2 =>
    rw [add_mul]
    exact Submodule.add_mem _ ih1 ih2
  | smul r x _ ih =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ r ih

/-- A power of a degree-one weight monomial is a weight monomial of the multiplied degree
and weight. -/
theorem pow_mem_weightMonomialSpan {R : Type} [CommRing R] {X : Scheme}
    (p : X ⟶ S[R]) [ModObj (G[R]) (Over.mk p)] (E : X.Modules) [E.IsQuasicoherent]
    (L : CoherentLinearizationGeneral (G := G[R]) p E)
    (haq : (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) =
      (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
    (Wd : CharacterWeightDecomposition p E L haq) (W : X.AffineZariskiSite)
    {k : ℤ} {x : SymmetricAlgebra Γ(X, W.toOpens) Γ(E, W.toOpens)}
    (hx : x ∈ weightMonomialSpan p E L haq Wd W 1 k) (m : ℕ) :
    x ^ m ∈ weightMonomialSpan p E L haq Wd W m ((m : ℤ) * k) := by
  induction m with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    rw [weightMonomialSpan_eq_span]
    exact Submodule.subset_span ⟨[], rfl, rfl, rfl⟩
  | succ m ih =>
    rw [pow_succ]
    have hcast : (((m + 1 : ℕ)) : ℤ) * k = (m : ℤ) * k + k := by push_cast; ring
    rw [hcast]
    exact weightMonomialSpan_mul_mem p E L haq Wd W ih hx

/-- Given degree-one weight monomials `u`, `v` of weights `b`, `b'` outside the homogeneous
prime `q`, and `N * b ≤ n ≤ N * b'` with `N > 0`, some positive multiple `e` and a weight
monomial `t = u ^ (N * b' - n) * v ^ (n - N * b)` (or `u ^ N` when `b = b'`) of degree
`N * e` and weight `n * e` lies outside `q`. -/
theorem exists_pow_mul_pow_weightMonomialSpan {R : Type} [CommRing R] {X : Scheme}
    (p : X ⟶ S[R]) [ModObj (G[R]) (Over.mk p)] (E : X.Modules) [E.IsQuasicoherent]
    (L : CoherentLinearizationGeneral (G := G[R]) p E)
    (haq : (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) =
      (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
    (Wd : CharacterWeightDecomposition p E L haq) (W : X.AffineZariskiSite)
    (q : affineProjectiveBundle Γ(X, W.toOpens) Γ(E, W.toOpens))
    {N : ℕ} (hN : 0 < N) {n b b' : ℤ} (h1 : (N : ℤ) * b ≤ n) (h2 : n ≤ (N : ℤ) * b')
    {u v : SymmetricAlgebra Γ(X, W.toOpens) Γ(E, W.toOpens)}
    (hu𝒜 : u ∈ SymmetricAlgebra.grading Γ(X, W.toOpens) Γ(E, W.toOpens) 1)
    (hv𝒜 : v ∈ SymmetricAlgebra.grading Γ(X, W.toOpens) Γ(E, W.toOpens) 1)
    (huW : u ∈ weightMonomialSpan p E L haq Wd W 1 b)
    (hvW : v ∈ weightMonomialSpan p E L haq Wd W 1 b')
    (hu𝔭 : u ∉ q.asHomogeneousIdeal.toIdeal)
    (hv𝔭 : v ∉ q.asHomogeneousIdeal.toIdeal) :
    ∃ (e : ℕ) (t : SymmetricAlgebra Γ(X, W.toOpens) Γ(E, W.toOpens)), 0 < e ∧
      t ∈ weightMonomialSpan p E L haq Wd W (N * e) (n * (e : ℤ)) ∧
        t ∉ q.asHomogeneousIdeal.toIdeal := by
  haveI : q.asHomogeneousIdeal.toIdeal.IsPrime := q.isPrime
  have h𝒜pow : ∀ (m : ℕ) (x : SymmetricAlgebra Γ(X, W.toOpens) Γ(E, W.toOpens)),
      x ∈ SymmetricAlgebra.grading Γ(X, W.toOpens) Γ(E, W.toOpens) 1 →
        x ^ m ∈ SymmetricAlgebra.grading Γ(X, W.toOpens) Γ(E, W.toOpens) m :=
    fun m x hx => by simpa using SetLike.pow_mem_graded m hx
  have hpow𝔭 : ∀ (m : ℕ) (x : SymmetricAlgebra Γ(X, W.toOpens) Γ(E, W.toOpens)),
      x ∉ q.asHomogeneousIdeal.toIdeal → x ^ m ∉ q.asHomogeneousIdeal.toIdeal :=
    fun m x hx => Ideal.mem_primeCompl_iff.mp (pow_mem (Ideal.mem_primeCompl_iff.mpr hx) m)
  have hmul𝔭 : ∀ {x y : SymmetricAlgebra Γ(X, W.toOpens) Γ(E, W.toOpens)},
      x ∉ q.asHomogeneousIdeal.toIdeal → y ∉ q.asHomogeneousIdeal.toIdeal →
        x * y ∉ q.asHomogeneousIdeal.toIdeal :=
    fun hx hy => Ideal.mem_primeCompl_iff.mp
      (mul_mem (Ideal.mem_primeCompl_iff.mpr hx) (Ideal.mem_primeCompl_iff.mpr hy))
  by_cases hbb : b = b'
  · subst hbb
    have hn_eq : n = (N : ℤ) * b := le_antisymm h2 h1
    refine ⟨1, u ^ N, one_pos, ?_, hpow𝔭 N u hu𝔭⟩
    rw [mul_one]
    simp only [Nat.cast_one, mul_one, hn_eq]
    exact pow_mem_weightMonomialSpan p E L haq Wd W huW N
  · have hle2 : (N : ℤ) * b ≤ (N : ℤ) * b' := le_trans h1 h2
    have hbb' : b < b' := by
      by_contra hcon
      push_neg at hcon
      have hge : (N : ℤ) * b' ≤ (N : ℤ) * b :=
        mul_le_mul_of_nonneg_left hcon (by positivity)
      have heq : (N : ℤ) * b = (N : ℤ) * b' := le_antisymm hle2 hge
      exact hbb (mul_left_cancel₀ (by exact_mod_cast hN.ne') heq)
    set m := ((N : ℤ) * b' - n).toNat with hmdef
    set nn := (n - (N : ℤ) * b).toNat with hndef
    set e := (b' - b).toNat with hedef
    have hm : ((m : ℕ) : ℤ) = (N : ℤ) * b' - n := Int.toNat_of_nonneg (by linarith)
    have hn2 : ((nn : ℕ) : ℤ) = n - (N : ℤ) * b := Int.toNat_of_nonneg (by linarith)
    have he2 : ((e : ℕ) : ℤ) = b' - b := Int.toNat_of_nonneg (by linarith)
    have hdeg : m + nn = N * e := by
      have hcast : (((m + nn : ℕ)) : ℤ) = (((N * e : ℕ)) : ℤ) := by
        push_cast
        rw [hm, hn2, he2]
        push_cast
        ring
      exact_mod_cast hcast
    have hw : n * ((e : ℕ) : ℤ) = (m : ℤ) * b + (nn : ℤ) * b' := by
      rw [hm, hn2, he2]
      ring
    have hepos : 0 < e := by
      have hpos : (0 : ℤ) < ((e : ℕ) : ℤ) := by rw [he2]; linarith
      exact_mod_cast hpos
    refine ⟨e, u ^ m * v ^ nn, hepos, ?_,
      hmul𝔭 (hpow𝔭 m u hu𝔭) (hpow𝔭 nn v hv𝔭)⟩
    rw [← hdeg, hw]
    exact weightMonomialSpan_mul_mem p E L haq Wd W
      (pow_mem_weightMonomialSpan p E L haq Wd W huW m)
      (pow_mem_weightMonomialSpan p E L haq Wd W hvW nn)

/-- A point of `P(E)` lies in some chart basic open `D_T(t)` with `t` a weight monomial of
degree `N * e` and weight `n * e` for some `e > 0`, exactly when some occurring character
weight at the point is at most `n / N` and some occurring character weight is at least
`n / N`. -/
theorem exists_mem_chartBasicOpen_weightMonomial_iff {R : Type} [CommRing R] {X : Scheme}
    (p : X ⟶ S[R]) [ModObj (G[R]) (Over.mk p)] (E : X.Modules) [E.IsQuasicoherent]
    (L : CoherentLinearizationGeneral (G := G[R]) p E)
    (haq : (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) =
      (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
    (Wd : CharacterWeightDecomposition p E L haq) (pt : E.projectiveBundle)
    {N : ℕ} (hN : 0 < N) {n : ℤ} :
    (∃ (T : X.affineOpens) (e : ℕ) (t : SymmetricAlgebra Γ(X, T) Γ(E, T)), 0 < e ∧
      t ∈ weightMonomialSpan p E L haq Wd ⟨T.1, T.2⟩ (N * e) (n * (e : ℤ)) ∧
        pt ∈ chartBasicOpen E T t) ↔
      ∃ b ∈ occurringCharacterWeights p E L haq Wd pt,
        ∃ b' ∈ occurringCharacterWeights p E L haq Wd pt,
          (N : ℤ) * b ≤ n ∧ n ≤ (N : ℤ) * b' := by
  constructor
  · rintro ⟨T, e, t, he, htW, htmem⟩
    obtain ⟨q, hq, htq⟩ := (mem_chartBasicOpen_iff E T t pt).mp htmem
    haveI : q.asHomogeneousIdeal.toIdeal.IsPrime := q.isPrime
    rw [weightMonomialSpan_eq_span p E L haq Wd ⟨T.1, T.2⟩ (N * e) (n * (e : ℤ))] at htW
    obtain ⟨mono, hemono, henotmem⟩ : ∃ x ∈ {x | ∃ l : List (Σ b : ℤ,
          Γ((Wd.summand b).toSheafOfModules, (T : X.Opens))),
        l.length = N * e ∧ (l.map Sigma.fst).sum = n * (e : ℤ) ∧
        (l.map fun a ↦ SymmetricAlgebra.ι Γ(X, (T : X.Opens)) Γ(E, (T : X.Opens))
          (Scheme.Modules.Hom.app (Wd.summand a.1).ι (T : X.Opens) a.2)).prod = x},
        x ∉ q.asHomogeneousIdeal.toIdeal := by
      by_contra hcon
      push_neg at hcon
      apply htq
      have hle : Submodule.span Γ(X, (T : X.Opens)) {x | ∃ l : List (Σ b : ℤ,
            Γ((Wd.summand b).toSheafOfModules, (T : X.Opens))),
          l.length = N * e ∧ (l.map Sigma.fst).sum = n * (e : ℤ) ∧
          (l.map fun a ↦ SymmetricAlgebra.ι Γ(X, (T : X.Opens)) Γ(E, (T : X.Opens))
            (Scheme.Modules.Hom.app (Wd.summand a.1).ι (T : X.Opens) a.2)).prod = x} ≤
          q.asHomogeneousIdeal.toIdeal.restrictScalars Γ(X, (T : X.Opens)) :=
        Submodule.span_le.mpr (fun x hx ↦ hcon x hx)
      exact hle htW
    obtain ⟨l, hllen, hlsum, hlprod⟩ := hemono
    have hfactor : ∀ a ∈ l, SymmetricAlgebra.ι Γ(X, (T : X.Opens)) Γ(E, (T : X.Opens))
        (Scheme.Modules.Hom.app (Wd.summand a.1).ι (T : X.Opens) a.2) ∉
        q.asHomogeneousIdeal.toIdeal := by
      intro a ha
      by_contra hmem
      apply henotmem
      rw [← hlprod]
      obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha
      simp only [List.map_append, List.prod_append]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hmem)
    have hocc : ∀ a ∈ l, a.1 ∈ occurringCharacterWeights p E L haq Wd pt := by
      intro a ha
      obtain ⟨b, s⟩ := a
      exact (mem_occurringCharacterWeights_iff p E L haq Wd pt b).mpr
        ⟨T, q, hq, s, hfactor ⟨b, s⟩ ha⟩
    have hne : l.map Sigma.fst ≠ [] := by
      intro hnil
      have h0 : (l.map Sigma.fst).length = 0 := by simp [hnil]
      have h1 : (l.map Sigma.fst).length = N * e := by rw [List.length_map, hllen]
      have hpos : 0 < N * e := Nat.mul_pos hN he
      omega
    obtain ⟨bmin, hbmin_mem, hbmin_le⟩ :=
      Finset.exists_min_image (l.map Sigma.fst).toFinset id
        ((List.toFinset_nonempty_iff _).mpr hne)
    obtain ⟨bmax, hbmax_mem, hbmax_le⟩ :=
      Finset.exists_max_image (l.map Sigma.fst).toFinset id
        ((List.toFinset_nonempty_iff _).mpr hne)
    rw [List.mem_toFinset] at hbmin_mem hbmax_mem
    obtain ⟨amin, hamin_l, hamin⟩ := List.mem_map.mp hbmin_mem
    obtain ⟨amax, hamax_l, hamax⟩ := List.mem_map.mp hbmax_mem
    refine ⟨bmin, hamin ▸ hocc amin hamin_l, bmax, hamax ▸ hocc amax hamax_l, ?_, ?_⟩
    · have hbound := List.card_nsmul_le_sum (l.map Sigma.fst) bmin
        (fun x hx ↦ hbmin_le x ((List.mem_toFinset).mpr hx))
      rw [hlsum, List.length_map, hllen, nsmul_eq_mul] at hbound
      have hepos : (0 : ℤ) < (e : ℤ) := by exact_mod_cast he
      have h2 : ((N : ℤ) * bmin) * (e : ℤ) ≤ n * (e : ℤ) := by
        push_cast at hbound ⊢
        linarith [hbound]
      exact le_of_mul_le_mul_right h2 hepos
    · have hbound := List.sum_le_card_nsmul (l.map Sigma.fst) bmax
        (fun x hx ↦ hbmax_le x ((List.mem_toFinset).mpr hx))
      rw [hlsum, List.length_map, hllen, nsmul_eq_mul] at hbound
      have hepos : (0 : ℤ) < (e : ℤ) := by exact_mod_cast he
      have h2 : n * (e : ℤ) ≤ ((N : ℤ) * bmax) * (e : ℤ) := by
        push_cast at hbound ⊢
        linarith [hbound]
      exact le_of_mul_le_mul_right h2 hepos
  · rintro ⟨b, hb, b', hb', h1, h2⟩
    obtain ⟨T, q, hq, s0, hs0⟩ :=
      (mem_occurringCharacterWeights_iff p E L haq Wd pt b).mp hb
    rw [← hq] at hb'
    obtain ⟨s1, hs1⟩ := (occurringCharacterWeights_chart_iff p E L haq Wd T q b').mp hb'
    set u : SymmetricAlgebra Γ(X, (T : X.Opens)) Γ(E, (T : X.Opens)) :=
      SymmetricAlgebra.ι Γ(X, (T : X.Opens)) Γ(E, (T : X.Opens))
        (Scheme.Modules.Hom.app (Wd.summand b).ι (T : X.Opens) s0) with hu
    set v : SymmetricAlgebra Γ(X, (T : X.Opens)) Γ(E, (T : X.Opens)) :=
      SymmetricAlgebra.ι Γ(X, (T : X.Opens)) Γ(E, (T : X.Opens))
        (Scheme.Modules.Hom.app (Wd.summand b').ι (T : X.Opens) s1) with hv
    have hu𝒜 : u ∈ SymmetricAlgebra.grading Γ(X, (T : X.Opens)) Γ(E, (T : X.Opens)) 1 :=
      TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule _ _
        (Scheme.Modules.Hom.app (Wd.summand b).ι (T : X.Opens) s0)
    have hv𝒜 : v ∈ SymmetricAlgebra.grading Γ(X, (T : X.Opens)) Γ(E, (T : X.Opens)) 1 :=
      TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule _ _
        (Scheme.Modules.Hom.app (Wd.summand b').ι (T : X.Opens) s1)
    have huW : u ∈ weightMonomialSpan p E L haq Wd ⟨T.1, T.2⟩ 1 b := by
      rw [weightMonomialSpan_eq_span p E L haq Wd ⟨T.1, T.2⟩ 1 b]
      exact Submodule.subset_span ⟨[⟨b, s0⟩], rfl, by simp, by simp [hu]⟩
    have hvW : v ∈ weightMonomialSpan p E L haq Wd ⟨T.1, T.2⟩ 1 b' := by
      rw [weightMonomialSpan_eq_span p E L haq Wd ⟨T.1, T.2⟩ 1 b']
      exact Submodule.subset_span ⟨[⟨b', s1⟩], rfl, by simp, by simp [hv]⟩
    obtain ⟨e, t, he, htW, htt⟩ := exists_pow_mul_pow_weightMonomialSpan p E L haq Wd
      ⟨T.1, T.2⟩ q hN h1 h2 hu𝒜 hv𝒜 huW hvW hs0 hs1
    exact ⟨T, e, t, he, htW, (mem_chartBasicOpen_iff E T t pt).mpr ⟨q, hq, htt⟩⟩

end HodgeAtoms
