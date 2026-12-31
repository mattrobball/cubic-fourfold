module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.inverse
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.origin
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution.api
public import HodgeAtoms.Nodes.«def».iritani.admissible_coordinate_inverse.api
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution_linear_part

public noncomputable section

namespace HodgeAtoms

open TauCeti

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "L" => LaurentSeries ℂ
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e
local notation "Q₀(" p "," d ")" => TauCeti.NovikovSeries.single d
  (1 : TauCeti.SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)))

/-- A ring endomorphism of the signed Novikov series ring is coefficientwise finitely
determined if each coefficient of its image depends on only finitely many coefficients of the
argument. -/
def InverseActionFD {K D : Type} [LinearOrder K] [Fintype K] [AddCommMonoid D]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (σ : 𝒮(p,e,LaurentSeries ℂ) →+* 𝒮(p,e,LaurentSeries ℂ)) : Prop :=
  ∀ d n, ∃ s : Finset (D × (K →₀ ℕ)), ∀ a b : 𝒮(p,e,LaurentSeries ℂ),
    (∀ t ∈ s, (a.coeff t.1).coeff t.2 = (b.coeff t.1).coeff t.2) →
      ((σ a).coeff d).coeff n = ((σ b).coeff d).coeff n

/-- The odd degree of a single odd monomial variable, cast to `ZMod 2`, is its parity. -/
theorem inverseAction_oddDegree_single {K : Type} (p : K → ZMod 2) (j : K) :
    ((TauCeti.oddDegree p (Finsupp.single j 1) : ℕ) : ZMod 2) = p j := by
  rw [TauCeti.oddDegree_single]
  have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h2 (p j) with h | h <;> simp [h]

/-- Series whose nonzero coefficients all have the parity of their coordinate admit a
substitution ring homomorphism fixing scalar series and curve monomials, and every coefficient
of its output depends on finitely many coefficients of its input. -/
theorem inverseAction_operator_of_parity
    {K D : Type} [LinearOrder K] [Fintype K] [AddCommMonoid D]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hp : ∀ d, d ≠ 0 → 0 < e d)
    (he : ∀ C : ℝ, {d | e d < C}.Finite)
    (V : K → 𝒮(p,e,LaurentSeries ℂ))
    (hVZ : ∀ i, ((V i).coeff 0).coeff 0 = 0)
    (hVH : ∀ i d m, ((V i).coeff d).coeff m ≠ 0 → (TauCeti.oddDegree p m : ZMod 2) = p i) :
    ∃ σ : 𝒮(p,e,LaurentSeries ℂ) →+* 𝒮(p,e,LaurentSeries ℂ),
      (∀ a, NovikovSuperSubstitution p e V a (σ a)) ∧
      (∀ (c : LaurentSeries ℂ) a, σ (c • a) = c • σ a) ∧
      (∀ d : D, σ (Q₀(p,d)) = Q₀(p,d)) ∧
      InverseActionFD p e σ := by
  classical
  haveI : Finite K := Finite.of_fintype K
  have h2 : ∀ a : L, a + a = 0 → a = 0 := by
    intro a ha
    apply HahnSeries.ext
    funext n
    have hn := congrArg (fun x : L => x.coeff n) ha
    rw [HahnSeries.coeff_add, HahnSeries.coeff_zero] at hn
    have h2a : a.coeff n * 2 = 0 := by rw [mul_two]; exact hn
    exact (mul_eq_zero.mp h2a).resolve_right (by norm_num)
  obtain ⟨hs, hq⟩ := novikovSuper_relations_of_parity hp he h2 hVH
  obtain ⟨σ, hop, hlin, hmon, hfd⟩ :=
    novikovSuperSubstitution_ringHom hp he V hVZ hs hq
  have hQ : ∀ d : D, σ (Q₀(p,d)) = Q₀(p,d) := by
    intro d
    have h := hmon (d, (0 : K →₀ ℕ))
    have hmon0 : (List.map (fun i => V i ^ (((0 : K →₀ ℕ) : K →₀ ℕ) i))
        ((0 : K →₀ ℕ).support.sort)).prod = 1 := by
      rw [Finsupp.support_zero, Finset.sort_empty, List.map_nil, List.prod_nil]
    rw [hmon0, mul_one] at h
    rw [← SuperMvPowerSeries.one_def] at h
    exact h
  exact ⟨σ, hop, hlin, hQ, hfd⟩

/-- The identity ring endomorphism is coefficientwise finitely determined. -/
theorem inverseAction_fd_id
    {K D : Type} [LinearOrder K] [Fintype K] [AddCommMonoid D]
    (p : K → ZMod 2) (e : D →+ ℝ) :
    InverseActionFD p e (RingHom.id 𝒮(p,e,LaurentSeries ℂ)) := by
  classical
  intro d n
  refine ⟨{(d, n)}, fun a b hab => ?_⟩
  change (a.coeff d).coeff n = (b.coeff d).coeff n
  exact hab (d, n) (Finset.mem_singleton_self _)

/-- A composition of coefficientwise finitely determined ring endomorphisms is coefficientwise
finitely determined. -/
theorem inverseAction_fd_comp
    {K D : Type} [LinearOrder K] [Fintype K] [AddCommMonoid D]
    (p : K → ZMod 2) (e : D →+ ℝ)
    {σ ρ : 𝒮(p,e,LaurentSeries ℂ) →+* 𝒮(p,e,LaurentSeries ℂ)}
    (hσ : InverseActionFD p e σ) (hρ : InverseActionFD p e ρ) :
    InverseActionFD p e (σ.comp ρ) := by
  classical
  intro d n
  obtain ⟨s, hs⟩ := hσ d n
  have hr : ∀ t : D × (K →₀ ℕ),
      ∃ r : Finset (D × (K →₀ ℕ)), ∀ a b : 𝒮(p,e,LaurentSeries ℂ),
        (∀ u ∈ r, (a.coeff u.1).coeff u.2 = (b.coeff u.1).coeff u.2) →
          ((ρ a).coeff t.1).coeff t.2 = ((ρ b).coeff t.1).coeff t.2 :=
    fun t => hρ t.1 t.2
  choose r hr using hr
  refine ⟨s.biUnion r, fun a b hab => ?_⟩
  refine hs (ρ a) (ρ b) fun t ht => ?_
  exact hr t a b fun u hu => hab u (Finset.mem_biUnion.mpr ⟨t, ht, hu⟩)

/-- Two coefficientwise finitely determined ring endomorphisms that are linear over the scalar
Laurent series, fix the curve monomials, and agree on the coordinate generators, agree on every
series. -/
theorem inverseAction_ext_of_X
    {K D : Type} [LinearOrder K] [Fintype K] [AddCommMonoid D]
    (p : K → ZMod 2) (e : D →+ ℝ)
    {σ ρ : 𝒮(p,e,LaurentSeries ℂ) →+* 𝒮(p,e,LaurentSeries ℂ)}
    (hσlin : ∀ (c : LaurentSeries ℂ) a, σ (c • a) = c • σ a)
    (hρlin : ∀ (c : LaurentSeries ℂ) a, ρ (c • a) = c • ρ a)
    (hσQ : ∀ d : D, σ (Q₀(p,d)) = Q₀(p,d))
    (hρQ : ∀ d : D, ρ (Q₀(p,d)) = Q₀(p,d))
    (hσfd : InverseActionFD p e σ) (hρfd : InverseActionFD p e ρ)
    (hX : ∀ i : K, σ (TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.X p (AlgHom.id L L) i)) =
      ρ (TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.X p (AlgHom.id L L) i))) :
    ∀ a : 𝒮(p,e,LaurentSeries ℂ), σ a = ρ a := by
  classical
  let Φ : 𝒮(p,e,LaurentSeries ℂ) →ₗ[L] 𝒮(p,e,LaurentSeries ℂ) :=
    { toFun := fun a => σ a
      map_add' := fun a b => map_add σ a b
      map_smul' := fun c a => hσlin c a }
  let Ψ : 𝒮(p,e,LaurentSeries ℂ) →ₗ[L] 𝒮(p,e,LaurentSeries ℂ) :=
    { toFun := fun a => ρ a
      map_add' := fun a b => map_add ρ a b
      map_smul' := fun c a => hρlin c a }
  have hΦΨ : Φ = Ψ := by
    refine @novikovSuper_linearMap_ext L D K _ _ _ p e Φ Ψ ?_ ?_ ?_
    · exact hσfd
    · exact hρfd
    · intro t
      change σ (TauCeti.NovikovSeries.single t.1
          (TauCeti.SuperMvPowerSeries.monomial p (AlgHom.id L L) t.2 1)) =
        ρ (TauCeti.NovikovSeries.single t.1
          (TauCeti.SuperMvPowerSeries.monomial p (AlgHom.id L L) t.2 1))
      rw [← @novikovSuper_monomial_X L D K _ _ _ p e t]
      rw [map_mul, map_mul]
      have hfirst : σ (TauCeti.NovikovSeries.single t.1 (1 : TauCeti.SuperMvPowerSeries p
            (AlgHom.id L L))) =
          ρ (TauCeti.NovikovSeries.single t.1 (1 : TauCeti.SuperMvPowerSeries p
            (AlgHom.id L L))) := by
        rw [hσQ t.1, hρQ t.1]
      rw [hfirst]
      congr 1
      rw [map_list_prod, map_list_prod]
      rw [List.map_map, List.map_map]
      apply congrArg List.prod
      apply List.map_congr_left
      intro i _
      show σ ((TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.X p (AlgHom.id L L) i)) ^ t.2 i) =
        ρ ((TauCeti.NovikovSeries.single 0
          (TauCeti.SuperMvPowerSeries.X p (AlgHom.id L L) i)) ^ t.2 i)
      rw [map_pow, map_pow, hX i]
  intro a
  exact LinearMap.congr_fun hΦΨ a

/-- A linear combination of coordinate generators whose coefficient matrix preserves parity has
zero constant term, parity-compatible coefficients, and recovers the coefficient matrix as its
linear part. -/
theorem inverseAction_linear_combination
    {K D : Type} [LinearOrder K] [Fintype K] [AddCommMonoid D]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (C : Matrix K K L) (hC : ∀ i j, C i j ≠ 0 → p i = p j)
    (W : K → 𝒮(p,e,LaurentSeries ℂ))
    (hW : ∀ i, W i = ∑ j, C i j • (TauCeti.NovikovSeries.single (0 : D)
      (TauCeti.SuperMvPowerSeries.X p (AlgHom.id L L) j) : 𝒮(p,e,LaurentSeries ℂ))) :
    (∀ i, ((W i).coeff 0).coeff 0 = 0) ∧
    (∀ i d m, ((W i).coeff d).coeff m ≠ 0 →
      (TauCeti.oddDegree p m : ZMod 2) = p i) ∧
    (Matrix.of (fun i j => ((W i).coeff 0).coeff (Finsupp.single j 1))) = C := by
  classical
  let X₀ : K → 𝒮(p,e,LaurentSeries ℂ) := fun j =>
    TauCeti.NovikovSeries.single (0 : D)
      (TauCeti.SuperMvPowerSeries.X p (AlgHom.id L L) j)
  have hterm : ∀ (c : L) (j : K) (d : D) (m : K →₀ ℕ),
      ((c • X₀ j).coeff d).coeff m =
        if d = 0 then (if m = Finsupp.single j 1 then c else 0) else 0 := by
    intro c j d m
    rw [TauCeti.NovikovSeries.coeff_smul, TauCeti.SuperMvPowerSeries.coeff_smul]
    simp only [smul_eq_mul]
    by_cases hd : d = 0
    · subst hd
      rw [TauCeti.NovikovSeries.coeff_single_same, if_pos rfl]
      by_cases hm : m = Finsupp.single j 1
      · subst hm
        rw [TauCeti.SuperMvPowerSeries.coeff_X_same, mul_one, if_pos rfl]
      · rw [TauCeti.SuperMvPowerSeries.coeff_X_ne hm, mul_zero, if_neg hm]
    · rw [TauCeti.NovikovSeries.coeff_single_of_ne hd, TauCeti.SuperMvPowerSeries.coeff_zero,
        mul_zero, if_neg hd]
  have hcoeff (i : K) (d : D) (m : K →₀ ℕ) :
      ((W i).coeff d).coeff m =
        ∑ j : K, ((C i j • X₀ j).coeff d).coeff m := by
    rw [hW i]
    rw [TauCeti.NovikovSeries.coeff_sum, superCoeff_sum]
  have hZ : ∀ i, ((W i).coeff 0).coeff 0 = 0 := by
    intro i
    rw [hcoeff i 0 0]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hterm]
    have h0 : (0 : K →₀ ℕ) ≠ Finsupp.single j 1 := by
      intro h
      have h1 := DFunLike.congr_fun h j
      rw [Finsupp.single_eq_same] at h1
      exact one_ne_zero h1.symm
    simp [h0]
  have hH : ∀ i d m, ((W i).coeff d).coeff m ≠ 0 →
      (TauCeti.oddDegree p m : ZMod 2) = p i := by
    intro i d m hne
    rw [hcoeff i d m] at hne
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [hterm] at hj
    by_cases hd : d = 0
    · subst hd
      rw [if_pos rfl] at hj
      by_cases hm : m = Finsupp.single j 1
      · subst hm
        rw [if_pos rfl] at hj
        have hpij : p i = p j := hC i j hj
        rw [inverseAction_oddDegree_single p j, hpij]
      · rw [if_neg hm] at hj
        exact (hj rfl).elim
    · rw [if_neg hd] at hj
      exact (hj rfl).elim
  have hJ : (Matrix.of (fun i j => ((W i).coeff 0).coeff (Finsupp.single j 1))) = C := by
    apply Matrix.ext
    intro i j
    show ((W i).coeff 0).coeff (Finsupp.single j 1) = C i j
    rw [hcoeff i 0 (Finsupp.single j 1)]
    have hterm' : ∀ k : K,
        ((C i k • X₀ k).coeff 0).coeff (Finsupp.single j 1) =
          if j = k then C i k else 0 := by
      intro k
      rw [hterm]
      rw [if_pos rfl]
      by_cases hjk : j = k
      · subst hjk
        rw [if_pos rfl, if_pos rfl]
      · have hne : Finsupp.single j 1 ≠ Finsupp.single k 1 := by
          intro h
          exact hjk (Finsupp.single_left_injective one_ne_zero h)
        rw [if_neg hne, if_neg hjk]
    simp_rw [hterm']
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      rw [if_neg (fun h : j = k => hkj h.symm)]
    · intro hj
      exact (hj (Finset.mem_univ _)).elim
  exact ⟨hZ, hH, hJ⟩

/-- For an admissible pair of coordinate inverse families, the linear coefficient matrices are
mutual inverses and the linear part of `F` preserves parity. -/
theorem inverseAction_linear_part_support
    {K D : Type} [LinearOrder K] [Fintype K] [AddCommMonoid D]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hp : ∀ d, d ≠ 0 → 0 < e d)
    (f F : K → 𝒮(p,e,LaurentSeries ℂ))
    (hInv : IsAdmissibleCoordinateInverse p e f F)
    (hfZ : ∀ i, ((f i).coeff 0).coeff 0 = 0)
    (hfH : ∀ i d m, ((f i).coeff d).coeff m ≠ 0 →
      (TauCeti.oddDegree p m : ZMod 2) = p i) :
    let A : Matrix K K L := Matrix.of fun i j => ((f i).coeff 0).coeff (Finsupp.single j 1)
    let B : Matrix K K L := Matrix.of fun i j => ((F i).coeff 0).coeff (Finsupp.single j 1)
    A * B = 1 ∧ B * A = 1 ∧ (∀ i j, B i j ≠ 0 → p i = p j) := by
  classical
  intro A B
  have hAdm := (isAdmissibleCoordinateInverse_iff p e f F).mp hInv
  have hFZ : ∀ i, ((F i).coeff 0).coeff 0 = 0 := fun i => (hAdm i).1
  have hFf : ∀ i, NovikovSuperSubstitution p e F (f i)
      (TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.X p (AlgHom.id L L) i)) := fun i => (hAdm i).2.1
  have hfF : ∀ i, NovikovSuperSubstitution p e f (F i)
      (TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.X p (AlgHom.id L L) i)) := fun i => (hAdm i).2.2
  have hAB : A * B = 1 := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact NovikovSuperSubstitution_linear_matrix_inverse p e hp f F hFZ hFf i j
  have hBA : B * A = 1 := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact NovikovSuperSubstitution_linear_matrix_inverse p e hp F f hfZ hfF i j
  let Dp : Matrix K K L := Matrix.diagonal
    (fun i : K => if p i = 1 then (1 : L) else 0)
  have hDA : Dp * A = A * Dp := by
    apply Matrix.ext
    intro i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hAij : A i j = 0
    · rw [hAij, mul_zero, zero_mul]
    · have hAne : ((f i).coeff 0).coeff (Finsupp.single j 1) ≠ 0 := hAij
      have hpij : p i = p j := by
        have hodd : ((TauCeti.oddDegree p (Finsupp.single j 1) : ℕ) : ZMod 2) = p i :=
          hfH i 0 (Finsupp.single j 1) hAne
        exact hodd.symm.trans (inverseAction_oddDegree_single p j)
      rw [hpij]
      by_cases hpi : p i = 1 <;> simp [hpi]
  have hDB : Dp * B = B * Dp := by
    have h := congrArg (fun X : Matrix K K L => B * X * B) hDA
    have h1 : B * (Dp * A) * B = B * Dp := by
      rw [mul_assoc B (Dp * A) B, mul_assoc Dp A B, hAB, mul_one]
    have h2 : B * (A * Dp) * B = Dp * B := by
      rw [mul_assoc B (A * Dp) B, mul_assoc A Dp B,
        ← mul_assoc B A (Dp * B), hBA, one_mul]
    rw [h1, h2] at h
    exact h.symm
  have hSupp : ∀ i j, B i j ≠ 0 → p i = p j := by
    intro i j hBij
    have h := congrArg (fun M : Matrix K K L => M i j) hDB
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at h
    have hcancel : (if p i = 1 then (1 : L) else 0) =
        (if p j = 1 then (1 : L) else 0) := by
      have h' : (if p i = 1 then (1 : L) else 0) * B i j =
          (if p j = 1 then (1 : L) else 0) * B i j := by
        rw [h, mul_comm (B i j) (if p j = 1 then (1 : L) else 0)]
      exact mul_right_cancel₀ hBij h'
    have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases h2 (p i) with hpi | hpi <;> rcases h2 (p j) with hpj | hpj
    · rw [hpi, hpj]
    · exfalso
      rw [hpi, hpj] at hcancel
      simp at hcancel
    · exfalso
      rw [hpi, hpj] at hcancel
      simp at hcancel
    · rw [hpi, hpj]
  exact ⟨hAB, hBA, hSupp⟩

/-- An admissible inverse of a parity-compatible coordinate family with zero constant term is
itself parity-compatible. -/
theorem inverseAction_H_of_admissible
    {K D : Type} [LinearOrder K] [Fintype K] [AddCommMonoid D]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hp : ∀ d, d ≠ 0 → 0 < e d)
    (he : ∀ C : ℝ, {d | e d < C}.Finite)
    (f F : K → 𝒮(p,e,LaurentSeries ℂ))
    (hInv : IsAdmissibleCoordinateInverse p e f F)
    (hfZ : ∀ i, ((f i).coeff 0).coeff 0 = 0)
    (hfH : ∀ i d m, ((f i).coeff d).coeff m ≠ 0 →
      (TauCeti.oddDegree p m : ZMod 2) = p i) :
    ∀ i d m, ((F i).coeff d).coeff m ≠ 0 →
      (TauCeti.oddDegree p m : ZMod 2) = p i := by
  classical
  haveI : Finite K := Finite.of_fintype K
  let B : Matrix K K L := Matrix.of fun i j => ((F i).coeff 0).coeff (Finsupp.single j 1)
  obtain ⟨hAB, hBA, hBsupp⟩ :=
    inverseAction_linear_part_support p e hp f F hInv hfZ hfH
  let W : K → 𝒮(p,e,LaurentSeries ℂ) := fun i => ∑ j, B i j •
    (TauCeti.NovikovSeries.single (0 : D)
      (TauCeti.SuperMvPowerSeries.X p (AlgHom.id L L) j) : 𝒮(p,e,LaurentSeries ℂ))
  obtain ⟨hWZ, hWH, hWJ⟩ :=
    inverseAction_linear_combination p e B hBsupp W (fun i => rfl)
  obtain ⟨β, hβOp, hβlin, hβQ, hβfd⟩ :=
    inverseAction_operator_of_parity p e hp he W hWZ hWH
  obtain ⟨τ, hτOp, hτlin, hτQ, hτfd⟩ :=
    inverseAction_operator_of_parity p e hp he f hfZ hfH
  let V : K → 𝒮(p,e,LaurentSeries ℂ) := fun i => β (f i)
  have hVZ : ∀ i, ((V i).coeff 0).coeff 0 = 0 := by
    intro i
    have h := novikovSuperSubstitution_origin hp (V := W) hWZ (hβOp (f i))
    exact h.trans (hfZ i)
  have hV1 : ∀ a b : K, ((V a).coeff 0).coeff (Finsupp.single b 1) =
      if a = b then 1 else 0 := by
    intro a b
    have hlin := NovikovSuperSubstitution_linear_coeff p e hp W hWZ (f a) (V a)
      (hβOp (f a)) b
    rw [hlin]
    have hWaj : ∀ c : K, ((W c).coeff 0).coeff (Finsupp.single b 1) = B c b := by
      intro c
      have h := congrArg (fun M : Matrix K K L => M c b) hWJ
      simpa using h
    simp_rw [hWaj]
    have h := congrArg (fun M : Matrix K K L => M a b) hAB
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    change (∑ c : K, ((f a).coeff 0).coeff (Finsupp.single c 1) *
      ((F c).coeff 0).coeff (Finsupp.single b 1)) = if a = b then 1 else 0
    exact h
  let G : ZMod 2 → AddSubgroup L := fun q => if q = 0 then (⊤ : AddSubgroup L) else ⊥
  let deg : D × (K →₀ ℕ) →+ ZMod 2 :=
    ((Nat.castAddMonoidHom (ZMod 2)).comp (TauCeti.oddDegree p)).comp
      (AddMonoidHom.snd D (K →₀ ℕ))
  have hG : ∀ i j a b, a ∈ G i → b ∈ G j → a * b ∈ G (i + j) := by
    intro i j a b ha hb
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · rw [hi, hj, add_zero]
        show _ ∈ G 0
        dsimp [G]
        exact AddSubgroup.mem_top _
      · have hb0 : b = 0 := by
          have hmem : b ∈ G j := hb
          dsimp [G] at hmem
          rw [if_neg hj] at hmem
          exact AddSubgroup.mem_bot.mp hmem
        rw [hb0, mul_zero]
        exact AddSubgroup.zero_mem _
    · have ha0 : a = 0 := by
        have hmem : a ∈ G i := ha
        dsimp [G] at hmem
        rw [if_neg hi] at hmem
        exact AddSubgroup.mem_bot.mp hmem
      rw [ha0, zero_mul]
      exact AddSubgroup.zero_mem _
  have h1 : (1 : L) ∈ G 0 := by
    show _ ∈ G 0
    dsimp [G]
    exact AddSubgroup.mem_top _
  have hdeg : ∀ a : K, deg (0, Finsupp.single a 1) = p a := by
    intro a
    show ((TauCeti.oddDegree p (Finsupp.single a 1) : ℕ) : ZMod 2) = p a
    exact inverseAction_oddDegree_single p a
  have hdeg' : ∀ (d : D) (n : K →₀ ℕ),
      deg (d, n) = (TauCeti.oddDegree p n : ZMod 2) := by
    intro d n
    rfl
  have hVH : ∀ i d m, ((V i).coeff d).coeff m ≠ 0 →
      (TauCeti.oddDegree p m : ZMod 2) = p i := by
    have hWpar : ∀ a d n, ((W a).coeff d).coeff n ∈
        G (deg (0, Finsupp.single a 1) - deg (d, n)) := by
      intro a d n
      have h := (novikovSuper_parity_iff (W a) (p a)).mp (hWH a) d n
      rw [hdeg a, hdeg' d n]
      exact h
    have hfpar : ∀ i d n, ((f i).coeff d).coeff n ∈ G (p i - deg (d, n)) := by
      intro i d n
      have h := (novikovSuper_parity_iff (f i) (p i)).mp (hfH i) d n
      rw [hdeg' d n]
      exact h
    intro i
    apply (novikovSuper_parity_iff (V i) (p i)).mpr
    intro d' n'
    have h := novikovSuperSubstitution_homogeneous
      (Γ := ZMod 2) (G := G) (par := p) (energy := e) (deg := deg)
      hp he hG h1 (V := W) hWZ hWpar (f := f i) (out := V i) (δ := p i)
      (hfpar i) (hβOp (f i)) d' n'
    rw [hdeg' d' n'] at h
    exact h
  obtain ⟨ν, hνOp, hνlin, hνQ, hνfd⟩ :=
    inverseAction_operator_of_parity p e hp he V hVZ hVH
  have hτX : ∀ i, τ (TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.X p (AlgHom.id L L) i)) = f i := by
    intro i
    exact (NovikovSuperSubstitution_single_X_iff p e f i _).mp (hτOp _)
  have hνX : ∀ i, ν (TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.X p (AlgHom.id L L) i)) = V i := by
    intro i
    exact (NovikovSuperSubstitution_single_X_iff p e V i _).mp (hνOp _)
  have hβτlin : ∀ (c : L) a, (β.comp τ) (c • a) = c • (β.comp τ) a := by
    intro c a
    show β (τ (c • a)) = c • β (τ a)
    rw [hτlin c a, hβlin c (τ a)]
  have hβτQ : ∀ d : D, (β.comp τ) (Q₀(p,d)) = Q₀(p,d) := by
    intro d
    show β (τ (Q₀(p,d))) = Q₀(p,d)
    rw [hτQ d, hβQ d]
  have hβτfd : InverseActionFD p e (β.comp τ) :=
    inverseAction_fd_comp p e hβfd hτfd
  have hντ : ∀ a, ν a = β (τ a) := by
    refine inverseAction_ext_of_X (σ := ν) (ρ := β.comp τ) p e
      hνlin hβτlin hνQ hβτQ hνfd hβτfd ?_
    intro i
    change ν (TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.X p (AlgHom.id L L) i)) =
      β (τ (TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.X p (AlgHom.id L L) i)))
    rw [hνX i, hτX i]
  have hAdm := (isAdmissibleCoordinateInverse_iff p e f F).mp hInv
  have hfF : ∀ i, NovikovSuperSubstitution p e f (F i)
      (TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.X p (AlgHom.id L L) i)) := fun i => (hAdm i).2.2
  have hF_SV : ∀ i, NovikovSuperSubstitution p e V (F i) (W i) := by
    intro i
    have hτF : τ (F i) = TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.X p (AlgHom.id L L) i) :=
      NovikovSuperSubstitution_unique_output p e f (F i) (τ (F i)) _ (hτOp (F i)) (hfF i)
    have hβX : β (TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.X p (AlgHom.id L L) i)) = W i :=
      (NovikovSuperSubstitution_single_X_iff p e W i _).mp (hβOp _)
    have hνF : ν (F i) = W i := by
      rw [hντ (F i), hτF, hβX]
    have h := hνOp (F i)
    rwa [hνF] at h
  have hVpar : ∀ a d n, ((V a).coeff d).coeff n ∈
      G (deg (0, Finsupp.single a 1) - deg (d, n)) := by
    intro a d n
    have h := (novikovSuper_parity_iff (V a) (p a)).mp (hVH a) d n
    rw [hdeg a, hdeg' d n]
    exact h
  intro i
  apply (novikovSuper_parity_iff (F i) (p i)).mpr
  intro d n
  have hWout : ∀ d' n', ((W i).coeff d').coeff n' ∈ G (p i - deg (d', n')) := by
    intro d' n'
    have h := (novikovSuper_parity_iff (W i) (p i)).mp (hWH i) d' n'
    rw [hdeg' d' n']
    exact h
  have h := novikovSuperSubstitution_homogeneous_of_out
    (Γ := ZMod 2) (G := G) (par := p) (energy := e) (deg := deg)
    hp he hG h1 (T := V) hVZ hV1 hVpar (f := F i) (out := W i) (δ := p i)
    hWout (hF_SV i) d n
  rw [hdeg' d n] at h
  exact h

/-- Substitution along a parity-compatible linear combination and along the zero-constant
coordinate family produce ring endomorphisms linear over scalar Laurent series, fixing curve
monomials and finitely determined; covariance of the admissible inverse determines covariance of
the coordinate family and commutation of the two substitutions. -/
theorem inverseAction
    {K D : Type} [LinearOrder K] [Fintype K] [AddCommMonoid D]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hp : ∀ d, d ≠ 0 → 0 < e d)
    (he : ∀ C : ℝ, {d | e d < C}.Finite)
    (f F : K → 𝒮(p,e,LaurentSeries ℂ)) (U : Matrix K K ℂ)
    (hfZ : ∀ i, ((f i).coeff 0).coeff 0 = 0)
    (hfH : ∀ i d m, ((f i).coeff d).coeff m ≠ 0 →
      (TauCeti.oddDegree p m : ZMod 2) = p i)
    (hInv : IsAdmissibleCoordinateInverse p e f F)
    (hU : ∀ i j, U i j ≠ 0 → p i = p j) :
    let S₀ := 𝒮(p,e,LaurentSeries ℂ)
    let scalar (a : LaurentSeries ℂ) : S₀ := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) a)
    let gen (i : K) : S₀ := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.X p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) i)
    let lin (U : Matrix K K ℂ) (v : K → S₀) (i : K) :=
      ∑ j, scalar (HahnSeries.C (U i j)) * v j
    ∃ σ τ : S₀ →+* S₀,
      (∀ a, NovikovSuperSubstitution p e (lin U gen) a (σ a)) ∧
      (∀ a, NovikovSuperSubstitution p e f a (τ a)) ∧
      (∀ c : LaurentSeries ℂ, σ (scalar c) = scalar c) ∧
      (∀ c : LaurentSeries ℂ, τ (scalar c) = scalar c) ∧
      ((∀ i, σ (F i) = lin U F i) →
        (∀ i, σ (f i) = lin U f i) ∧ ∀ a, σ (τ a) = τ (σ a)) := by
  intro S₀ scalar gen lin
  classical
  haveI : Finite K := Finite.of_fintype K
  have hFH := inverseAction_H_of_admissible p e hp he f F hInv hfZ hfH
  obtain ⟨τ, hτOp, hτlin, hτQ, hτfd⟩ :=
    inverseAction_operator_of_parity p e hp he f hfZ hfH
  have hAdm := (isAdmissibleCoordinateInverse_iff p e f F).mp hInv
  have hFZ : ∀ i, ((F i).coeff 0).coeff 0 = 0 := fun i => (hAdm i).1
  obtain ⟨ρ, hρOp, hρlin, hρQ, hρfd⟩ :=
    inverseAction_operator_of_parity p e hp he F hFZ hFH
  let C : Matrix K K L := U.map (fun a : ℂ => HahnSeries.C a)
  have hCsupp : ∀ i j, C i j ≠ 0 → p i = p j := by
    intro i j hCij
    apply hU i j
    intro hUij
    have hzero : C i j = 0 := by
      show HahnSeries.C (U i j) = 0
      rw [hUij, map_zero]
    exact hCij hzero
  let W : K → S₀ := fun i => ∑ j, C i j • gen j
  obtain ⟨hWZ, hWH, hWJ⟩ :=
    inverseAction_linear_combination p e C hCsupp W (fun i => rfl)
  let gv : K → S₀ := lin U gen
  have hgvW : gv = W := by
    funext i
    apply Finset.sum_congr rfl
    intro j _
    have hsm := (novikovSuper_smul_eq_mul (par := p) (energy := e) (C i j) (gen j)).1
    have hCij : C i j = HahnSeries.C (U i j) := rfl
    rw [hCij]
    have hsc : scalar (HahnSeries.C (U i j)) =
        TauCeti.NovikovSeries.single 0
          (TauCeti.SuperMvPowerSeries.C p (AlgHom.id L L)
            (HahnSeries.C (U i j))) := rfl
    rw [hsc]
    exact hsm.symm
  have hgvZ : ∀ i, ((gv i).coeff 0).coeff 0 = 0 := by
    intro i
    rw [show gv i = W i from congrFun hgvW i]
    exact hWZ i
  have hgvH : ∀ i d m, ((gv i).coeff d).coeff m ≠ 0 →
      (TauCeti.oddDegree p m : ZMod 2) = p i := by
    intro i d m
    rw [show gv i = W i from congrFun hgvW i]
    exact hWH i d m
  obtain ⟨σ, hσOp, hσlin, hσQ, hσfd⟩ :=
    inverseAction_operator_of_parity p e hp he gv hgvZ hgvH
  have hscalar_fixed : ∀ (η : S₀ →+* S₀), (∀ (c : L) a, η (c • a) = c • η a) →
      ∀ c : L, η (scalar c) = scalar c := by
    intro η hη c
    have hsm : c • (1 : S₀) = scalar c := by
      have h := (novikovSuper_smul_eq_mul (par := p) (energy := e) c (1 : S₀)).1
      rw [h, mul_one]
    calc η (scalar c) = η (c • (1 : S₀)) := by rw [hsm]
      _ = c • η (1 : S₀) := hη c 1
      _ = c • (1 : S₀) := by rw [map_one η]
      _ = scalar c := hsm
  have hσscalar := hscalar_fixed σ hσlin
  have hτscalar := hscalar_fixed τ hτlin
  have hρscalar := hscalar_fixed ρ hρlin
  have hτX : ∀ i, τ (gen i) = f i := by
    intro i
    exact (NovikovSuperSubstitution_single_X_iff p e f i _).mp (hτOp (gen i))
  have hρX : ∀ i, ρ (gen i) = F i := by
    intro i
    exact (NovikovSuperSubstitution_single_X_iff p e F i _).mp (hρOp (gen i))
  have hσX : ∀ i, σ (gen i) = gv i := by
    intro i
    exact (NovikovSuperSubstitution_single_X_iff p e gv i _).mp (hσOp (gen i))
  have hτF : ∀ i, τ (F i) = gen i := by
    intro i
    exact NovikovSuperSubstitution_unique_output p e f (F i) (τ (F i)) (gen i)
      (hτOp (F i)) ((hAdm i).2.2)
  have hρf : ∀ i, ρ (f i) = gen i := by
    intro i
    exact NovikovSuperSubstitution_unique_output p e F (f i) (ρ (f i)) (gen i)
      (hρOp (f i)) ((hAdm i).2.1)
  have hτρ : ∀ a : S₀, τ (ρ a) = a := by
    have hcomp : ∀ a : S₀, (τ.comp ρ) a = a := by
      refine inverseAction_ext_of_X (σ := τ.comp ρ) (ρ := RingHom.id S₀) p e ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro c a
        show τ (ρ (c • a)) = c • τ (ρ a)
        rw [hρlin c a, hτlin c (ρ a)]
      · intro c a
        rfl
      · intro d
        show τ (ρ (Q₀(p,d))) = Q₀(p,d)
        rw [hρQ d, hτQ d]
      · intro d
        rfl
      · exact inverseAction_fd_comp p e hτfd hρfd
      · exact inverseAction_fd_id p e
      · intro i
        show τ (ρ (gen i)) = (RingHom.id S₀) (gen i)
        rw [hρX i, hτF i]
        rfl
    intro a
    exact hcomp a
  have hρτ : ∀ a : S₀, ρ (τ a) = a := by
    have hcomp : ∀ a : S₀, (ρ.comp τ) a = a := by
      refine inverseAction_ext_of_X (σ := ρ.comp τ) (ρ := RingHom.id S₀) p e ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro c a
        show ρ (τ (c • a)) = c • ρ (τ a)
        rw [hτlin c a, hρlin c (τ a)]
      · intro c a
        rfl
      · intro d
        show ρ (τ (Q₀(p,d))) = Q₀(p,d)
        rw [hτQ d, hρQ d]
      · intro d
        rfl
      · exact inverseAction_fd_comp p e hρfd hτfd
      · exact inverseAction_fd_id p e
      · intro i
        show ρ (τ (gen i)) = (RingHom.id S₀) (gen i)
        rw [hτX i, hρf i]
        rfl
    intro a
    exact hcomp a
  have hτgv : ∀ i, τ (gv i) = lin U f i := by
    intro i
    show τ (∑ j, scalar (HahnSeries.C (U i j)) * gen j) =
      ∑ j, scalar (HahnSeries.C (U i j)) * f j
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul, hτscalar (HahnSeries.C (U i j)), hτX j]
  have hρgv : ∀ i, ρ (gv i) = lin U F i := by
    intro i
    show ρ (∑ j, scalar (HahnSeries.C (U i j)) * gen j) =
      ∑ j, scalar (HahnSeries.C (U i j)) * F j
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul, hρscalar (HahnSeries.C (U i j)), hρX j]
  refine ⟨σ, τ, ?_, hτOp, hσscalar, hτscalar, ?_⟩
  · intro a
    exact hσOp a
  · intro hFcov
    have hcomm : ∀ a : S₀, σ (ρ a) = ρ (σ a) := by
      have hcovX : ∀ i, σ (ρ (gen i)) = ρ (σ (gen i)) := by
        intro i
        rw [hρX i, hσX i, hFcov i]
        exact (hρgv i).symm
      refine inverseAction_ext_of_X (σ := σ.comp ρ) (ρ := ρ.comp σ) p e ?_ ?_ ?_ ?_ ?_ ?_ hcovX
      · intro c a
        show σ (ρ (c • a)) = c • σ (ρ a)
        rw [hρlin c a, hσlin c (ρ a)]
      · intro c a
        show ρ (σ (c • a)) = c • ρ (σ a)
        rw [hσlin c a, hρlin c (σ a)]
      · intro d
        show σ (ρ (Q₀(p,d))) = Q₀(p,d)
        rw [hρQ d, hσQ d]
      · intro d
        show ρ (σ (Q₀(p,d))) = Q₀(p,d)
        rw [hσQ d, hρQ d]
      · exact inverseAction_fd_comp p e hσfd hρfd
      · exact inverseAction_fd_comp p e hρfd hσfd
    have hconj : ∀ a : S₀, σ (τ a) = τ (σ a) := by
      intro a
      have h1 := hcomm (τ a)
      rw [hρτ a] at h1
      have h2 := congrArg τ h1
      rw [hτρ (σ (τ a))] at h2
      exact h2.symm
    have hσf : ∀ i, σ (f i) = lin U f i := by
      intro i
      have h := hconj (gen i)
      rw [hτX i, hσX i] at h
      rw [hτgv i] at h
      exact h
    exact ⟨hσf, hconj⟩

end HodgeAtoms
