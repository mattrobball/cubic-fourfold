module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.admissible_coordinate_inverse.api
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.inverse
import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution.api
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Finsupp.Weight

public noncomputable section

open TauCeti

namespace HodgeAtoms

set_option quotPrecheck false

/-- The ordered inverse property of a coordinate inverse: substitution by `F` has a
two-sided inverse given by substitution by `f`, provided the parity of `F` matches the
parity of the coordinates. The statement is uniform in the additive class monoid `D`
and the finite ordered coordinate index `K`. -/
theorem orderedInverse
    {D K : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hp : ∀ d, d ≠ 0 → 0 < e d)
    (hfin : ∀ c : ℝ, {d | e d < c}.Finite)
    (f F : K → TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)))
      D e)
    (hf0 : ∀ i, ((f i).coeff 0).coeff 0 = 0)
    (hF : IsAdmissibleCoordinateInverse p e f F)
    (hpar : ∀ i d m, ((F i).coeff d).coeff m ≠ 0 →
      (oddDegree p m : ZMod 2) = p i) :
    (∀ a b : TauCeti.NovikovSeries
        (TauCeti.SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)))
        D e,
      NovikovSuperSubstitution p e F a b →
      NovikovSuperSubstitution p e f b a) ∧
    (∀ a a' b : TauCeti.NovikovSeries
        (TauCeti.SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)))
        D e,
      NovikovSuperSubstitution p e F a b →
      NovikovSuperSubstitution p e F a' b → a = a') := by
  classical
  let Lc := LaurentSeries ℂ
  let S₀ := TauCeti.NovikovSeries
    (TauCeti.SuperMvPowerSeries p (AlgHom.id Lc Lc)) D e
  let J := D × (K →₀ ℕ)
  let mon (u : K → S₀) (n : K →₀ ℕ) : S₀ :=
    (List.map (fun i => u i ^ n i) (n.support.sort)).prod
  let c (a : S₀) (t : J) : Lc := (a.coeff t.1).coeff t.2
  let O (u : K → S₀) : Prop := ∀ i, c (u i) (0, 0) = 0
  let gen (i : K) : S₀ := TauCeti.NovikovSeries.single 0
    (TauCeti.SuperMvPowerSeries.X p (AlgHom.id Lc Lc) i)
  have h0 (β : D) : 0 ≤ e β := by
    rcases eq_or_ne β 0 with rfl | h
    · rw [map_zero]
    · exact (hp β h).le
  have hc_add : ∀ (a b : S₀) (t : J), c (a + b) t = c a t + c b t := by
    intro a b t
    change ((a + b).coeff t.1).coeff t.2 =
      ((a.coeff t.1).coeff t.2) + ((b.coeff t.1).coeff t.2)
    rw [NovikovSeries.coeff_add, SuperMvPowerSeries.coeff_add]
  have hc_smul : ∀ (r : Lc) (a : S₀) (t : J), c (r • a) t = r * c a t := by
    intro r a t
    change ((r • a).coeff t.1).coeff t.2 =
      r * ((a.coeff t.1).coeff t.2)
    rw [NovikovSeries.coeff_smul, SuperMvPowerSeries.coeff_smul, smul_eq_mul]
  -- The finite monomials which contribute to a substituted coefficient.
  have buildLinear : ∀ (u : K → S₀) (hu : O u),
      ∃ T : S₀ →ₗ[Lc] S₀,
        (∀ a, NovikovSuperSubstitution p e u a (T a)) ∧
        (∀ x : J, ∃ s : Finset J, ∀ a b : S₀,
          (∀ t ∈ s, c a t = c b t) → c (T a) x = c (T b) x) := by
    intro u hu
    choose φ hφ using fun a =>
      novikovSuperSubstitution_exists (par := p) (energy := e) hp hfin u hu a
    let N (x : J) : Finset J :=
      (novikovSuper_monomials_finite (par := p) (energy := e) hp hfin u hu x.1 x.2).toFinset
    have hN (x : J) (t : J)
        (ht : ((NovikovSeries.single t.1 1 * mon u t.2).coeff x.1).coeff x.2 ≠ 0) :
        t ∈ N x := (Set.Finite.mem_toFinset _).mpr ht
    have hcoeff (a : S₀) (x : J) :
        c (φ a) x = ∑ t ∈ N x,
          c a t * ((NovikovSeries.single t.1 1 * mon u t.2).coeff x.1).coeff x.2 :=
      novikovSuperSubstitution_coeff_eq_sum (hφ a) x.1 x.2 (N x) (fun t ht => hN x t ht)
    refine ⟨{ toFun := φ
              map_add' := fun a b => by
                refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun n => ?_)
                change c (φ (a + b)) (d, n) = c (φ a + φ b) (d, n)
                rw [hc_add (φ a) (φ b) (d, n), hcoeff (a + b), hcoeff a, hcoeff b,
                  ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun t _ => by
                  rw [hc_add a b t, add_mul]
              map_smul' := fun r a => by
                refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun n => ?_)
                change c (φ (r • a)) (d, n) = c (r • φ a) (d, n)
                rw [hc_smul r (φ a) (d, n), hcoeff (r • a), hcoeff a, Finset.mul_sum]
                exact Finset.sum_congr rfl fun t _ => by
                  rw [hc_smul r a t, mul_assoc] },
      hφ, fun x => ⟨N x, fun a b hab => by
        change c (φ a) x = c (φ b) x
        rw [hcoeff a x, hcoeff b x]
        exact Finset.sum_congr rfl fun t ht => by rw [hab t ht]⟩⟩
  -- Extract the defining exactness of the admissible inverse.
  have hFspec := (isAdmissibleCoordinateInverse_iff p e f F).mp hF
  have hF0 : O F := fun i => (hFspec i).1
  have hFforward : ∀ i, NovikovSuperSubstitution p e F (f i) (gen i) :=
    fun i => (hFspec i).2.1
  have hFback : ∀ i, NovikovSuperSubstitution p e f (F i) (gen i) :=
    fun i => (hFspec i).2.2
  have hFpar : ∀ a d n, c (F a) (d, n) ≠ 0 → (oddDegree p n : ZMod 2) = p a := by
    intro a d n h
    exact hpar a d n h
  -- Two-torsion-freeness of Laurent series over C.
  have h2 : ∀ a : Lc, a + a = 0 → a = 0 := by
    intro a ha
    apply HahnSeries.ext
    funext n
    have hc := congrArg (fun x : Lc => x.coeff n) ha
    rw [HahnSeries.coeff_add, HahnSeries.coeff_zero] at hc
    have hc2 : (2 : ℂ) * a.coeff n = 0 := by rw [two_mul]; exact hc
    exact (mul_eq_zero.mp hc2).resolve_left (by norm_num)
  -- Parity makes substitution by F a ring homomorphism.
  obtain ⟨hFs, hFq⟩ := novikovSuper_relations_of_parity hp hfin h2 hFpar
  obtain ⟨σ, hσsub, hσlin, hσmono, hσdep⟩ :=
    novikovSuperSubstitution_ringHom (par := p) (energy := e) hp hfin F hF0 hFs hFq
  obtain ⟨τ, hτsub, hτdep⟩ := buildLinear f hf0
  let σL : S₀ →ₗ[Lc] S₀ :=
    { toFun := σ
      map_add' := σ.map_add
      map_smul' := fun r a => by
        rw [RingHom.id_apply, hσlin] }
  -- The left inverse of substitution by F is substitution by f.
  have hστ : ∀ a : S₀, σ (τ a) = a := by
    have hΦid : σL.comp τ = LinearMap.id := by
      refine novikovSuper_linearMap_ext (par := p) (energy := e) (L := Lc) ?_ ?_ ?_
      · intro d n
        obtain ⟨s, hs⟩ := hσdep d n
        choose r hr using fun t : J => hτdep t
        exact ⟨s.biUnion fun t => r t, fun a b hab => hs _ _ fun t ht =>
          hr t a b fun u hu => hab u (Finset.mem_biUnion.mpr ⟨t, ht, hu⟩)⟩
      · intro d n
        exact ⟨{((d, n) : J)}, fun a b hab =>
          hab (d, n) (Finset.mem_singleton_self _)⟩
      · intro t
        let inp : S₀ := NovikovSeries.single t.1
          (SuperMvPowerSeries.monomial p (AlgHom.id Lc Lc) t.2 1)
        by_cases ho : OddSquarefree p t.2
        · have hτeq : τ inp = NovikovSeries.single t.1 1 * mon f t.2 := by
            refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun n => ?_)
            have hsum := novikovSuperSubstitution_coeff_eq_sum (hτsub inp) d n
              (insert t (novikovSuper_monomials_finite (par := p) (energy := e)
                hp hfin f hf0 d n).toFinset)
              (fun r hr => Finset.mem_insert_of_mem ((Set.Finite.mem_toFinset _).mpr hr))
            rw [hsum]
            rw [Finset.sum_eq_single_of_mem t (Finset.mem_insert_self _ _) (fun r _ hrt => by
              have hcr : ((inp.coeff r.1).coeff r.2) = 0 := by
                by_cases hd : r.1 = t.1
                · have hn : r.2 ≠ t.2 := fun hn => hrt (Prod.ext hd hn)
                  rw [show ((inp.coeff r.1).coeff r.2) =
                    ((NovikovSeries.single t.1
                      (SuperMvPowerSeries.monomial p (AlgHom.id Lc Lc) t.2 1)).coeff r.1).coeff r.2
                    from rfl]
                  rw [hd, NovikovSeries.coeff_single_same]
                  exact SuperMvPowerSeries.coeff_monomial_ne hn 1
                · rw [show ((inp.coeff r.1).coeff r.2) =
                    ((NovikovSeries.single t.1
                      (SuperMvPowerSeries.monomial p (AlgHom.id Lc Lc) t.2 1)).coeff r.1).coeff r.2
                    from rfl]
                  rw [NovikovSeries.coeff_single_of_ne hd, SuperMvPowerSeries.coeff_zero]
              rw [hcr, zero_mul])]
            have hct : ((inp.coeff t.1).coeff t.2) = 1 := by
              rw [show ((inp.coeff t.1).coeff t.2) =
                ((NovikovSeries.single t.1
                  (SuperMvPowerSeries.monomial p (AlgHom.id Lc Lc) t.2 1)).coeff t.1).coeff t.2
                from rfl]
              rw [NovikovSeries.coeff_single_same, SuperMvPowerSeries.coeff_monomial_same ho]
            rw [hct, one_mul]
          have hm0 : SuperMvPowerSeries.monomial p (AlgHom.id Lc Lc)
              (0 : K →₀ ℕ) 1 = 1 := by
            apply SuperMvPowerSeries.ext
            funext n
            by_cases hn : OddSquarefree p n
            · rw [SuperMvPowerSeries.coeff_monomial hn, SuperMvPowerSeries.coeff_one]
            · rw [SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hn,
                SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hn]
          have hσsingle (d : D) : σ (NovikovSeries.single d 1) = NovikovSeries.single d 1 := by
            have h := hσmono (d, (0 : K →₀ ℕ))
            rw [Finsupp.support_zero, Finset.sort_empty, List.map_nil, List.prod_nil,
              mul_one] at h
            rw [hm0] at h
            exact h
          have hσF (i : K) : σ (f i) = gen i :=
            NovikovSuperSubstitution_unique_output p e F (f i) (σ (f i)) (gen i)
              (hσsub (f i)) (hFforward i)
          have hmonσ : σ (mon f t.2) = mon gen t.2 := by
            change σ ((List.map (fun i => f i ^ t.2 i) (t.2.support.sort)).prod) =
              (List.map (fun i => gen i ^ t.2 i) (t.2.support.sort)).prod
            rw [map_list_prod, List.map_map]
            congr 1
            refine List.map_congr_left fun i _ => ?_
            rw [Function.comp_apply, map_pow, hσF i]
          show σ (τ inp) = inp
          rw [hτeq, map_mul, hσsingle t.1, hmonσ]
          exact novikovSuper_monomial_X t
        · have hzero : inp = 0 := by
            show NovikovSeries.single t.1
              (SuperMvPowerSeries.monomial p (AlgHom.id Lc Lc) t.2 1) = 0
            rw [SuperMvPowerSeries.monomial_eq_zero_of_not_oddSquarefree ho,
              NovikovSeries.single_zero]
          show σ (τ inp) = inp
          rw [hzero, map_zero, map_zero]
    intro a
    simpa [σL] using LinearMap.congr_fun hΦid a
  -- Backward-closed finite support for the monomial coefficients of F.
  let w (t y : J) : Lc :=
    ((NovikovSeries.single t.1 1 * mon F t.2).coeff y.1).coeff y.2
  obtain ⟨ε, hε, hC⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ β, β ≠ 0 → ε ≤ e β := by
    let Q := (hfin 1).toFinset.filter (fun d => d ≠ 0)
    rcases Q.eq_empty_or_nonempty with hQ | hQ
    · refine ⟨1, one_pos, fun β hβ => ?_⟩
      by_contra hlt
      have hmem : β ∈ Q := Finset.mem_filter.mpr
        ⟨(hfin 1).mem_toFinset.mpr (by show e β < 1; linarith), hβ⟩
      rw [hQ] at hmem
      exact absurd hmem (Finset.notMem_empty _)
    · obtain ⟨β₀, hβ₀mem, hmin⟩ := Finset.exists_min_image Q e hQ
      refine ⟨min (e β₀) 1, lt_min (hp β₀ (Finset.mem_filter.mp hβ₀mem).2) one_pos,
        fun β hβ => ?_⟩
      by_cases hlt : e β < 1
      · have hmem : β ∈ Q := Finset.mem_filter.mpr
          ⟨(hfin 1).mem_toFinset.mpr (by exact hlt), hβ⟩
        exact (min_le_left _ _).trans (hmin β hmem)
      · exact (min_le_right _ _).trans (le_of_not_gt hlt)
  let W (t : J) : ℝ := e t.1 + ε * (t.2.degree : ℝ)
  have hW : ∀ {t y : J}, w t y ≠ 0 → W t ≤ W y := by
    intro t y hy
    have hy' : ((NovikovSeries.single t.1 1 * mon F t.2).coeff y.1).coeff y.2 ≠ 0 := hy
    obtain ⟨d₁, d₂, n₁, n₂, hd, hn, h1, h2⟩ :=
      novikovSuper_exists_of_coeff_mul_ne_zero hy'
    obtain ⟨rfl, rfl, -⟩ := novikovSuper_coeff_single_ne_zero (m := 0) (a := 1) h1
    rw [zero_add] at hn
    obtain ⟨l, hl, hprod⟩ := exists_list_sortedProd (K := K) t.2
    have h2' : (((l.map F).prod).coeff d₂).coeff n₂ ≠ 0 := by
      have hmonF : mon F t.2 = (l.map F).prod := hprod F
      rw [hmonF] at h2
      exact h2
    have hlen := novikovSuper_length_le (par := p) (energy := e) hp F hF0
      (ε := ε) (C := e d₂) hε (fun β hβ _ => hC β hβ) l d₂ n₂ le_rfl h2'
    have he : e t.1 + e d₂ = e y.1 := by rw [← map_add, hd]
    rw [hn] at hlen
    show e t.1 + ε * (t.2.degree : ℝ) ≤ e y.1 + ε * (y.2.degree : ℝ)
    have hlen' : ε * (t.2.degree : ℝ) ≤ e d₂ + ε * (y.2.degree : ℝ) := by
      rw [hl, mul_comm] at hlen
      exact hlen
    linarith
  have hclosed : ∀ x : J, ∃ s : Finset J, x ∈ s ∧
      ∀ y ∈ s, ∀ t, w t y ≠ 0 → t ∈ s := by
    intro x
    let Tset : Set J := {t | W t ≤ W x}
    have hTfin : Tset.Finite := by
      obtain ⟨M, hM⟩ := exists_nat_ge (W x / ε)
      refine ((hfin (W x + 1)).prod (Finsupp.finite_of_degree_le (σ := K) M)).subset ?_
      intro t ht
      have hxle : W t ≤ W x := ht
      have hdegle : e t.1 ≤ W x := by
        have hnn : 0 ≤ ε * (t.2.degree : ℝ) := mul_nonneg hε.le (Nat.cast_nonneg _)
        linarith
      have h1 : ε * (t.2.degree : ℝ) ≤ W x := by
        have hnn : 0 ≤ e t.1 := h0 t.1
        linarith
      have hdeg : (t.2.degree : ℝ) ≤ W x / ε := by
        rw [le_div_iff₀ hε]
        simpa [mul_comm] using h1
      exact ⟨by show e t.1 < W x + 1; linarith,
        by exact_mod_cast hdeg.trans hM⟩
    refine ⟨hTfin.toFinset, (Set.Finite.mem_toFinset hTfin).mpr (le_refl (W x)), ?_⟩
    intro y hy t hty
    have hyx : W y ≤ W x := (Set.Finite.mem_toFinset hTfin).mp hy
    exact (Set.Finite.mem_toFinset hTfin).mpr ((hW hty).trans hyx)
  -- Substitution by F is injective via finite-dimensional triangular localization.
  have hσinj : Function.Injective σ := by
    intro a a' haa'
    refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun n => ?_)
    let x : J := (d, n)
    obtain ⟨s, hxmem, hcl⟩ := hclosed x
    let π : S₀ →ₗ[Lc] (↥s → Lc) :=
      { toFun := fun b (t : ↥s) => c b t.val
        map_add' := fun b b' => by
          funext t
          exact hc_add b b' t.val
        map_smul' := fun r b => by
          funext t
          change c (r • b) t.val = r • c b t.val
          rw [hc_smul, smul_eq_mul] }
    let Hfull : (↥s → Lc) →ₗ[Lc] (↥s → Lc) :=
      { toFun := fun v y => ∑ t : ↥s, v t * w t.val y.val
        map_add' := fun v v' => by
          funext y
          change (∑ t : ↥s, (v + v') t * w t.val y.val) =
            (∑ t : ↥s, v t * w t.val y.val) + (∑ t : ↥s, v' t * w t.val y.val)
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Pi.add_apply, add_mul]
        map_smul' := fun r v => by
          funext y
          change (∑ t : ↥s, (r • v) t * w t.val y.val) =
            r • ∑ t : ↥s, v t * w t.val y.val
          rw [smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Pi.smul_apply, smul_eq_mul, mul_assoc] }
    have hHpi : ∀ b : S₀, Hfull (π b) = π (σ b) := by
      intro b
      funext y
      have hy : y.val ∈ s := y.property
      let N : Finset J := (novikovSuper_monomials_finite (par := p) (energy := e)
        hp hfin F hF0 y.val.1 y.val.2).toFinset
      have hN : ∀ t, w t y.val ≠ 0 → t ∈ N := fun t ht =>
        (Set.Finite.mem_toFinset _).mpr ht
      have hcoeff := novikovSuperSubstitution_coeff_eq_sum (hσsub b)
        y.val.1 y.val.2 N (fun t ht => hN t ht)
      have hNsub : N ⊆ s := by
        intro t ht
        exact hcl y.val hy t ((Set.Finite.mem_toFinset _).mp ht)
      change (∑ t : ↥s, c b t.val * w t.val y.val) =
        ((σ b).coeff y.val.1).coeff y.val.2
      rw [hcoeff]
      rw [Finset.sum_coe_sort s (fun t : J => c b t * w t y.val)]
      exact (Finset.sum_subset hNsub (fun t _ htN => by
        have hwt : w t y.val = 0 := by
          by_contra hw
          exact htN ((Set.Finite.mem_toFinset _).mpr hw)
        rw [hwt, mul_zero])).symm
    let Hrange : LinearMap.range π →ₗ[Lc] LinearMap.range π :=
      { toFun := fun v =>
          ⟨Hfull v.1, by
            obtain ⟨b, hb⟩ := v.2
            refine ⟨σ b, ?_⟩
            rw [← hb]
            exact (hHpi b).symm⟩
        map_add' := fun v v' => Subtype.ext (by
          change Hfull (v.1 + v'.1) = Hfull v.1 + Hfull v'.1
          exact Hfull.map_add v.1 v'.1)
        map_smul' := fun r v => Subtype.ext (by
          change Hfull (r • v.1) = r • Hfull v.1
          exact Hfull.map_smul r v.1) }
    have hHsurj : Function.Surjective Hrange := by
      intro z
      obtain ⟨b, hb⟩ := z.2
      refine ⟨⟨π (τ b), ⟨τ b, rfl⟩⟩, ?_⟩
      apply Subtype.ext
      change Hfull (π (τ b)) = z.1
      rw [hHpi (τ b), hστ b, hb]
    have hHinj : Function.Injective Hrange := by
      have : FiniteDimensional Lc (LinearMap.range π) := inferInstance
      exact (LinearMap.injective_iff_surjective (K := Lc)
        (V := LinearMap.range π) (f := Hrange)).mpr hHsurj
    have hHpi_eq : Hfull (π a) = Hfull (π a') := by
      rw [hHpi a, hHpi a', haa']
    have hRangeEq : (⟨π a, ⟨a, rfl⟩⟩ : LinearMap.range π) =
        ⟨π a', ⟨a', rfl⟩⟩ := by
      apply hHinj
      apply Subtype.ext
      exact hHpi_eq
    have hpi_eq : π a = π a' := congrArg Subtype.val hRangeEq
    exact congrArg (fun f : ↥s → Lc => f ⟨x, hxmem⟩) hpi_eq
  refine ⟨?_, ?_⟩
  · intro a b hab
    have hσa : σ a = b :=
      NovikovSuperSubstitution_unique_output p e F a (σ a) b (hσsub a) hab
    have hτb : τ b = a := by
      apply hσinj
      rw [hστ b, hσa]
    have hb := hτsub b
    rw [hτb] at hb
    exact hb
  · intro a a' b hab hab'
    apply hσinj
    have h1 : σ a = b :=
      NovikovSuperSubstitution_unique_output p e F a (σ a) b (hσsub a) hab
    have h2 : σ a' = b :=
      NovikovSuperSubstitution_unique_output p e F a' (σ a') b (hσsub a') hab'
    rw [h1, h2]

end HodgeAtoms
