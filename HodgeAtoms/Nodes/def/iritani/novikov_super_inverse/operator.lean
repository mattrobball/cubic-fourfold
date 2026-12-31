module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.graded
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution
import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution.api

public section

namespace HodgeAtoms

open TauCeti

set_option quotPrecheck false

variable {L D K : Type} [CommRing L] [AddCommMonoid D] [LinearOrder K]

local notation "𝓡[" p "," e "," L' "," D' "]" =>
  NovikovSeries (SuperMvPowerSeries p (AlgHom.id L' L')) D' e

local notation "mon[" V "," J "]" =>
  (List.map (fun i => V i ^ (J : K →₀ ℕ) i) ((J : K →₀ ℕ).support.sort)).prod

local notation "e[" p "," L' "," t "]" =>
  NovikovSeries.single (Prod.fst t) (SuperMvPowerSeries.monomial p (AlgHom.id L' L') (Prod.snd t) 1)

/-- The coefficient of a substituted series as a sum over any finite set of monomials containing
those that contribute. -/
theorem novikovSuperSubstitution_coeff_eq_sum {par : K → ZMod 2} {energy : D →+ ℝ}
    {V : K → 𝓡[par, energy, L, D]} {f out : 𝓡[par, energy, L, D]}
    (h : NovikovSuperSubstitution par energy V f out) (d : D) (n : K →₀ ℕ)
    (s : Finset (D × (K →₀ ℕ)))
    (hs : ∀ t, ((NovikovSeries.single t.1 1 * mon[V, t.2]).coeff d).coeff n ≠ 0 → t ∈ s) :
    (out.coeff d).coeff n = ∑ t ∈ s, (f.coeff t.1).coeff t.2 *
      ((NovikovSeries.single t.1 1 * mon[V, t.2]).coeff d).coeff n := by
  rw [NovikovSuperSubstitution_def] at h
  refine (h d n).2.trans (finsum_eq_sum_of_support_subset _ fun t ht => ?_)
  exact hs t fun h0 => ht (by show _ * _ = _; rw [h0, mul_zero])

/-- **Substitution is always defined** when the constant coefficients of the substituted series
vanish at the class zero. -/
theorem novikovSuperSubstitution_exists [Finite K] {par : K → ZMod 2} {energy : D →+ ℝ}
    (hpos : ∀ β, β ≠ 0 → 0 < energy β) (hfin : ∀ C : ℝ, {d | energy d < C}.Finite)
    (V : K → 𝓡[par, energy, L, D]) (hV : ∀ a, ((V a).coeff 0).coeff 0 = 0)
    (f : 𝓡[par, energy, L, D]) : ∃ out, NovikovSuperSubstitution par energy V f out := by
  let F (d : D) (n : K →₀ ℕ) : L := ∑ᶠ t : D × (K →₀ ℕ), (f.coeff t.1).coeff t.2 *
    ((NovikovSeries.single t.1 1 * mon[V, t.2]).coeff d).coeff n
  have hF (d : D) (n : K →₀ ℕ) (hn : ¬OddSquarefree par n) : F d n = 0 :=
    (finsum_congr fun t => by
      rw [SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hn, mul_zero]).trans finsum_zero
  refine ⟨{ coeff := fun d => { coeff := F d
                                coeff_eq_zero_of_not_oddSquarefree := fun hn => hF d _ hn }
            finite_lt := fun C => (hfin C).subset fun _ h => h.2 }, ?_⟩
  rw [NovikovSuperSubstitution_def]
  exact fun d n => ⟨(novikovSuper_monomials_finite hpos hfin V hV d n).subset
    fun t ht h0 => ht (by show _ * _ = _; rw [h0, mul_zero]), rfl⟩

/-- Two linear operators on Novikov super series whose coefficients depend on finitely many
coefficients of the argument agree as soon as they agree on the monomials. -/
theorem novikovSuper_linearMap_ext {par : K → ZMod 2} {energy : D →+ ℝ}
    {Φ Ψ : 𝓡[par, energy, L, D] →ₗ[L] 𝓡[par, energy, L, D]}
    (hΦ : ∀ d n, ∃ s : Finset (D × (K →₀ ℕ)), ∀ f f' : 𝓡[par, energy, L, D],
      (∀ t ∈ s, (f.coeff t.1).coeff t.2 = (f'.coeff t.1).coeff t.2) →
        ((Φ f).coeff d).coeff n = ((Φ f').coeff d).coeff n)
    (hΨ : ∀ d n, ∃ s : Finset (D × (K →₀ ℕ)), ∀ f f' : 𝓡[par, energy, L, D],
      (∀ t ∈ s, (f.coeff t.1).coeff t.2 = (f'.coeff t.1).coeff t.2) →
        ((Ψ f).coeff d).coeff n = ((Ψ f').coeff d).coeff n)
    (h : ∀ t : D × (K →₀ ℕ), Φ e[par, L, t] = Ψ e[par, L, t]) : Φ = Ψ := by
  classical
  refine LinearMap.ext fun f => NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun n => ?_)
  obtain ⟨s, hs⟩ := hΦ d n
  obtain ⟨s', hs'⟩ := hΨ d n
  let g : 𝓡[par, energy, L, D] := ∑ t ∈ s ∪ s', (f.coeff t.1).coeff t.2 • e[par, L, t]
  have hg (t : D × (K →₀ ℕ)) (ht : t ∈ s ∪ s') :
      (f.coeff t.1).coeff t.2 = (g.coeff t.1).coeff t.2 := by
    rw [NovikovSeries.coeff_sum, superCoeff_sum, Finset.sum_eq_single_of_mem t ht]
    · rw [NovikovSeries.coeff_smul, SuperMvPowerSeries.coeff_smul,
        NovikovSeries.coeff_single_same, smul_eq_mul]
      by_cases ho : OddSquarefree par t.2
      · rw [SuperMvPowerSeries.coeff_monomial_same ho, mul_one]
      · rw [SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ ho, zero_mul]
    · intro r _ hr
      rw [NovikovSeries.coeff_smul, SuperMvPowerSeries.coeff_smul, smul_eq_mul]
      by_contra h0
      obtain ⟨h1, h2, -⟩ := novikovSuper_coeff_single_ne_zero (right_ne_zero_of_mul h0)
      exact hr (Prod.ext h1.symm h2.symm)
  have hΦΨ : Φ g = Ψ g := by
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [map_smul, map_smul, h]
  rw [hs f g fun t ht => hg t (Finset.mem_union_left _ ht), hΦΨ,
    ← hs' f g fun t ht => hg t (Finset.mem_union_right _ ht)]

/-- Scalars act on Novikov super series as central constant series. -/
theorem novikovSuper_smul_eq_mul {par : K → ZMod 2} {energy : D →+ ℝ} (c : L)
    (f : 𝓡[par, energy, L, D]) :
    c • f = NovikovSeries.single 0 (SuperMvPowerSeries.C par (AlgHom.id L L) c) * f ∧
      c • f = f * NovikovSeries.single 0 (SuperMvPowerSeries.C par (AlgHom.id L L) c) := by
  constructor <;> refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun n => ?_)
  · rw [NovikovSeries.coeff_smul, SuperMvPowerSeries.coeff_smul,
      NovikovSeries.coeff_single_zero_mul, SuperMvPowerSeries.coeff_C_mul, smul_eq_mul]
  · have h : (AlgHom.id L L) ^ oddDegree par n = AlgHom.id L L := one_pow _
    rw [NovikovSeries.coeff_smul, SuperMvPowerSeries.coeff_smul,
      NovikovSeries.coeff_mul_single_zero, SuperMvPowerSeries.coeff_mul_C, h, AlgHom.id_apply,
      smul_eq_mul, mul_comm]

/-- Multiplication by a fixed series depends on finitely many coefficients at a time. -/
theorem novikovSuper_mul_finitelyDetermined {par : K → ZMod 2} {energy : D →+ ℝ}
    (hpos : ∀ β, β ≠ 0 → 0 < energy β) (hfin : ∀ C : ℝ, {d | energy d < C}.Finite)
    (x : 𝓡[par, energy, L, D]) (d : D) (n : K →₀ ℕ) :
    ∃ s : Finset (D × (K →₀ ℕ)), ∀ f f' : 𝓡[par, energy, L, D],
      (∀ t ∈ s, (f.coeff t.1).coeff t.2 = (f'.coeff t.1).coeff t.2) →
        ((x * f).coeff d).coeff n = ((x * f').coeff d).coeff n ∧
        ((f * x).coeff d).coeff n = ((f' * x).coeff d).coeff n := by
  classical
  let A := (finite_add_eq_of_energy hpos hfin d).toFinset
  have hA (q : D × D) : q ∈ A ↔ q.1 + q.2 = d := Set.Finite.mem_toFinset _
  refine ⟨(A.image Prod.fst ∪ A.image Prod.snd) ×ˢ
    ((Finset.antidiagonal n).image Prod.fst ∪ (Finset.antidiagonal n).image Prod.snd),
    fun f f' h => ?_⟩
  by_cases hn : OddSquarefree par n
  · constructor
    · rw [novikovSuper_coeff_mul x f d A hA hn, novikovSuper_coeff_mul x f' d A hA hn]
      refine Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun p hp => ?_
      rw [h (q.2, p.2) (Finset.mem_product.mpr
        ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq),
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)⟩)]
    · rw [novikovSuper_coeff_mul f x d A hA hn, novikovSuper_coeff_mul f' x d A hA hn]
      refine Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun p hp => ?_
      rw [h (q.1, p.1) (Finset.mem_product.mpr
        ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hq),
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)⟩)]
  · constructor <;>
      rw [SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hn,
        SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hn]

/-- **Substitution is a ring homomorphism.** Substituting supercommuting series whose constant
coefficients vanish at the class zero, with vanishing squares for the odd ones, is a ring
homomorphism which is linear over the coefficients, fixes the curve monomials, and each of whose
coefficients depends on finitely many coefficients of the argument. -/
theorem novikovSuperSubstitution_ringHom [Finite K] {par : K → ZMod 2} {energy : D →+ ℝ}
    (hpos : ∀ β, β ≠ 0 → 0 < energy β) (hfin : ∀ C : ℝ, {d | energy d < C}.Finite)
    (V : K → 𝓡[par, energy, L, D]) (hV : ∀ a, ((V a).coeff 0).coeff 0 = 0)
    (hs : ∀ a b, V a * V b =
      (if par a = 1 ∧ par b = 1 then (-1 : ℤˣ) else 1) • (V b * V a))
    (hq : ∀ a, par a = 1 → V a * V a = 0) :
    ∃ σ : 𝓡[par, energy, L, D] →+* 𝓡[par, energy, L, D],
      (∀ f, NovikovSuperSubstitution par energy V f (σ f)) ∧
      (∀ (c : L) f, σ (c • f) = c • σ f) ∧
      (∀ t : D × (K →₀ ℕ), σ e[par, L, t] = NovikovSeries.single t.1 1 * mon[V, t.2]) ∧
      ∀ d n, ∃ s : Finset (D × (K →₀ ℕ)), ∀ f f' : 𝓡[par, energy, L, D],
        (∀ t ∈ s, (f.coeff t.1).coeff t.2 = (f'.coeff t.1).coeff t.2) →
          ((σ f).coeff d).coeff n = ((σ f').coeff d).coeff n := by
  classical
  choose φ hφ using novikovSuperSubstitution_exists hpos hfin V hV
  let N (d : D) (n : K →₀ ℕ) := (novikovSuper_monomials_finite hpos hfin V hV d n).toFinset
  have hc (f : 𝓡[par, energy, L, D]) (d : D) (n : K →₀ ℕ) : ((φ f).coeff d).coeff n =
      ∑ t ∈ N d n, (f.coeff t.1).coeff t.2 *
        ((NovikovSeries.single t.1 1 * mon[V, t.2]).coeff d).coeff n :=
    novikovSuperSubstitution_coeff_eq_sum (hφ f) d n _ fun t ht =>
      (Set.Finite.mem_toFinset _).mpr ht
  let Φ : 𝓡[par, energy, L, D] →ₗ[L] 𝓡[par, energy, L, D] :=
    { toFun := φ
      map_add' := fun f g => NovikovSeries.ext fun d =>
        SuperMvPowerSeries.ext (funext fun n => by
          rw [NovikovSeries.coeff_add, SuperMvPowerSeries.coeff_add, hc, hc, hc,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun t _ => by
            rw [NovikovSeries.coeff_add, SuperMvPowerSeries.coeff_add, add_mul])
      map_smul' := fun c f => NovikovSeries.ext fun d =>
        SuperMvPowerSeries.ext (funext fun n => by
          rw [RingHom.id_apply, NovikovSeries.coeff_smul, SuperMvPowerSeries.coeff_smul, hc, hc,
            Finset.smul_sum]
          exact Finset.sum_congr rfl fun t _ => by
            rw [NovikovSeries.coeff_smul, SuperMvPowerSeries.coeff_smul, smul_mul_assoc]) }
  have hfd (d : D) (n : K →₀ ℕ) : ∃ s : Finset (D × (K →₀ ℕ)), ∀ f f' : 𝓡[par, energy, L, D],
      (∀ t ∈ s, (f.coeff t.1).coeff t.2 = (f'.coeff t.1).coeff t.2) →
        ((Φ f).coeff d).coeff n = ((Φ f').coeff d).coeff n :=
    ⟨N d n, fun f f' h => (hc f d n).trans
      ((Finset.sum_congr rfl fun t ht => by rw [h t ht]).trans (hc f' d n).symm)⟩
  have hzero (t : D × (K →₀ ℕ)) (ho : ¬OddSquarefree par t.2) :
      (e[par, L, t] : 𝓡[par, energy, L, D]) = 0 := by
    rw [SuperMvPowerSeries.monomial_eq_zero_of_not_oddSquarefree ho, NovikovSeries.single_zero]
  have hmon (t : D × (K →₀ ℕ)) : Φ e[par, L, t] = NovikovSeries.single t.1 1 * mon[V, t.2] := by
    by_cases ho : OddSquarefree par t.2
    · refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun n => ?_)
      refine (novikovSuperSubstitution_coeff_eq_sum (hφ _) d n (insert t (N d n)) fun r hr =>
        Finset.mem_insert_of_mem ((Set.Finite.mem_toFinset _).mpr hr)).trans ?_
      rw [Finset.sum_eq_single_of_mem t (Finset.mem_insert_self _ _) fun r _ hr => ?_]
      · rw [NovikovSeries.coeff_single_same, SuperMvPowerSeries.coeff_monomial_same ho, one_mul]
      · by_contra h0
        obtain ⟨h1, h2, -⟩ := novikovSuper_coeff_single_ne_zero (left_ne_zero_of_mul h0)
        exact hr (Prod.ext h1 h2)
    · rw [hzero t ho, map_zero, sortedProd_eq_zero_of_not_oddSquarefree hq t.2 ho, mul_zero]
  have hone : Φ 1 = 1 := by
    have h := hmon (0, 0)
    rw [Finsupp.support_zero, Finset.sort_empty, List.map_nil, List.prod_nil, mul_one] at h
    exact h
  -- multiplicativity on two monomials
  have hmm (t s : D × (K →₀ ℕ)) :
      Φ (e[par, L, t] * e[par, L, s]) = Φ e[par, L, t] * Φ e[par, L, s] := by
    have h1 : (e[par, L, t] * e[par, L, s] : 𝓡[par, energy, L, D]) =
        ((-1 : ℤˣ) ^ koszulExponent par t.2 s.2) • e[par, L, t + s] := by
      rw [NovikovSeries.single_mul_single, SuperMvPowerSeries.monomial_mul_monomial, map_one,
        mul_one]
      refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun n => ?_)
      rw [novikovSuper_coeff_units_smul]
      by_cases hd : d = (t + s).1
      · subst hd
        rw [NovikovSeries.coeff_single_same]
        exact (congrArg (fun z : SuperMvPowerSeries par (AlgHom.id L L) => z.coeff n)
          (NovikovSeries.coeff_single_same (t.1 + s.1) _)).trans
          (SuperMvPowerSeries.coeff_smul _ _ _)
      · have hd' : d ≠ t.1 + s.1 := hd
        rw [NovikovSeries.coeff_single_of_ne hd, NovikovSeries.coeff_single_of_ne hd',
          SuperMvPowerSeries.coeff_zero, smul_zero]
    rw [h1, map_zsmul_unit, hmon, hmon, hmon, novikovSuper_monomial_mul_monomial hpos hfin hs]
  have hcomp {x : 𝓡[par, energy, L, D]} (left : Bool) (d : D) (n : K →₀ ℕ) :
      ∃ s : Finset (D × (K →₀ ℕ)), ∀ f f' : 𝓡[par, energy, L, D],
        (∀ t ∈ s, (f.coeff t.1).coeff t.2 = (f'.coeff t.1).coeff t.2) →
          ((Φ (if left then x * f else f * x)).coeff d).coeff n =
            ((Φ (if left then x * f' else f' * x)).coeff d).coeff n ∧
          (((if left then x * Φ f else Φ f * x)).coeff d).coeff n =
            (((if left then x * Φ f' else Φ f' * x)).coeff d).coeff n := by
    obtain ⟨s, hs1⟩ := hfd d n
    choose A hA using novikovSuper_mul_finitelyDetermined hpos hfin x
    choose A' hA' using hfd
    refine ⟨s.biUnion (fun t => A t.1 t.2) ∪ (A d n).biUnion fun t => A' t.1 t.2,
      fun f f' h => ⟨?_, ?_⟩⟩
    · refine hs1 _ _ fun t ht => ?_
      have h1 := hA t.1 t.2 f f' fun r hr =>
        h r (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨t, ht, hr⟩))
      cases left
      · exact h1.2
      · exact h1.1
    · have h1 := hA d n (Φ f) (Φ f') fun t ht => hA' t.1 t.2 f f' fun r hr =>
        h r (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, ht, hr⟩))
      cases left
      · exact h1.2
      · exact h1.1
  let mulL (x : 𝓡[par, energy, L, D]) : 𝓡[par, energy, L, D] →ₗ[L] 𝓡[par, energy, L, D] :=
    { toFun := fun f => x * f
      map_add' := mul_add x
      map_smul' := fun c f => by
        rw [RingHom.id_apply, (novikovSuper_smul_eq_mul c f).2,
          (novikovSuper_smul_eq_mul c (x * f)).2, mul_assoc] }
  let mulR (x : 𝓡[par, energy, L, D]) : 𝓡[par, energy, L, D] →ₗ[L] 𝓡[par, energy, L, D] :=
    { toFun := fun f => f * x
      map_add' := fun f g => add_mul f g x
      map_smul' := fun c f => by
        rw [RingHom.id_apply, (novikovSuper_smul_eq_mul c f).1,
          (novikovSuper_smul_eq_mul c (f * x)).1, mul_assoc] }
  have hml (t : D × (K →₀ ℕ)) (g : 𝓡[par, energy, L, D]) :
      Φ (e[par, L, t] * g) = Φ e[par, L, t] * Φ g := by
    refine LinearMap.congr_fun (novikovSuper_linearMap_ext
      (Φ := Φ.comp (mulL e[par, L, t]))
      (Ψ := (mulL (Φ e[par, L, t])).comp Φ)
      (fun d n => ?_) (fun d n => ?_) fun s => hmm t s) g
    · obtain ⟨s, h⟩ := hcomp (x := e[par, L, t]) true d n
      exact ⟨s, fun f f' hf => (h f f' hf).1⟩
    · obtain ⟨s, h⟩ := hcomp (x := Φ e[par, L, t]) true d n
      exact ⟨s, fun f f' hf => (h f f' hf).2⟩
  have hmul (f g : 𝓡[par, energy, L, D]) : Φ (f * g) = Φ f * Φ g := by
    refine LinearMap.congr_fun (novikovSuper_linearMap_ext
      (Φ := Φ.comp (mulR g))
      (Ψ := (mulR (Φ g)).comp Φ)
      (fun d n => ?_) (fun d n => ?_) fun t => hml t g) f
    · obtain ⟨s, h⟩ := hcomp (x := g) false d n
      exact ⟨s, fun f f' hf => (h f f' hf).1⟩
    · obtain ⟨s, h⟩ := hcomp (x := Φ g) false d n
      exact ⟨s, fun f f' hf => (h f f' hf).2⟩
  exact ⟨{ toFun := Φ, map_one' := hone, map_mul' := hmul, map_zero' := map_zero Φ,
           map_add' := map_add Φ }, hφ, fun c f => map_smul Φ c f, hmon, hfd⟩

end HodgeAtoms
