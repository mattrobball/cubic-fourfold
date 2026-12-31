module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.subdivision.toric_map_public.toricMap
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.Basic.Complex.Basic
public import Hironaka.Scheme.BlowUp.UniversalProperty
import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_of_morphism.cone_le_of_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_of_morphism.projective_subdivision_of_realizes.monomial_order
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_of_morphism.projective_subdivision_of_realizes.newton_exponent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_of_morphism.projective_subdivision_of_realizes.blowup_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_of_morphism.projective_subdivision_of_realizes.toric_stalk_chart

/-!
# The exponent of the centre of a blow-up on a cone

Over a flat affine base where a blow-up is toroidal, the monomial orders of the centre are, up to a
positive multiple, linear on each cone of the fan and strictly larger than that linear form off it.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- The ideal of `T` of the fractions whose value at a monomial valuation is positive. -/
private theorem exists_positive_ideal {ι R T : Type*} [CommRing R] [IsDomain R] [CommRing T]
    [Algebra R T] (hinj : Function.Injective (algebraMap R T)) (x : (ι →₀ ℕ) → R)
    (hx0 : x 0 = 1) (hxadd : ∀ M M', x (M + M') = x M * x M')
    (v : AddValuation R ℕ∞) (w : (ι →₀ ℕ) →+ ℕ) (hv : ∀ M, v (x M) = w M)
    (hpos : ∀ t : T, ∃ M r, algebraMap R T (x M) * t = algebraMap R T r ∧ (w M : ℕ∞) ≤ v r) :
    ∃ 𝔴 : Ideal T, 𝔴.IsPrime ∧ ∀ (t : T) (M : ι →₀ ℕ) (r : R),
      algebraMap R T (x M) * t = algebraMap R T r → (t ∈ 𝔴 ↔ (w M : ℕ∞) < v r) := by
  have hlt (a b : ℕ) (c d : ℕ∞) (h : c + b = d + a) (hc : (a : ℕ∞) < c) : (b : ℕ∞) < d := by
    have h1 : (a : ℕ∞) + b < d + a :=
      h ▸ (WithTop.add_lt_add_iff_right (ENat.natCast_ne_top b)).2 hc
    rw [add_comm d] at h1
    exact (WithTop.add_lt_add_iff_left (ENat.natCast_ne_top a)).1 h1
  have hwell (t : T) (M M' : ι →₀ ℕ) (r r' : R) (h : algebraMap R T (x M) * t = algebraMap R T r)
      (h' : algebraMap R T (x M') * t = algebraMap R T r') (hr : (w M : ℕ∞) < v r) :
      (w M' : ℕ∞) < v r' := by
    have he : x M' * r = x M * r' := by
      refine hinj ?_
      rw [map_mul, map_mul, ← h, ← h']
      ring
    refine hlt (w M) (w M') (v r) (v r') ?_ hr
    have := congrArg v he
    rw [v.map_mul, v.map_mul, hv, hv] at this
    rw [add_comm, this, add_comm]
  let P (t : T) : Prop := ∃ M r, algebraMap R T (x M) * t = algebraMap R T r ∧ (w M : ℕ∞) < v r
  have hP (t : T) (M : ι →₀ ℕ) (r : R) (h : algebraMap R T (x M) * t = algebraMap R T r) :
      P t ↔ (w M : ℕ∞) < v r := by
    refine ⟨?_, fun hr => ⟨M, r, h, hr⟩⟩
    rintro ⟨M', r', h', hr'⟩
    exact hwell t M' M r' r h' h hr'
  have hmul (s t : T) (M M' : ι →₀ ℕ) (r r' : R)
      (h : algebraMap R T (x M) * s = algebraMap R T r)
      (h' : algebraMap R T (x M') * t = algebraMap R T r') :
      algebraMap R T (x (M + M')) * (s * t) = algebraMap R T (r * r') := by
    rw [hxadd, map_mul, map_mul, ← h, ← h']
    ring
  have hsum (M M' : ι →₀ ℕ) : ((w (M + M') : ℕ) : ℕ∞) = w M + w M' := by
    rw [map_add, Nat.cast_add]
  have hstrict (a b : ℕ) (c d : ℕ∞) (hc : (a : ℕ∞) ≤ c) (hd : (b : ℕ∞) < d) :
      (a : ℕ∞) + b < c + d :=
    ((WithTop.add_lt_add_iff_left (ENat.natCast_ne_top a)).2 hd).trans_le (add_le_add_left hc d)
  have hzero : P 0 := by
    refine ⟨0, 0, by rw [mul_zero, map_zero], ?_⟩
    rw [v.map_zero]
    exact ENat.natCast_lt_top _
  have hone : ¬ P 1 := by
    rw [hP 1 0 1 (by rw [hx0, mul_one])]
    rw [v.map_one, map_zero]
    exact lt_irrefl _
  let 𝔴 : Ideal T :=
    { carrier := {t | P t}
      zero_mem' := hzero
      add_mem' := by
        rintro s t ⟨M, r, h, hr⟩ ⟨M', r', h', hr'⟩
        refine ⟨M + M', x M' * r + x M * r', ?_, ?_⟩
        · rw [hxadd, map_add, map_mul, map_mul, map_mul, ← h, ← h']
          ring
        · refine lt_of_lt_of_le (lt_min ?_ ?_) (v.map_add _ _)
          · rw [v.map_mul, hv, map_add, Nat.cast_add, add_comm (w M : ℕ∞)]
            exact (WithTop.add_lt_add_iff_left (ENat.natCast_ne_top _)).2 hr
          · rw [v.map_mul, hv, map_add, Nat.cast_add]
            exact (WithTop.add_lt_add_iff_left (ENat.natCast_ne_top _)).2 hr'
      smul_mem' := by
        rintro s t ⟨M', r', h', hr'⟩
        obtain ⟨M, r, h, hr⟩ := hpos s
        refine ⟨M + M', r * r', hmul s t M M' r r' h h', ?_⟩
        rw [hsum, v.map_mul]
        exact hstrict _ _ _ _ hr hr' }
  refine ⟨𝔴, ⟨(Ideal.ne_top_iff_one _).2 hone, fun {s t} hst => ?_⟩, hP⟩
  obtain ⟨M, r, h, hr⟩ := hpos s
  obtain ⟨M', r', h', hr'⟩ := hpos t
  have := (hP (s * t) _ _ (hmul s t M M' r r' h h')).1 hst
  rw [hsum, v.map_mul] at this
  rcases hr.lt_or_eq with hr1 | hr1
  · exact Or.inl ((hP s M r h).2 hr1)
  · rcases hr'.lt_or_eq with hr2 | hr2
    · exact Or.inr ((hP t M' r' h').2 hr2)
    · rw [← hr1, ← hr2] at this
      exact absurd this (lt_irrefl _)

/-- Let `f` be the blow-up of `I`, toroidal over the open `O` with chart `b` for the fan of a cell,
and `R` a domain flat over the coordinate ring with `Spec R → O`, in which the ideal `J` of `I`
contains a monomial. Then for every cone `σ` of the fan there are `N > 0` and a linear form `a`
with natural coefficients such that `N` times the monomial order of `J` at `u` is at most `a u`,
with equality exactly for `u` in `σ`. -/
@[blueprint "HodgeAtoms.exists_exponent_on_cone_of_isBlowUp"]
theorem exists_exponent_on_cone_of_isBlowUp {X W : Scheme.{0}} (f : W ⟶ X)
    (I : X.IdealSheafData) (hf : IsBlowUp I f) (O : X.Opens)
    {K : ConeComplex.{0}} (Δ : K.Subdivision) (c : K.Cell) [Fintype (K.rays c)]
    (b : O.toScheme ⟶ 𝔸(K.rays c; 𝐒))
    (q : (f ⁻¹ᵁ O).toScheme ⟶ (Δ.fan c).algebraicRealization)
    (hq : IsPullback (f ∣_ O) q b (Δ.toricMap c).left)
    (R : Type) [CommRing R] [IsDomain R] [Algebra (MvPolynomial (K.rays c) ℂ) R]
    [Module.Flat (MvPolynomial (K.rays c) ℂ) R] (jO : Spec (.of R) ⟶ O.toScheme)
    (hjO : jO ≫ b = Spec.map (CommRingCat.ofHom
      (algebraMap (MvPolynomial (K.rays c) ℂ) R)) ≫ (AffineSpace.SpecIso (K.rays c) (.of ℂ)).inv)
    [Flat (jO ≫ O.ι)] (J : Ideal R)
    (hJ : I.comap (jO ≫ O.ι) =
      Scheme.IdealSheafData.ofIdealTop (J.map (Scheme.ΓSpecIso (.of R)).inv.hom))
    (Kx : K.rays c →₀ ℕ)
    (hKx : algebraMap (MvPolynomial (K.rays c) ℂ) R (monomial Kx 1) ∈ J)
    (val : (K.rays c → ℕ) → AddValuation R ℕ∞)
    (hfil : ∀ (u : K.rays c → ℕ) (n : ℕ) (g : R), (n : ℕ∞) ≤ val u g ↔
      g ∈ (Ideal.span ((fun a => monomial a (1 : ℂ)) '' {a | n ≤ Finsupp.weight u a})).map
        (algebraMap (MvPolynomial (K.rays c) ℂ) R))
    (hmon : ∀ (u : K.rays c → ℕ) (a : K.rays c →₀ ℕ),
      val u (algebraMap (MvPolynomial (K.rays c) ℂ) R (monomial a 1)) = Finsupp.weight u a)
    (U : Finset (K.rays c → ℕ)) (σ : PointedCone ℝ (K.rays c → ℝ)) (hσ : σ ∈ (Δ.fan c).cones) :
    ∃ N : ℕ, 0 < N ∧ ∃ a : K.rays c → ℕ, ∀ u ∈ U,
      (N : ℕ∞) * (⨅ g ∈ J, val u g) ≤ ((∑ r, a r * u r : ℕ) : ℕ∞) ∧
        (((∑ r, a r * u r : ℕ) : ℕ∞) = N * (⨅ g ∈ J, val u g) ↔ (fun r => (u r : ℝ)) ∈ σ) := by
  classical
  let emb (u : K.rays c → ℕ) : K.rays c → ℝ := fun r => (u r : ℝ)
  let cast (u : K.rays c → ℕ) : K.rays c → ℤ := fun r => (u r : ℤ)
  have hemb (u : K.rays c → ℕ) : K.cellLattice c (cast u) = emb u := by
    funext r
    change ((u r : ℤ) : ℝ) = (u r : ℝ)
    exact Int.cast_natCast _
  -- integral generators of the cone
  obtain ⟨s, hs⟩ := TauCeti.Toric.isLatticeRational_iff.1 ((Δ.fan c).isToricCone hσ).rational
  let G₀ : Finset (K.rays c → ℕ) := s.image fun m r => (m r).toNat
  have hG₀ : emb '' (G₀ : Set (K.rays c → ℕ)) = K.cellLattice c '' (s : Set (K.rays c → ℤ)) := by
    rw [Finset.coe_image, Set.image_image]
    refine Set.image_congr fun m hm => ?_
    have hmσ : K.cellLattice c m ∈ σ := by
      rw [hs]
      exact PointedCone.subset_hull (Set.mem_image_of_mem _ hm)
    have hpos : K.cellLattice c m ∈ (Δ.fan c).support :=
      (Δ.fan c).mem_support.2 ⟨σ, hσ, hmσ⟩
    rw [Δ.support_eq c] at hpos
    funext r
    have h0 : (0 : ℝ) ≤ (m r : ℝ) := hpos r
    have h0' : 0 ≤ m r := by exact_mod_cast h0
    change (((m r).toNat : ℕ) : ℝ) = (m r : ℝ)
    exact_mod_cast Int.toNat_of_nonneg h0'
  let U' := U ∪ G₀
  let G := U'.filter fun u => emb u ∈ σ
  have hGσ : ∀ u ∈ G, emb u ∈ σ := fun u hu => (Finset.mem_filter.1 hu).2
  have hG₀G : G₀ ⊆ G := by
    intro u hu
    refine Finset.mem_filter.2 ⟨Finset.mem_union_right _ hu, ?_⟩
    have : emb u ∈ emb '' (G₀ : Set (K.rays c → ℕ)) := Set.mem_image_of_mem _ hu
    rw [hG₀] at this
    rw [hs]
    exact PointedCone.subset_hull this
  have hσG : σ = PointedCone.hull ℝ (K.cellLattice c '' (G.image cast : Set (K.rays c → ℤ))) := by
    have himage : K.cellLattice c '' (G.image cast : Set (K.rays c → ℤ)) =
        emb '' (G : Set (K.rays c → ℕ)) := by
      rw [Finset.coe_image, Set.image_image]
      exact Set.image_congr fun u _ => hemb u
    rw [himage]
    refine le_antisymm ?_ (Submodule.span_le.2 ?_)
    · conv_lhs => rw [hs, ← hG₀]
      exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.2 hG₀G))
    · rintro _ ⟨u, hu, rfl⟩
      exact hGσ u hu
  have hdual (m : (K.rays c → ℤ) →+ ℤ)
      (hm : m ∈ TauCeti.Toric.dualSemigroup (Δ.fan c).lattice σ) :
      ∀ u ∈ G, 0 ≤ m (cast u) := by
    rw [hσG, TauCeti.Toric.mem_dualSemigroup_hull_image] at hm
    exact fun u hu => hm _ (Finset.mem_image_of_mem _ hu)
  have hcoord (m : (K.rays c → ℤ) →+ ℤ) (n : K.rays c → ℤ) :
      m n = ∑ i, m (Pi.single i 1) * n i := by
    conv_lhs => rw [← Finset.univ_sum_single n]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : Pi.single i (n i) = n i • (Pi.single i 1 : K.rays c → ℤ) := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this, map_zsmul, smul_eq_mul, mul_comm]
  -- the chart of the toric map
  let vs : K.rays c → ℕ := ∑ u ∈ G, u
  have hvs : emb vs ∈ σ := by
    have : emb vs = ∑ u ∈ G, emb u := by
      funext r
      simp only [emb, vs, Finset.sum_apply, Nat.cast_sum]
    rw [this]
    exact Submodule.sum_mem (σ : Submodule NNReal (K.rays c → ℝ)) hGσ
  obtain ⟨T, _, _, _, hinj, ⟨κ, _, hκ⟩, hβ, hden⟩ :=
    exists_toric_chart_of_flat f O Δ c b q hq R jO hjO ⟨σ, hσ⟩
  let x (M : K.rays c →₀ ℕ) : R := algebraMap (MvPolynomial (K.rays c) ℂ) R (monomial M 1)
  have hx0 : x 0 = 1 := by
    simp only [x, monomial_zero', C_1, map_one]
  have hxadd (M M' : K.rays c →₀ ℕ) : x (M + M') = x M * x M' := by
    simp only [x, ← map_mul, monomial_mul_monomial, mul_one]
  have hxval (u : K.rays c → ℕ) (M : K.rays c →₀ ℕ) : val u (x M) = Finsupp.weight u M := hmon u M
  have hdenval (t : T) : ∃ (M : K.rays c →₀ ℕ) (r : R),
      algebraMap R T (x M) * t = algebraMap R T r ∧
        ∀ u : K.rays c → ℕ, emb u ∈ σ → (Finsupp.weight u M : ℕ∞) ≤ val u r := by
    obtain ⟨M, r, hr, h⟩ := hden t
    refine ⟨M, r, h, fun u hu => (hfil u _ r).2 ?_⟩
    exact Ideal.map_mono (Ideal.span_mono (Set.image_mono (show
      {a : K.rays c →₀ ℕ | ∀ u : K.rays c → ℕ, (fun i => (u i : ℝ)) ∈ σ →
        Finsupp.weight u M ≤ Finsupp.weight u a} ⊆
        {a | Finsupp.weight u M ≤ Finsupp.weight u a} from fun a ha => ha u hu))) hr
  obtain ⟨𝔴, _, h𝔴⟩ := exists_positive_ideal hinj x hx0 hxadd (val vs)
    (Finsupp.weight vs) (hxval vs) fun t => by
      obtain ⟨M, r, h, hr⟩ := hdenval t
      exact ⟨M, r, h, hr vs hvs⟩
  have hunit (t : T) (ht : t ∉ 𝔴) (M : K.rays c →₀ ℕ) (r : R)
      (h : algebraMap R T (x M) * t = algebraMap R T r)
      (hr : (Finsupp.weight vs M : ℕ∞) ≤ val vs r) : val vs r = Finsupp.weight vs M :=
    le_antisymm (not_lt.1 fun hlt => ht ((h𝔴 t M r h).2 hlt)) hr
  obtain ⟨g₀, hg₀, -, hfrac, hup⟩ := exists_generator_of_isBlowUp_chart I f hf hinj (jO ≫ O.ι)
    J hJ κ hκ 𝔴
  have key := exists_weight_exponent (k := ℂ) (ι := K.rays c) (R := R) val hmon
    (fun G' n g h => (mem_weightIdeal_forall_iff (k := ℂ) G' n g).1 fun u hu =>
      (hfil u _ g).1 (h u hu))
    U' G (Finset.filter_subset _ _) J Kx hKx g₀ hg₀ ?_ ?_ ?_
  · obtain ⟨N, hN, a, ha⟩ := key
    refine ⟨N, hN, a, fun u hu => ?_⟩
    have hu' : u ∈ U' := Finset.mem_union_left _ hu
    have hw : ∑ r, a r * u r = Finsupp.weight u a := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ fun i => zero_smul ℕ (u i)]
      simp only [smul_eq_mul]
    rw [hw]
    refine ⟨(ha u hu').1, (ha u hu').2.trans ?_⟩
    exact ⟨hGσ u, fun h => Finset.mem_filter.2 ⟨hu', h⟩⟩
  · intro g hg
    obtain ⟨p, t, ht, hgt⟩ := hfrac g hg
    obtain ⟨Mp, rp, hp, hrp⟩ := hdenval p
    obtain ⟨Mt, rt, htt, hrt⟩ := hdenval t
    refine ⟨Mp + Mt, x Mt * rp, x Mp * rt, fun u hu => ?_, fun u hu => ?_, ?_, ?_⟩
    · rw [(val u).map_mul, hxval, map_add, Nat.cast_add, add_comm (Finsupp.weight u Mt : ℕ∞)]
      exact add_le_add_left (hrp u (hGσ u hu)) _
    · rw [(val u).map_mul, hxval, map_add, Nat.cast_add]
      exact add_le_add_right (hrt u (hGσ u hu)) _
    · change val vs (x Mp * rt) = _
      rw [(val vs).map_mul, hxval, hunit t ht Mt rt htt (hrt vs hvs), map_add, Nat.cast_add]
    · refine hinj ?_
      rw [map_mul, map_mul, map_mul, map_mul, ← hp, ← htt]
      linear_combination (algebraMap R T (x Mp) * algebraMap R T (x Mt)) * hgt
  · intro s' hs'
    have hsσ : ∀ v ∈ σ, 0 ≤ ∑ i, (s' i : ℝ) * v i := by
      intro v hv
      rw [hσG] at hv
      induction hv using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨_, hm, rfl⟩ := hv
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hm
        have h0 := hs' u hu
        have h1 : ∑ i, (s' i : ℝ) * K.cellLattice c (cast u) i =
            ((∑ i, s' i * (u i : ℤ) : ℤ) : ℝ) := by
          rw [hemb, Int.cast_sum]
          simp only [Int.cast_mul, Int.cast_natCast, emb]
        rw [h1]
        exact_mod_cast h0
      | zero => simp
      | add v w _ _ hv hw =>
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        exact add_nonneg hv hw
      | smul r v _ hv =>
        have : ∑ i, (s' i : ℝ) * (r • v) i = (r : ℝ) * ∑ i, (s' i : ℝ) * v i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          change (s' i : ℝ) * ((r : ℝ) * v i) = _
          ring
        rw [this]
        exact mul_nonneg r.2 hv
    obtain ⟨β, hβeq⟩ := hβ s' hsσ
    obtain ⟨N, h, h', e, e', hh, hh', he, he', h1, h2⟩ := hup β
    refine ⟨N, h, h', hh, hh', ?_, ?_⟩
    · obtain ⟨Me, re, hee, hre⟩ := hdenval e
      obtain ⟨Me', re', hee', hre'⟩ := hdenval e'
      have hre1 := hunit e he Me re hee (hre vs hvs)
      have hre2 := hunit e' he' Me' re' hee' (hre' vs hvs)
      have hR : h' * re * x Me' = g₀ ^ N * re' * x Me := by
        refine hinj ?_
        rw [map_mul, map_mul, map_mul, map_mul, map_pow, ← hee, ← hee']
        linear_combination (algebraMap R T (x Me) * algebraMap R T (x Me')) * h2
      have hv := congrArg (val vs) hR
      rw [(val vs).map_mul, (val vs).map_mul, (val vs).map_mul, (val vs).map_mul,
        (val vs).map_pow, hre1, hre2, hxval, hxval] at hv
      change val vs h' = N • val vs g₀
      have hfin : (Finsupp.weight vs Me : ℕ∞) + Finsupp.weight vs Me' ≠ ⊤ := by
        rw [← Nat.cast_add]
        exact ENat.natCast_ne_top _
      have h3 : val vs h' + ((Finsupp.weight vs Me : ℕ∞) + Finsupp.weight vs Me') =
          N • val vs g₀ + ((Finsupp.weight vs Me : ℕ∞) + Finsupp.weight vs Me') := by
        rw [← add_assoc, hv, add_assoc, add_comm (Finsupp.weight vs Me' : ℕ∞)]
      exact (WithTop.add_right_inj hfin).1 h3
    · refine hinj ?_
      rw [map_mul, map_mul]
      change algebraMap R T (algebraMap (MvPolynomial (K.rays c) ℂ) R _) * algebraMap R T h =
        algebraMap R T (algebraMap (MvPolynomial (K.rays c) ℂ) R _) * algebraMap R T h'
      rw [← h1, ← hβeq]
      ring
  · intro u hu huG
    have huσ : emb u ∉ σ := fun h => huG (Finset.mem_filter.2 ⟨hu, h⟩)
    by_contra hcon
    push Not at hcon
    refine huσ (hemb u ▸ mem_cone_of_forall_dualSemigroup_nonneg (Δ.fan c).lattice
      ((Δ.fan c).isToricCone hσ).rational fun m hm => ?_)
    rw [hcoord]
    refine hcon (fun i => m (Pi.single i 1)) fun u' hu' => ?_
    change 0 ≤ ∑ i, m (Pi.single i 1) * cast u' i
    rw [← hcoord]
    exact hdual m hm u' hu'

end HodgeAtoms
