module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_pi_profile
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_public.IsPiDependent
public import TauCeti.Algebra.Module.Primitive.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.codefinite.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.circuit_center
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.link_multiplicity.index
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.minimal_singular_face_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cell_extension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_multiplicity.hull_range
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.omitted_face_multiplicity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.profile_of_relation
import TauCeti.Geometry.Convex.Cone.Face.Simplicial
import TauCeti.Geometry.Toric.Algebraic.Ray.Generation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Rational centers for the star subdivisions of `π`-desingularization

The two kinds of centers: a rational vector in the relative interior of a circuit over the ray of
the sum of the generators with negative coefficient in its relation, and a rational vector in the
relative interior of a minimal singular cone over a lattice point of its open parallelepiped
(Abramovich, Matsuki, Rashid, arXiv:math/9803126v2, Notation 5.4 and Definition 5.8).
-/

public section

namespace HodgeAtoms

universe u

open TauCeti.Toric

variable {K : ConeComplex.{u}} {c : K.Cell}

/-- A vector over a lattice point with rational height is a rational multiple of a lattice point. -/
theorem exists_heightLattice_eq_smul (x : K.rays c → ℤ) (q : ℚ) :
    ∃ n : (K.rays c → ℤ) × ℤ, ∃ k : ℕ, k ≠ 0 ∧
      K.heightLattice c n = (k : ℝ) • (K.cellLattice c x, (q : ℝ)) := by
  refine ⟨(q.den • x, q.num), q.den, q.den_ne_zero, Prod.ext ?_ ?_⟩
  · change K.cellLattice c (q.den • x) = (q.den : ℝ) • K.cellLattice c x
    rw [map_nsmul, Nat.cast_smul_eq_nsmul]
  · change ((q.num : ℤ) : ℝ) = (q.den : ℝ) * (q : ℝ)
    have h : (q.den : ℚ) * q = q.num := Rat.den_mul_eq_num q
    exact_mod_cast h.symm

/-- The center of a circuit on the side where its relation is negative. -/
@[blueprint "circuit_center_rational_point"]
theorem exists_circuit_center {ι : Type*} [Fintype ι] {g : ι → (K.rays c → ℝ) × ℝ}
    {n : ι → K.rays c → ℤ} {β r : ι → ℝ} (hg : LinearIndependent ℝ g) (hβ : ∀ k, 0 < β k)
    (hgn : ∀ k, K.cellLattice c (n k) = β k • (g k).1)
    (hr : ∑ k, r k • K.cellLattice c (n k) = 0) (hr0 : ∀ k, r k ≠ 0)
    (hneg : ∃ k, r k < 0) (hpos : ∃ k, 0 < r k) :
    ∃ (v : (K.rays c → ℝ) × ℝ) (x : K.rays c → ℤ) (b e : ℝ) (a : ι → ℝ),
      TauCeti.IsPrimitive x ∧ 0 < b ∧ K.cellLattice c x = b • v.1 ∧ 1 ≤ e ∧
      K.cellLattice c x = ∑ k, (if r k < 0 then e⁻¹ else 0) • K.cellLattice c (n k) ∧
      v = ∑ k, a k • g k ∧ (∀ k, 0 < a k) ∧
      ∃ m : (K.rays c → ℤ) × ℤ, ∃ k : ℕ, k ≠ 0 ∧ K.heightLattice c m = (k : ℝ) • v := by
  classical
  have hi : IsIntegralLattice (K.cellLattice c) := linkMult_isIntegralLattice_cellLattice c
  obtain ⟨k₁, hk₁⟩ := hneg
  obtain ⟨k₂, hk₂⟩ := hpos
  have hrne : r ≠ 0 := fun h => hr0 k₁ (congrFun h k₁)
  -- the sum of the negative generators
  set q : K.rays c → ℤ := ∑ k ∈ Finset.univ.filter (fun k => r k < 0), n k with hq
  have hiq : K.cellLattice c q = ∑ k, (if r k < 0 then (1 : ℝ) else 0) • K.cellLattice c (n k) := by
    rw [hq, map_sum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
  have hq0 : q ≠ 0 := by
    intro h
    rw [h, map_zero] at hiq
    obtain ⟨l, hl⟩ := exists_eq_mul_of_relation hg hβ hgn hr hrne hiq.symm
    have h1 := hl k₁
    have h2 := hl k₂
    rw [ite_eq_left hk₁] at h1
    rw [ite_eq_right hk₂.not_gt] at h2
    rcases mul_eq_zero.1 h2.symm with h3 | h3
    · rw [h3, zero_mul] at h1; exact one_ne_zero h1
    · exact hk₂.ne' h3
  have : Finite K.Ray := (PreConeComplex.isRegular_iff.1 K.isRegular).2.1
  obtain ⟨d, x, hd, hx, hqx⟩ := TauCeti.exists_eq_zsmul_isPrimitive hq0
  have hd' : (0 : ℝ) < d := Int.cast_pos.2 hd
  have hix : K.cellLattice c x = (d : ℝ)⁻¹ • K.cellLattice c q := by
    rw [hqx, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, inv_smul_smul₀ hd'.ne']
  -- the heights of the vectors over the sum
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 < R ∧ ∀ k, |r k| ≤ R :=
    ⟨∑ k, |r k|, lt_of_lt_of_le (abs_pos.2 (hr0 k₁))
      (Finset.single_le_sum (f := fun k => |r k|) (fun k _ => abs_nonneg _) (Finset.mem_univ k₁)),
      fun k => Finset.single_le_sum (f := fun k => |r k|) (fun k _ => abs_nonneg _)
        (Finset.mem_univ k)⟩
  set H : ℝ := ∑ k, r k * β k * (g k).2 with hH
  set h₀ : ℝ := ∑ k, (if r k < 0 then (1 : ℝ) else 0) * β k * (g k).2 with hh₀
  have hHne : H ≠ 0 := height_ne_zero_of_relation hg hβ hgn hr hrne
  obtain ⟨ρ, ε, hε0, hεR, hρ⟩ : ∃ (ρ : ℚ) (ε : ℝ), 0 < ε ∧ ε < R⁻¹ ∧ (ρ : ℝ) = h₀ + ε * H := by
    have hR' : 0 < R⁻¹ := inv_pos.2 hR0
    rcases hHne.lt_or_gt with hneg | hpos
    · obtain ⟨ρ, h1, h2⟩ := exists_rat_btwn (show h₀ + R⁻¹ * H < h₀ by
        linarith [mul_neg_of_pos_of_neg hR' hneg])
      refine ⟨ρ, (ρ - h₀) / H, div_pos_of_neg_of_neg (by linarith) hneg, ?_, by field_simp; ring⟩
      rw [div_lt_iff_of_neg hneg]; linarith
    · obtain ⟨ρ, h1, h2⟩ := exists_rat_btwn (show h₀ < h₀ + R⁻¹ * H by
        linarith [mul_pos hR' hpos])
      refine ⟨ρ, (ρ - h₀) / H, div_pos (by linarith) hpos, ?_, by field_simp; ring⟩
      rw [div_lt_iff₀ hpos]; linarith
  have ha : ∀ k, 0 < ((if r k < 0 then (1 : ℝ) else 0) + ε * r k) * β k := by
    intro k
    refine mul_pos ?_ (hβ k)
    by_cases hk : r k < 0
    · rw [ite_eq_left hk]
      have h1 : ε * |r k| < 1 := by
        calc ε * |r k| ≤ ε * R := mul_le_mul_of_nonneg_left (hR k) hε0.le
          _ < R⁻¹ * R := mul_lt_mul_of_pos_right hεR hR0
          _ = 1 := inv_mul_cancel₀ hR0.ne'
      rw [abs_of_neg hk] at h1
      linarith
    · rw [ite_eq_right hk, zero_add]
      exact mul_pos hε0 (lt_of_le_of_ne (not_lt.1 hk) (hr0 k).symm)
  have hv : ((K.cellLattice c q, (ρ : ℝ)) : (K.rays c → ℝ) × ℝ) =
      ∑ k, (((if r k < 0 then (1 : ℝ) else 0) + ε * r k) * β k) • g k := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
      change K.cellLattice c q = _
      have h1 : ∀ k, ((((if r k < 0 then (1 : ℝ) else 0) + ε * r k) * β k) • g k).1 =
          (if r k < 0 then (1 : ℝ) else 0) • K.cellLattice c (n k) +
            ε • r k • K.cellLattice c (n k) := by
        intro k
        rw [hgn k, Prod.smul_fst]
        module
      simp only [h1, Finset.sum_add_distrib, ← Finset.smul_sum, hr, smul_zero, add_zero, hiq]
    · rw [Prod.snd_sum]
      change (ρ : ℝ) = _
      rw [hρ, hh₀, hH, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Prod.smul_snd, smul_eq_mul]
      ring
  refine ⟨(K.cellLattice c q, (ρ : ℝ)), x, (d : ℝ)⁻¹, d, _, hx, inv_pos.2 hd', hix,
    by exact_mod_cast hd, ?_, hv, ha, exists_heightLattice_eq_smul q ρ⟩
  rw [hix, hiq, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp

namespace ConeComplex.Cobordism

variable {B : K.Cobordism}

/-- On a ray of a cone of a cobordism, the points over lattice points have rational height. -/
theorem exists_rat_height_of_mem_toricRay {τ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)}
    (hτ : τ ∈ (B.fan c).cones) (ρ : ToricRay τ) {n : K.rays c → ℤ} (hn : n ≠ 0) {w : ℝ}
    (hw : (K.cellLattice c n, w) ∈ ρ.toPointedCone) : ∃ q : ℚ, w = q := by
  have hi : IsIntegralLattice (K.heightLattice c) := linkMult_isIntegralLattice_heightLattice c
  have ht := (B.fan c).isToricCone hτ
  let μ := primitiveGenerator hi ht
  have hμ : ∀ j : ToricRay τ, K.heightLattice c (μ j) ∈ j.toPointedCone ∧
      K.heightLattice c (μ j) ≠ 0 := fun j => ⟨primitiveGenerator_mem hi ht j, fun h =>
    (primitiveGenerator_isPrimitive hi ht j).ne_zero (hi.injective (h.trans (map_zero _).symm))⟩
  rw [toricRay_toPointedCone_eq_hull_rayGen ht.salient ρ hμ] at hw
  obtain ⟨t, -, ht⟩ := PointedCone.mem_hull_singleton.1 hw
  obtain ⟨r, hr⟩ : ∃ r, n r ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hn (funext hcon)
  have h1 : t * ((μ ρ).1 r : ℝ) = (n r : ℝ) := congrFun (congrArg Prod.fst ht) r
  have h2 : t * ((μ ρ).2 : ℝ) = w := congrArg Prod.snd ht
  have h3 : ((μ ρ).1 r : ℝ) ≠ 0 := by
    intro h
    rw [h, mul_zero] at h1
    exact hr (Int.cast_eq_zero.1 h1.symm)
  refine ⟨(n r : ℚ) / ((μ ρ).1 r : ℚ) * ((μ ρ).2 : ℚ), ?_⟩
  push_cast
  rw [← h2, ← h1, mul_div_cancel_right₀ _ h3]

/-- A rational center in a minimal singular independent cone, over a primitive lattice point of its
open parallelepiped. -/
theorem exists_singular_center {τ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)}
    (hτ : τ ∈ (B.fan c).cones) (hind : ¬ IsPiDependent τ)
    (hmult : 1 < piMultiplicity (K.cellLattice c) τ)
    (hmin : ∀ σ : PointedCone ℝ ((K.rays c → ℝ) × ℝ), σ.IsFaceOf τ → σ ≠ τ →
      ¬ 1 < piMultiplicity (K.cellLattice c) σ) :
    ∃ (m : ℕ) (g : Fin m → (K.rays c → ℝ) × ℝ) (n : Fin m → K.rays c → ℤ) (β a : Fin m → ℝ)
      (x : K.rays c → ℤ) (v : (K.rays c → ℝ) × ℝ),
      LinearIndependent ℝ g ∧ τ = PointedCone.hull ℝ (Set.range g) ∧
      (∀ k, TauCeti.IsPrimitive (n k)) ∧ (∀ k, 0 < β k) ∧
      (∀ k, K.cellLattice c (n k) = β k • (g k).1) ∧ TauCeti.IsPrimitive x ∧
      K.cellLattice c x = v.1 ∧ K.cellLattice c x = ∑ k, a k • K.cellLattice c (n k) ∧
      (∀ k, 0 < a k) ∧ (∀ k, a k < 1) ∧ v = ∑ k, (a k * β k) • g k ∧ v ≠ 0 ∧
      ∃ m : (K.rays c → ℤ) × ℤ, ∃ k : ℕ, k ≠ 0 ∧ K.heightLattice c m = (k : ℝ) • v := by
  classical
  have hi : IsIntegralLattice (K.cellLattice c) := linkMult_isIntegralLattice_cellLattice c
  have ht := (B.fan c).isToricCone hτ
  have hs := B.isSimplicial c τ hτ
  obtain ⟨p, hp⟩ := minimal_singular_face_point B c hτ hτ (PointedCone.IsFaceOf.refl τ) hind hmult
    hmult hmin
  rw [parallelepipedPoints_def] at hp
  let := ToricRay.finite_of_fg ht.fg
  let := Fintype.ofFinite (ToricRay τ)
  obtain ⟨n, s, hn, hs01, hps⟩ := hp
  choose hnprim w hw using hn
  let g : ToricRay τ → (K.rays c → ℝ) × ℝ := fun j => (K.cellLattice c (n j), w j)
  have hgen : ∀ j, g j ∈ j.toPointedCone ∧ g j ≠ 0 := fun j => ⟨hw j, fun h =>
    (hnprim j).ne_zero (hi.injective ((congrArg Prod.fst h).trans (map_zero _).symm))⟩
  have hg : LinearIndependent ℝ g := linearIndependent_rayGen_of_isSimplicial hs ht.salient hgen
  have hτg : τ = PointedCone.hull ℝ (Set.range g) :=
    hull_range_rayGen_of_isSimplicial hs ht.salient hgen
  have hgn : ∀ k, K.cellLattice c (n k) = (1 : ℝ) • (g k).1 := fun k => (one_smul ℝ _).symm
  have hli : LinearIndependent ℝ fun k => K.cellLattice c (n k) := by
    by_contra hcon
    rw [Fintype.linearIndependent_iff] at hcon
    push Not at hcon
    obtain ⟨t, ht0, k, hk⟩ := hcon
    have h := isPiDependent_omit_of_relation hg (fun _ => one_pos) hgn ht0
      (fun h => hk (congrFun h k)) (S := Set.univ) fun _ _ => Set.mem_univ _
    rw [Set.image_univ, ← hτg] at h
    exact hind h
  -- the lattice point is a multiple of a primitive one
  have hne : Nonempty (ToricRay τ) := by
    by_contra hcon
    rw [not_nonempty_iff] at hcon
    have h1 : piMultiplicity (K.cellLattice c) τ = 1 := by
      rw [hτg, piMultiplicity_hull_range hli (fun _ => one_pos) hgn, coneMultiplicity_hull_range hi
        hnprim hli]
      refine AddSubgroup.relIndex_eq_one.2 fun y hy => ?_
      have h1 : K.cellLattice c y ∈
          Submodule.span ℝ (Set.range fun k => K.cellLattice c (n k)) := hy
      rw [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at h1
      rw [hi.injective (h1.trans (map_zero _).symm)]
      exact zero_mem _
    exact hmult.ne' h1
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, map_zero] at hps
    exact (hs01 hne.some).1.ne' (Fintype.linearIndependent_iff.1 hli s hps.symm hne.some)
  have : Finite K.Ray := (PreConeComplex.isRegular_iff.1 K.isRegular).2.1
  obtain ⟨d, x, hd, hx, hpx⟩ := TauCeti.exists_eq_zsmul_isPrimitive hp0
  have hd' : (0 : ℝ) < d := Int.cast_pos.2 hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set a : ToricRay τ → ℝ := fun k => (d : ℝ)⁻¹ * s k with ha
  have ha0 : ∀ k, 0 < a k := fun k => mul_pos (inv_pos.2 hd') (hs01 k).1
  have ha1 : ∀ k, a k < 1 := fun k =>
    lt_of_le_of_lt (mul_le_of_le_one_left (hs01 k).1.le (inv_le_one_of_one_le₀ hd1)) (hs01 k).2
  have hxa : K.cellLattice c x = ∑ k, a k • K.cellLattice c (n k) := by
    simp only [ha, mul_smul, ← Finset.smul_sum]
    rw [← hps, hpx, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, inv_smul_smul₀ hd'.ne']
  -- the coefficients and the height are rational
  have hrat : ∀ k, ∃ q : ℚ, a k = q := by
    intro k
    have h1 := coneMultiplicity_hull_range_update hi hnprim hli k hx hxa (ha0 k).ne'
    have h2 : (0 : ℝ) < coneMultiplicity (K.cellLattice c)
        (PointedCone.hull ℝ (Set.range fun k => K.cellLattice c (n k))) :=
      Nat.cast_pos.2 (coneMultiplicity_hull_range_pos hi hnprim hli)
    rw [abs_of_pos (ha0 k)] at h1
    refine ⟨(coneMultiplicity (K.cellLattice c) (PointedCone.hull ℝ
      (Set.range fun j => K.cellLattice c (Function.update n k x j))) : ℚ) /
        (coneMultiplicity (K.cellLattice c)
          (PointedCone.hull ℝ (Set.range fun k => K.cellLattice c (n k))) : ℚ), ?_⟩
    push_cast
    rw [h1, mul_div_cancel_right₀ _ h2.ne']
  choose qa hqa using hrat
  choose qw hqw using fun k => exists_rat_height_of_mem_toricRay hτ k (hnprim k).ne_zero (hw k)
  have hv : ((K.cellLattice c x, ((∑ k, qa k * qw k : ℚ) : ℝ)) : (K.rays c → ℝ) × ℝ) =
      ∑ k, (a k * 1) • g k := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
      exact hxa.trans (Finset.sum_congr rfl fun k _ => by rw [mul_one]; rfl)
    · rw [Prod.snd_sum]
      change ((∑ k, qa k * qw k : ℚ) : ℝ) = _
      push_cast
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← hqa, ← hqw, mul_one]
      rfl
  let e := (Fintype.equivFin (ToricRay τ)).symm
  refine ⟨Fintype.card (ToricRay τ), g ∘ e, n ∘ e, fun _ => 1, a ∘ e, x, _,
    hg.comp _ e.injective, ?_, fun k => hnprim _, fun _ => one_pos, fun k => hgn _, hx, rfl, ?_,
    fun k => ha0 _, fun k => ha1 _, hv.trans ?_, ?_, exists_heightLattice_eq_smul x _⟩
  · rw [e.surjective.range_comp]; exact hτg
  · rw [hxa]
    exact (Equiv.sum_comp e fun k => a k • K.cellLattice c (n k)).symm
  · exact (Equiv.sum_comp e fun k => (a k * 1) • g k).symm
  · intro h
    exact hx.ne_zero (hi.injective ((congrArg Prod.fst h).trans (map_zero _).symm))

end ConeComplex.Cobordism

end HodgeAtoms
