module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_multiplicity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_pi_profile
public import TauCeti.Geometry.Toric.Algebraic.Lattice.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_pi_profile.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_multiplicity.hull_range
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_multiplicity.index_exchange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.exists_unique_pi_circuit

/-!
# Multiplicities of the faces omitting one generator

Let `g` be a finite independent family in `E × ℝ` whose projections are positive multiples of
primitive lattice vectors `n k`, with a nontrivial relation `∑ rₖ nₖ = 0`. The face spanned by
all generators but `g j` has π-multiplicity `C |r_j|` for one constant `C > 0` (it is π-dependent
when `r_j = 0`). If `g t` is replaced by a vector over a primitive `x = ∑ aₖ nₖ`, the new relation
has coefficients `aₖ r_t - a_t rₖ` (and `r_t` at `t`), and the same constant `C` works
(Abramovich, Matsuki, Rashid, proofs of Propositions 5.5 and 5.9).
-/

public section

namespace HodgeAtoms

open TauCeti.Toric

variable {N E ι : Type*} [AddCommGroup N] [AddCommGroup E] [Module ℝ E] [Fintype ι]
  {i : N →+ E} {n : ι → N} {g : ι → E × ℝ} {β r : ι → ℝ}

/-- A relation among the projections lifts to a multiple of the vertical vector. -/
theorem sum_smul_generators_of_relation (hgn : ∀ k, i (n k) = β k • (g k).1) {c : ι → ℝ}
    (hc : ∑ k, c k • i (n k) = 0) :
    ∑ k, (c k * β k) • g k = (0, ∑ k, c k * β k * (g k).2) := by
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum, ← hc]
    exact Finset.sum_congr rfl fun k _ => by rw [Prod.smul_fst, hgn k, smul_smul]
  · rw [Prod.snd_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [Prod.smul_snd, smul_eq_mul]

/-- The height of the lift of a nontrivial relation is not zero. -/
theorem height_ne_zero_of_relation (hg : LinearIndependent ℝ g) (hβ : ∀ k, 0 < β k)
    (hgn : ∀ k, i (n k) = β k • (g k).1) (hr : ∑ k, r k • i (n k) = 0) (hr0 : r ≠ 0) :
    ∑ k, r k * β k * (g k).2 ≠ 0 := by
  intro h
  have h1 := sum_smul_generators_of_relation hgn hr
  rw [h] at h1
  refine hr0 (funext fun k => ?_)
  exact (mul_eq_zero.1 (Fintype.linearIndependent_iff.1 hg _ h1 k)).resolve_right (hβ k).ne'

/-- The projections of an independent family in `E × ℝ` satisfy at most one relation, up to a
scalar. -/
theorem exists_eq_mul_of_relation (hg : LinearIndependent ℝ g) (hβ : ∀ k, 0 < β k)
    (hgn : ∀ k, i (n k) = β k • (g k).1) (hr : ∑ k, r k • i (n k) = 0) (hr0 : r ≠ 0)
    {c : ι → ℝ} (hc : ∑ k, c k • i (n k) = 0) : ∃ l : ℝ, ∀ k, c k = l * r k := by
  have hA := height_ne_zero_of_relation hg hβ hgn hr hr0
  refine ⟨(∑ k, c k * β k * (g k).2) / ∑ k, r k * β k * (g k).2, fun k => ?_⟩
  set l := (∑ k, c k * β k * (g k).2) / ∑ k, r k * β k * (g k).2 with hl
  have h : ∑ k, (c k * β k - l * (r k * β k)) • g k = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, mul_smul l, ← Finset.smul_sum]
    rw [sum_smul_generators_of_relation hgn hc, sum_smul_generators_of_relation hgn hr]
    refine Prod.ext (by simp) ?_
    simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul, Prod.snd_zero]
    rw [hl, div_mul_cancel₀ _ hA, sub_self]
  have hk := Fintype.linearIndependent_iff.1 hg _ h k
  have : (c k - l * r k) * β k = 0 := by rw [← hk]; ring
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (hβ k).ne')

/-- Omitting a generator with nonzero coefficient leaves an independent family of projections. -/
theorem linearIndependent_omit_of_relation (hg : LinearIndependent ℝ g) (hβ : ∀ k, 0 < β k)
    (hgn : ∀ k, i (n k) = β k • (g k).1) (hr : ∑ k, r k • i (n k) = 0) {j : ι} (hj : r j ≠ 0) :
    LinearIndependent ℝ fun k : {k // k ≠ j} => i (n k) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let d : ι → ℝ := fun k => if h : k ≠ j then c ⟨k, h⟩ else 0
  have hdj : d j = 0 := by simp [d]
  have hd : ∑ k, d k • i (n k) = 0 := by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ j, hdj, zero_smul, zero_add, ← hc]
    exact Finset.sum_congr rfl fun k _ => by simp [d, k.2]
  obtain ⟨l, hl⟩ := exists_eq_mul_of_relation hg hβ hgn hr (fun h => hj (congrFun h j)) hd
  have hl0 : l = 0 := by
    have h := hl j
    rw [hdj] at h
    exact (mul_eq_zero.1 h.symm).resolve_right hj
  intro k
  have h := hl k.1
  simpa [d, k.2, hl0] using h

/-- Omitting a generator with coefficient zero leaves a π-dependent cone. -/
theorem isPiDependent_omit_of_relation (hg : LinearIndependent ℝ g) (hβ : ∀ k, 0 < β k)
    (hgn : ∀ k, i (n k) = β k • (g k).1) (hr : ∑ k, r k • i (n k) = 0) (hr0 : r ≠ 0) {S : Set ι}
    (hS : ∀ k, r k ≠ 0 → k ∈ S) : IsPiDependent (PointedCone.hull ℝ (g '' S)) := by
  rw [isPiDependent_iff_mem_span]
  have hA := height_ne_zero_of_relation hg hβ hgn hr hr0
  have hmem : ∑ k, (r k * β k) • g k ∈
      Submodule.span ℝ ((PointedCone.hull ℝ (g '' S) : PointedCone ℝ (E × ℝ)) : Set (E × ℝ)) := by
    refine Submodule.sum_mem _ fun k _ => ?_
    by_cases hk : r k = 0
    · simp [hk]
    · exact Submodule.smul_mem _ _
        (Submodule.subset_span (PointedCone.subset_hull ⟨k, hS k hk, rfl⟩))
  rw [sum_smul_generators_of_relation hgn hr] at hmem
  have h := Submodule.smul_mem _ (∑ k, r k * β k * (g k).2)⁻¹ hmem
  simpa [inv_mul_cancel₀ hA] using h

/-- The π-multiplicity of the face omitting a generator with nonzero coefficient, on the
projected primitive generators. -/
theorem piMultiplicity_omit_eq_coneMultiplicity (hg : LinearIndependent ℝ g) (hβ : ∀ k, 0 < β k)
    (hgn : ∀ k, i (n k) = β k • (g k).1) (hr : ∑ k, r k • i (n k) = 0) {j : ι} (hj : r j ≠ 0) :
    piMultiplicity i (PointedCone.hull ℝ (g '' {k | k ≠ j})) =
      coneMultiplicity i (PointedCone.hull ℝ (Set.range fun k : {k // k ≠ j} => i (n k))) := by
  classical
  rw [Set.image_eq_range]
  exact piMultiplicity_hull_range (n := fun k : {k // k ≠ j} => n k)
    (linearIndependent_omit_of_relation hg hβ hgn hr hj) (β := fun k => β k) (fun k => hβ k)
    fun k => hgn k

/-- A generator with nonzero coefficient is a combination of the others. -/
theorem eq_sum_omit_of_relation [DecidableEq ι] (hr : ∑ k, r k • i (n k) = 0) {j : ι} (hj : r j ≠ 0) :
    i (n j) = ∑ k : {k // k ≠ j}, (-(r k / r j)) • i (n k) := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ j] at hr
  have h : i (n j) = (r j)⁻¹ • (r j • i (n j)) := (inv_smul_smul₀ hj _).symm
  rw [h, eq_neg_of_add_eq_zero_left hr, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [smul_smul, neg_smul, div_eq_inv_mul]

/-- The faces omitting one generator have π-multiplicities proportional to the absolute values of
the coefficients of the relation. -/
@[blueprint "omitted_face_multiplicity"]
theorem exists_piMultiplicity_omit_eq (hi : IsIntegralLattice i) (hg : LinearIndependent ℝ g)
    (hn : ∀ k, TauCeti.IsPrimitive (n k)) (hβ : ∀ k, 0 < β k)
    (hgn : ∀ k, i (n k) = β k • (g k).1) (hr : ∑ k, r k • i (n k) = 0) (hr0 : r ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ j,
      (piMultiplicity i (PointedCone.hull ℝ (g '' {k | k ≠ j})) : ℝ) = C * |r j| := by
  classical
  obtain ⟨p, hp⟩ := Function.ne_iff.1 hr0
  have hp : r p ≠ 0 := hp
  have hlip := linearIndependent_omit_of_relation hg hβ hgn hr hp
  have hpos := coneMultiplicity_hull_range_pos (n := fun k : {k // k ≠ p} => n k) hi
    (fun k => hn k) hlip
  set m := coneMultiplicity i
    (PointedCone.hull ℝ (Set.range fun k : {k // k ≠ p} => i (n k))) with hm
  refine ⟨m / |r p|, div_pos (Nat.cast_pos.2 hpos) (abs_pos.2 hp), fun j => ?_⟩
  by_cases hj : r j = 0
  · rw [piMultiplicity_of_isPiDependent (isPiDependent_omit_of_relation hg hβ hgn hr hr0
      (S := {k | k ≠ j}) fun k hk (hkj : k = j) => hk (by rw [hkj, hj])), hj]
    simp
  rw [piMultiplicity_omit_eq_coneMultiplicity hg hβ hgn hr hj]
  by_cases hjp : j = p
  · subst hjp
    exact (div_mul_cancel₀ (m : ℝ) (abs_ne_zero.2 hp)).symm
  have hex := coneMultiplicity_hull_range_update (n := fun k : {k // k ≠ p} => n k) hi
    (fun k => hn k) hlip ⟨j, hjp⟩ (hn p) (eq_sum_omit_of_relation hr hp)
    (neg_ne_zero.2 (div_ne_zero hj hp))
  have hrange : (Set.range fun k : {k // k ≠ p} =>
      i (Function.update (fun k : {k // k ≠ p} => n k) ⟨j, hjp⟩ (n p) k)) =
      Set.range fun k : {k // k ≠ j} => i (n k) := by
    ext y
    constructor
    · rintro ⟨k, rfl⟩
      by_cases hk : k = ⟨j, hjp⟩
      · subst hk
        exact ⟨⟨p, Ne.symm hjp⟩, by simp⟩
      · exact ⟨⟨k, fun h => hk (Subtype.ext h)⟩, by simp [Function.update_of_ne hk]⟩
    · rintro ⟨⟨k, hk⟩, rfl⟩
      by_cases hkp : k = p
      · subst hkp
        exact ⟨⟨j, hjp⟩, by simp⟩
      · exact ⟨⟨k, hkp⟩, by
          change i (Function.update (fun k : {k // k ≠ p} => n k) ⟨j, hjp⟩ (n p) ⟨k, hkp⟩) = i (n k)
          rw [Function.update_of_ne fun h => hk (congrArg Subtype.val h)]⟩
  rw [hrange, ← hm] at hex
  rw [hex, abs_neg, abs_div]
  ring

/-- Replacing the generator `g t` by a vector `v` over a primitive `x = ∑ aₖ nₖ` with `a t ≠ 0`
gives a family with the relation of coefficients `aₖ r_t - a_t rₖ`, and `-r_t` at `t`. -/
theorem relation_update [DecidableEq ι] (hn : ∀ k, TauCeti.IsPrimitive (n k)) (hβ : ∀ k, 0 < β k)
    (hgn : ∀ k, i (n k) = β k • (g k).1) (hr : ∑ k, r k • i (n k) = 0) (hr0 : r ≠ 0)
    {t : ι} {v : E × ℝ} {x : N} {b : ℝ} {a : ι → ℝ} (hx : TauCeti.IsPrimitive x) (hb : 0 < b)
    (hxv : i x = b • v.1) (hxa : i x = ∑ k, a k • i (n k)) (hat : a t ≠ 0) {r' : ι → ℝ}
    (hr't : r' t = -r t) (hr'ne : ∀ k, k ≠ t → r' k = a k * r t - a t * r k) :
    (∀ k, TauCeti.IsPrimitive (Function.update n t x k)) ∧
      (∀ k, 0 < Function.update β t b k) ∧
      (∀ k, i (Function.update n t x k) =
        Function.update β t b k • (Function.update g t v k).1) ∧
      ∑ k, r' k • i (Function.update n t x k) = 0 ∧ r' ≠ 0 := by
  have hn' : ∀ k, TauCeti.IsPrimitive (Function.update n t x k) := fun k => by
    by_cases hk : k = t
    · subst hk; simpa using hx
    · simpa [Function.update_of_ne hk] using hn k
  have hβ' : ∀ k, 0 < Function.update β t b k := fun k => by
    by_cases hk : k = t
    · subst hk; simpa using hb
    · simpa [Function.update_of_ne hk] using hβ k
  have hgn' : ∀ k, i (Function.update n t x k) =
      Function.update β t b k • (Function.update g t v k).1 := fun k => by
    by_cases hk : k = t
    · subst hk; simpa using hxv
    · simpa [Function.update_of_ne hk] using hgn k
  have hrel : ∑ k, r' k • i (Function.update n t x k) = 0 := by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ t] at hr hxa ⊢
    have h1 : ∑ k : {k // k ≠ t}, r' k • i (Function.update n t x k) =
        r t • (∑ k : {k // k ≠ t}, a k • i (n k)) -
          a t • ∑ k : {k // k ≠ t}, r k • i (n k) := by
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Function.update_of_ne k.2, hr'ne k k.2, sub_smul, smul_smul, smul_smul, mul_comm (r t)]
    rw [h1, Function.update_self, hr't, eq_sub_of_add_eq' hxa.symm,
      eq_neg_of_add_eq_zero_right hr, smul_sub, smul_neg, smul_smul, smul_smul, neg_smul,
      mul_comm (a t)]
    abel
  have hr'0 : r' ≠ 0 := by
    intro h
    by_cases ht : r t = 0
    · obtain ⟨k, hk⟩ := Function.ne_iff.1 hr0
      have hkt : k ≠ t := fun h' => hk (h' ▸ ht)
      have h1 := congrFun h k
      rw [hr'ne k hkt, ht, mul_zero, zero_sub] at h1
      exact (mul_ne_zero hat hk) (neg_eq_zero.1 h1)
    · exact ht (neg_eq_zero.1 (hr't ▸ congrFun h t))
  exact ⟨hn', hβ', hgn', hrel, hr'0⟩

/-- Replacing the generator `g t` by a vector `v` over a primitive `x = ∑ aₖ nₖ` keeps the
constant: the face omitting `j` has π-multiplicity `C |aⱼ r_t - a_t rⱼ|`, and `C |r_t|` for the
face omitting the new generator. -/
theorem piMultiplicity_omit_update_eq [DecidableEq ι] (hi : IsIntegralLattice i)
    (hg : LinearIndependent ℝ g) (hn : ∀ k, TauCeti.IsPrimitive (n k)) (hβ : ∀ k, 0 < β k)
    (hgn : ∀ k, i (n k) = β k • (g k).1) (hr : ∑ k, r k • i (n k) = 0) (hr0 : r ≠ 0) {C : ℝ}
    (hC : ∀ j, (piMultiplicity i (PointedCone.hull ℝ (g '' {k | k ≠ j})) : ℝ) = C * |r j|)
    {t : ι} {v : E × ℝ} {x : N} {b : ℝ} {a : ι → ℝ} (hx : TauCeti.IsPrimitive x) (hb : 0 < b)
    (hxv : i x = b • v.1) (hxa : i x = ∑ k, a k • i (n k)) (hat : a t ≠ 0)
    (hgv : LinearIndependent ℝ (Function.update g t v)) (j : ι) :
    (piMultiplicity i (PointedCone.hull ℝ (Function.update g t v '' {k | k ≠ j})) : ℝ) =
      C * |if j = t then r t else a j * r t - a t * r j| := by
  set r' : ι → ℝ := fun k => if k = t then -r t else a k * r t - a t * r k with hr'def
  have hr't : r' t = -r t := by simp [r']
  have hr'ne : ∀ k, k ≠ t → r' k = a k * r t - a t * r k := fun k hk => by simp [r', hk]
  obtain ⟨hn', hβ', hgn', hrel, hr'0⟩ :=
    relation_update hn hβ hgn hr hr0 hx hb hxv hxa hat hr't hr'ne
  obtain ⟨C', hC'0, hC'⟩ := exists_piMultiplicity_omit_eq hi hgv hn' hβ' hgn' hrel hr'0
  have hCC : C' = C := by
    by_cases ht : r t = 0
    · obtain ⟨k, hk⟩ := Function.ne_iff.1 hr0
      have hk : r k ≠ 0 := hk
      have hkt : k ≠ t := fun h' => hk (h' ▸ ht)
      have hr'k : r' k = -(a t * r k) := by rw [hr'ne k hkt, ht]; ring
      have hr'k0 : r' k ≠ 0 := by rw [hr'k]; exact neg_ne_zero.2 (mul_ne_zero hat hk)
      have h1 := hC' k
      rw [piMultiplicity_omit_eq_coneMultiplicity hgv hβ' hgn' hrel hr'k0] at h1
      have h2 := hC k
      rw [piMultiplicity_omit_eq_coneMultiplicity hg hβ hgn hr hk] at h2
      have hxk : i x = ∑ l : {l // l ≠ k}, (a l - a k * (r l / r k)) • i (n l) := by
        rw [hxa, Fintype.sum_eq_add_sum_subtype_ne _ k, eq_sum_omit_of_relation hr hk,
          Finset.smul_sum]
        refine Finset.sum_add_distrib.symm.trans ?_
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [smul_smul, ← add_smul]
        congr 1
        ring
      have hco : a t - a k * (r t / r k) = a t := by rw [ht]; ring
      have hex := coneMultiplicity_hull_range_update (n := fun l : {l // l ≠ k} => n l) hi
        (fun l => hn l) (linearIndependent_omit_of_relation hg hβ hgn hr hk)
        ⟨t, Ne.symm hkt⟩ hx hxk (by simpa [hco] using hat)
      have hfam : (fun l : {l // l ≠ k} =>
          i (Function.update (fun l : {l // l ≠ k} => n l) ⟨t, Ne.symm hkt⟩ x l)) =
          fun l : {l // l ≠ k} => i (Function.update n t x l) := by
        funext l
        by_cases hl : l = ⟨t, Ne.symm hkt⟩
        · subst hl; simp
        · rw [Function.update_of_ne hl, Function.update_of_ne fun h => hl (Subtype.ext h)]
      rw [hfam, h1, h2] at hex
      simp only [hco] at hex
      rw [hr'k, abs_neg, abs_mul] at hex
      have hne : |a t| * |r k| ≠ 0 := mul_ne_zero (abs_ne_zero.2 hat) (abs_ne_zero.2 hk)
      exact mul_right_cancel₀ hne (hex.trans (by ring))
    · have himg : Function.update g t v '' {k | k ≠ t} = g '' {k | k ≠ t} :=
        Set.image_congr fun k hk => Function.update_of_ne hk _ _
      have h1 := hC' t
      rw [himg, hC t, hr't, abs_neg] at h1
      exact (mul_right_cancel₀ (abs_ne_zero.2 ht) h1).symm
  rw [hC' j, hCC]
  by_cases hj : j = t
  · subst hj; rw [hr't, abs_neg, ite_eq_left rfl]
  · rw [hr'ne j hj, ite_eq_right hj]

end HodgeAtoms
