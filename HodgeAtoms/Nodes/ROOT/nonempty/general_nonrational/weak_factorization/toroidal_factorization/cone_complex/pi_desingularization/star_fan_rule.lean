module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_pi_profile
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.one_sided
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.rational_star_subdivision
public import TauCeti.Geometry.Toric.Algebraic.Lattice.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_multiplicity.hull_range
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.omitted_face_multiplicity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.profile_of_relation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.star_piece_rule
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.circuit_center
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.rational_star_subdivision.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.rational_star_subdivision.maximal_cone
import TauCeti.Geometry.Convex.Cone.Face.Simplicial
import Mathlib.Tactic.Linarith

/-!
# A star subdivision of a fan and the profiles of the pieces of a cone

Let a fan contain the simplicial cone `η`, and star subdivide it at a vector `v` in the relative
interior of a cone `τ`. The pieces of `η` are the maximal cones of the new fan inside `η`. For the
two kinds of centers used in `π`-desingularization (the center of the circuit of `η` on a suitable
side, and a point over a lattice point of the half-open parallelepiped of `τ`), every piece has at
most the profile of `η`, and at most one piece reaches it (Abramovich, Matsuki, Rashid,
arXiv:math/9803126v2, Propositions 5.5 and 5.9).
-/

public section

namespace HodgeAtoms

open TauCeti.Toric

section Pieces

variable {N V ι : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] [Fintype ι]
  {i : N →+ V} {Φ Φ' : Fan i} {η τ : PointedCone ℝ V} {v : V} {g : ι → V}

/-- A cone that does not contain the center of a star subdivision is its only piece. -/
theorem piece_eq_self_of_not_le (hη : η ∈ Φ.cones) (hv0 : v ≠ 0)
    (hsub : IsFanRationalStarSubdivision Φ Φ' τ v) (h : ¬ τ ≤ η) {δ : PointedCone ℝ V}
    (hδ : Maximal (fun γ => γ ∈ Φ'.cones ∧ γ ≤ η) δ) : δ = η := by
  obtain ⟨-, -, -, -, -, hcones⟩ := isFanRationalStarSubdivision_iff.1 hsub
  have hmem : η ∈ Φ'.cones := by
    rw [hcones hv0]
    exact Or.inl ⟨hη, h⟩
  exact le_antisymm hδ.1.2 (hδ.2 ⟨hmem, le_rfl⟩ hδ.1.2)

/-- A face of a simplicial cone inside the piece that replaces the generator `g t` by `v` does not
contain `g t`, when `v` has a positive coefficient at another generator. -/
theorem le_omit_of_le_update [DecidableEq ι] (hg : LinearIndependent ℝ g) {a : ι → ℝ}
    (hva : v = ∑ k, a k • g k) (ha : ∀ k, 0 ≤ a k) {t : ι} (ht : ∃ k, k ≠ t ∧ a k ≠ 0)
    {F : PointedCone ℝ V} (hF : F.IsFaceOf (PointedCone.hull ℝ (Set.range g)))
    (hle : F ≤ PointedCone.hull ℝ (Set.range (Function.update g t v))) :
    g t ∉ F ∧ F ≤ PointedCone.hull ℝ (g '' {k | k ≠ t}) := by
  have hFeq : F = PointedCone.hull ℝ (g '' {j | g j ∈ F}) :=
    PointedCone.Face.eq_hull_image ⟨F, hF⟩ rfl
  have key : g t ∉ F := by
    intro htF
    have h1 := hle htF
    rw [← Set.image_univ] at h1
    obtain ⟨c, -, hc, hsum⟩ := PointedCone.mem_hull_image_iff_sum.1 h1
    have h2 : ∑ k, c k • Function.update g t v k =
        ∑ k, (c t * a k + if k = t then 0 else c k) • g k := by
      simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, ← hva]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t), Function.update_self,
        ← Finset.add_sum_erase _ (fun k => (if k = t then (0 : ℝ) else c k) • g k)
          (Finset.mem_univ t)]
      simp only [ite_true, zero_smul, zero_add]
      refine congrArg _ (Finset.sum_congr rfl fun k hk => ?_)
      have hkt := Finset.ne_of_mem_erase hk
      rw [Function.update_of_ne hkt, ite_eq_right hkt]
    have h3 : ∑ k, (c t * a k + (if k = t then 0 else c k) - if k = t then 1 else 0) • g k = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [← h2, hsum]
      simp
    have h4 := Fintype.linearIndependent_iff.1 hg _ h3
    have h5 := h4 t
    simp only [ite_true, add_zero] at h5
    obtain ⟨k, hkt, hak⟩ := ht
    have h6 := h4 k
    simp only [hkt, ite_false, sub_zero] at h6
    have h7 : c t ≠ 0 := by
      intro h; rw [h] at h5; norm_num at h5
    have h8 : 0 < c t * a k :=
      mul_pos (lt_of_le_of_ne (hc t) h7.symm) (lt_of_le_of_ne (ha k) hak.symm)
    linarith [hc k]
  refine ⟨key, ?_⟩
  rw [hFeq]
  refine Submodule.span_mono (Set.image_mono fun k hk => ?_)
  rintro rfl
  exact key hk

end Pieces

variable {N M E ι : Type*} [AddCommGroup N] [AddCommGroup M] [AddCommGroup E] [Module ℝ E]
  [Fintype ι] {i : N →+ E} {p : M →+ E × ℝ} {Φ Φ' : Fan p} {η τ : PointedCone ℝ (E × ℝ)}
  {n : ι → N} {g : ι → E × ℝ} {β r : ι → ℝ} {v : E × ℝ} {x : N} {b : ℝ}

/-- The star at the center of the circuit of `η`: every piece has at most the profile of `η`; at
most one reaches it, and it has an independent face of the largest multiplicity on one side which
contains all faces of `η` in the piece. -/
@[blueprint "circuit_center_star_pieces"]
theorem conePiProfile_center_star_pieces (hi : IsIntegralLattice i)
    (hg : LinearIndependent ℝ g) (hηg : η = PointedCone.hull ℝ (Set.range g))
    (hn : ∀ k, TauCeti.IsPrimitive (n k)) (hβ : ∀ k, 0 < β k)
    (hgn : ∀ k, i (n k) = β k • (g k).1) (hr : ∑ k, r k • i (n k) = 0) (hr0 : r ≠ 0)
    {R : ℝ} (hR : ∀ k, |r k| ≤ R) (hRe : ∃ k, |r k| = R)
    (hside : (∀ k, r k ≠ R) ∨
      (∃ k, r k = -R) ∧ (∃ k, r k = R) ∧ ∀ t, ∃ k, k ≠ t ∧ 0 < r k)
    {e : ℝ} (hx : TauCeti.IsPrimitive x) (hb : 0 < b) (hxv : i x = b • v.1) (he : 1 ≤ e)
    (hxa : i x = ∑ k, (if r k < 0 then e⁻¹ else 0) • i (n k))
    (hη : η ∈ Φ.cones) (hτ : τ.IsFaceOf η) (hτr : ∀ k, g k ∈ τ ↔ r k ≠ 0) (hv0 : v ≠ 0)
    (hsub : IsFanRationalStarSubdivision Φ Φ' τ v)
    (hs : η.IsSimplicial) (hs' : ∀ δ ∈ Φ'.cones, δ.IsSimplicial) :
    η ∉ Φ'.cones ∧
    (∀ δ (hδ : Maximal (fun γ => γ ∈ Φ'.cones ∧ γ ≤ η) δ),
      conePiProfile i δ (hs' δ hδ.1.1) ≤ conePiProfile i η hs ∧
      (conePiProfile i δ (hs' δ hδ.1.1) = conePiProfile i η hs →
        ∃ F : PointedCone ℝ (E × ℝ), F.IsFaceOf η ∧ F ≤ δ ∧ ¬ IsPiDependent F ∧
          piMultiplicity i F = piTopMultiplicity i δ ∧ IsOneSided δ F ∧
          ∀ G : PointedCone ℝ (E × ℝ), G.IsFaceOf η → G ≤ δ → G ≤ F)) ∧
    ∀ δ (hδ : Maximal (fun γ => γ ∈ Φ'.cones ∧ γ ≤ η) δ),
      ∀ δ' (hδ' : Maximal (fun γ => γ ∈ Φ'.cones ∧ γ ≤ η) δ'),
      conePiProfile i δ (hs' δ hδ.1.1) = conePiProfile i η hs →
      conePiProfile i δ' (hs' δ' hδ'.1.1) = conePiProfile i η hs → δ = δ' := by
  classical
  obtain ⟨-, hvτ, hvrel, -, -, -⟩ := isFanRationalStarSubdivision_iff.1 hsub
  obtain ⟨a, hva, hapos, ha0⟩ := exists_pos_coeff_of_mem_relInt hg hηg hτ hvτ hvrel
  have hann : ∀ k, 0 ≤ a k := fun k => by
    by_cases hk : g k ∈ τ
    · exact (hapos k hk).le
    · exact (ha0 k hk).ge
  -- the relation has a nonzero coefficient away from any given place
  have hother : ∀ t, ∃ k, k ≠ t ∧ a k ≠ 0 := by
    intro t
    by_contra hcon
    push Not at hcon
    have hzero : ∀ k, k ≠ t → r k = 0 := fun k hk => by
      by_contra hrk
      exact (hapos k ((hτr k).2 hrk)).ne' (hcon k hk)
    have h1 : r t • i (n t) = 0 := by
      rw [← hr]
      exact (Finset.sum_eq_single (f := fun k => r k • i (n k)) t
        (fun k _ hk => by simp only [hzero k hk, zero_smul])
        fun h => absurd (Finset.mem_univ t) h).symm
    rcases smul_eq_zero.1 h1 with h | h
    · refine hr0 (funext fun k => ?_)
      by_cases hk : k = t
      · rw [hk, h]; rfl
      · exact hzero k hk
    · exact (hn t).ne_zero (hi.injective (h.trans (map_zero _).symm))
  subst hηg
  have key : ∀ δ, Maximal (fun γ => γ ∈ Φ'.cones ∧ γ ≤ PointedCone.hull ℝ (Set.range g)) δ →
      ∃ t, r t ≠ 0 ∧ δ = PointedCone.hull ℝ (Set.range (Function.update g t v)) ∧
        LinearIndependent ℝ (Function.update g t v) := by
    intro δ hδ
    obtain ⟨t, ht, hδt⟩ := exists_eq_hull_range_update_of_maximal hg hη rfl hτ hv0 hsub hδ
    exact ⟨t, (hτr t).1 ht, hδt, linearIndependent_update_of_relInt hg hva (hapos t ht).ne'⟩
  refine ⟨fun hηΦ' => ?_, fun δ hδ => ?_, fun δ hδ δ' hδ' h h' => ?_⟩
  · obtain ⟨t, -, hδt, -⟩ := key _ ⟨⟨hηΦ', le_rfl⟩, fun _ h _ => h.2⟩
    exact (le_omit_of_le_update hg hva hann (hother t) (PointedCone.IsFaceOf.refl _) hδt.le).1
      (PointedCone.subset_hull ⟨t, rfl⟩)
  · obtain ⟨t, hrt, hδt, hli⟩ := key δ hδ
    subst hδt
    obtain ⟨h1, h2⟩ := conePiProfile_center_piece hi hg hn hβ hgn hr hrt hR hRe hside hx hb hxv he
      hxa hli hs (hs' _ hδ.1.1)
    refine ⟨h1, fun h => ?_⟩
    obtain ⟨-, -, h3, h4, h5⟩ := h2 h
    refine ⟨_, PointedCone.isFaceOf_hull_image hg rfl _, ?_, h3, h4, h5, fun G hG hGδ =>
      (le_omit_of_le_update hg hva hann (hother t) hG hGδ).2⟩
    refine Submodule.span_mono ?_
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨k, Function.update_of_ne hk _ _⟩
  · obtain ⟨t, hrt, hδt, hli⟩ := key δ hδ
    obtain ⟨t', hrt', hδt', hli'⟩ := key δ' hδ'
    subst hδt hδt'
    obtain ⟨h1, -⟩ := (conePiProfile_center_piece hi hg hn hβ hgn hr hrt hR hRe hside hx hb hxv he
      hxa hli hs (hs' _ hδ.1.1)).2 h
    obtain ⟨-, h2, -⟩ := (conePiProfile_center_piece hi hg hn hβ hgn hr hrt' hR hRe hside hx hb hxv
      he hxa hli' hs (hs' _ hδ'.1.1)).2 h'
    rw [h1 t' h2]

/-- The star at a point over a lattice point of the half-open parallelepiped of a face `τ`: if `τ`
is on one side in `η`, or `η` is independent, every piece has at most the profile of `η` and at
most one reaches it; none does if `τ` lies in an independent face of the largest multiplicity. -/
theorem conePiProfile_face_star_pieces (hi : IsIntegralLattice i)
    (hg : LinearIndependent ℝ g) (hηg : η = PointedCone.hull ℝ (Set.range g))
    (hn : ∀ k, TauCeti.IsPrimitive (n k)) (hβ : ∀ k, 0 < β k)
    (hgn : ∀ k, i (n k) = β k • (g k).1) {a : ι → ℝ} (hx : TauCeti.IsPrimitive x) (hb : 0 < b)
    (hxv : i x = b • v.1) (hxa : i x = ∑ k, a k • i (n k)) (ha0 : ∀ k, 0 ≤ a k)
    (ha1 : ∀ k, a k < 1) (haτ : ∀ k, a k ≠ 0 ↔ g k ∈ τ)
    (hη : η ∈ Φ.cones) (hτ : τ.IsFaceOf η) (hv0 : v ≠ 0)
    (hsub : IsFanRationalStarSubdivision Φ Φ' τ v)
    (hside : ¬ IsPiDependent η ∨ IsOneSided η τ)
    (hs : η.IsSimplicial) (hs' : ∀ δ ∈ Φ'.cones, δ.IsSimplicial) :
    (∀ δ (hδ : Maximal (fun γ => γ ∈ Φ'.cones ∧ γ ≤ η) δ),
      conePiProfile i δ (hs' δ hδ.1.1) ≤ conePiProfile i η hs) ∧
    (∀ δ (hδ : Maximal (fun γ => γ ∈ Φ'.cones ∧ γ ≤ η) δ),
      ∀ δ' (hδ' : Maximal (fun γ => γ ∈ Φ'.cones ∧ γ ≤ η) δ'),
      conePiProfile i δ (hs' δ hδ.1.1) = conePiProfile i η hs →
      conePiProfile i δ' (hs' δ' hδ'.1.1) = conePiProfile i η hs → δ = δ') ∧
    ((¬ IsPiDependent η ∨ ∃ F : PointedCone ℝ (E × ℝ), F.IsFaceOf η ∧ ¬ IsPiDependent F ∧
        τ ≤ F ∧ piMultiplicity i F = piTopMultiplicity i η) →
      ∀ δ (hδ : Maximal (fun γ => γ ∈ Φ'.cones ∧ γ ≤ η) δ),
        conePiProfile i δ (hs' δ hδ.1.1) < conePiProfile i η hs) := by
  classical
  obtain ⟨-, hvτ, hvrel, -, -, -⟩ := isFanRationalStarSubdivision_iff.1 hsub
  obtain ⟨c, hvc, hcpos, -⟩ := exists_pos_coeff_of_mem_relInt hg hηg hτ hvτ hvrel
  subst hηg
  have key : ∀ δ, Maximal (fun γ => γ ∈ Φ'.cones ∧ γ ≤ PointedCone.hull ℝ (Set.range g)) δ →
      ∃ t, a t ≠ 0 ∧ δ = PointedCone.hull ℝ (Set.range (Function.update g t v)) ∧
        LinearIndependent ℝ (Function.update g t v) := by
    intro δ hδ
    obtain ⟨t, ht, hδt⟩ := exists_eq_hull_range_update_of_maximal hg hη rfl hτ hv0 hsub hδ
    exact ⟨t, (haτ t).2 ht, hδt, linearIndependent_update_of_relInt hg hvc (hcpos t ht).ne'⟩
  by_cases hd : IsPiDependent (PointedCone.hull ℝ (Set.range g))
  · have hone := hside.resolve_left fun h => h hd
    have hd2 := hd
    rw [← Set.image_univ] at hd2
    obtain ⟨r, hr0, -, hr⟩ := exists_relation_of_isPiDependent_hull hg hβ
      (y := fun k => β k • g k) (fun _ => rfl) hd2
    have hr' : ∑ k, r k • i (n k) = 0 := by
      rw [← hr]
      exact Finset.sum_congr rfl fun k _ => by rw [hgn k]; rfl
    have rule := fun t (hat : a t ≠ 0) hli hst => conePiProfile_one_sided_piece hi hg hn hβ hgn hr'
      hr0 hx hb hxv hxa ha0 ha1 hat (fun k hk => (haτ k).1 hk) hone hli hs hst
    refine ⟨fun δ hδ => ?_, fun δ hδ δ' hδ' h h' => ?_, fun h δ hδ => ?_⟩
    · obtain ⟨t, hat, hδt, hli⟩ := key δ hδ
      subst hδt
      exact (rule t hat hli _).1
    · obtain ⟨t, hat, hδt, hli⟩ := key δ hδ
      obtain ⟨t', hat', hδt', hli'⟩ := key δ' hδ'
      subst hδt hδt'
      obtain ⟨-, j, -, hj⟩ :=
        piMultiplicity_omit_le_piTopMultiplicity_and_exists_eq hi hg hn hβ hgn hr' hr0
      rw [← (rule t hat hli _).2.1 h j hj, ← (rule t' hat' hli' _).2.1 h' j hj]
    · obtain ⟨t, hat, hδt, hli⟩ := key δ hδ
      subst hδt
      exact (rule t hat hli _).2.2 (h.resolve_left fun h => h hd)
  · -- independent cone: all pieces drop
    have hli1 : LinearIndependent ℝ fun k => i (n k) := by
      by_contra hcon
      rw [Fintype.linearIndependent_iff] at hcon
      push Not at hcon
      obtain ⟨s, hs0, k, hk⟩ := hcon
      have h := isPiDependent_omit_of_relation hg hβ hgn hs0 (fun h => hk (congrFun h k))
        (S := Set.univ) fun _ _ => Set.mem_univ _
      rw [Set.image_univ] at h
      exact hd h
    have hproj : LinearIndependent ℝ fun k => (g k).1 := by
      refine Fintype.linearIndependent_iff.2 fun s hs0 k => ?_
      have h1 : ∑ k, (s k * (β k)⁻¹) • i (n k) = 0 := by
        rw [← hs0]
        exact Finset.sum_congr rfl fun k _ => by
          rw [hgn k, smul_smul, mul_assoc, inv_mul_cancel₀ (hβ k).ne', mul_one]
      exact (mul_eq_zero.1 (Fintype.linearIndependent_iff.1 hli1 _ h1 k)).resolve_right
        (inv_pos.2 (hβ k)).ne'
    have hlt : ∀ δ (hδ : Maximal (fun γ => γ ∈ Φ'.cones ∧
        γ ≤ PointedCone.hull ℝ (Set.range g)) δ),
        conePiProfile i δ (hs' δ hδ.1.1) <
          conePiProfile i (PointedCone.hull ℝ (Set.range g)) hs := by
      intro δ hδ
      obtain ⟨t, hat, hδt, hli⟩ := key δ hδ
      subst hδt
      have hd' : ¬ IsPiDependent (PointedCone.hull ℝ (Set.range (Function.update g t v))) := by
        refine not_isPiDependent_hull_range ?_
        have h1 : v.1 = ∑ k, c k • (g k).1 := by
          rw [hvc, Prod.fst_sum]
          exact Finset.sum_congr rfl fun k _ => rfl
        have h2 := linearIndependent_update_of_relInt hproj h1 (hcpos t ((haτ t).1 hat)).ne'
        convert h2 using 1
        funext k
        by_cases hk : k = t
        · subst hk; simp only [Function.update_self]
        · simp only [Function.update_of_ne hk]
      exact conePiProfile_independent_piece hi hn hβ hgn hli1 hx hb hxv hxa (ha0 t) (ha1 t) hat hd
        hd' hs _
    exact ⟨fun δ hδ => (hlt δ hδ).le, fun δ hδ _ _ h _ => absurd h (hlt δ hδ).ne,
      fun _ => hlt⟩

end HodgeAtoms
