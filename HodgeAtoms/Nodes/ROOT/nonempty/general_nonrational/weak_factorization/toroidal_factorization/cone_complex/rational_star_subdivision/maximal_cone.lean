module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.rational_star_subdivision
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.rational_star_subdivision.api
import TauCeti.Geometry.Convex.Cone.Face.Simplicial
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Maximal cones of a star subdivision inside a simplicial cone

Let a fan contain the cone `η` spanned by an independent family `g`, and let `τ` be a face of `η`
with a vector `v ≠ 0` in no proper face of `τ`. In the star subdivision at `v`, the maximal cones
contained in `η` are exactly the cones spanned by `g` with one generator `g t ∈ τ` replaced by `v`.
-/

public section

namespace HodgeAtoms

open TauCeti.Toric

variable {N V ι : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] [Fintype ι]
  {i : N →+ V} {Φ Φ' : Fan i} {η τ : PointedCone ℝ V} {v : V} {g : ι → V}

/-- A vector in no proper face of a face `τ` of a simplicial cone is a combination of the
generators with positive coefficients on the generators in `τ` and zero elsewhere. -/
theorem exists_pos_coeff_of_mem_relInt (hg : LinearIndependent ℝ g)
    (hη : η = PointedCone.hull ℝ (Set.range g)) (hτ : τ.IsFaceOf η) (hv : v ∈ τ)
    (hrel : ∀ ρ : PointedCone ℝ V, ρ.IsFaceOf τ → ρ ≠ τ → v ∉ ρ) :
    ∃ a : ι → ℝ, v = ∑ k, a k • g k ∧ (∀ k, g k ∈ τ → 0 < a k) ∧ ∀ k, g k ∉ τ → a k = 0 := by
  classical
  have hτeq : τ = PointedCone.hull ℝ (g '' {j | g j ∈ τ}) :=
    PointedCone.Face.eq_hull_image ⟨τ, hτ⟩ hη
  have hv' := hv
  rw [hτeq] at hv'
  obtain ⟨a, ha0, hann, hasum⟩ := PointedCone.mem_hull_image_iff_sum.1 hv'
  refine ⟨a, hasum.symm, fun k hk => lt_of_le_of_ne (hann k) fun h => ?_, ha0⟩
  have hface : (PointedCone.hull ℝ (g '' ({j | g j ∈ τ} \ {k}))).IsFaceOf η :=
    PointedCone.isFaceOf_hull_image hg hη _
  have hle : PointedCone.hull ℝ (g '' ({j | g j ∈ τ} \ {k})) ≤ τ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨j, hj, rfl⟩
    exact hj.1
  have hfτ : (PointedCone.hull ℝ (g '' ({j | g j ∈ τ} \ {k}))).IsFaceOf τ := by
    refine ⟨hle, fun {x y a} hx hy ha hxy => ?_⟩
    exact hface.mem_of_smul_add_mem (hτ.le hx) (hτ.le hy) ha hxy
  refine hrel _ hfτ (fun heq => ?_) (PointedCone.mem_hull_image_iff_sum.2 ⟨a, fun j hj => ?_,
    hann, hasum⟩)
  · have hk' : g k ∈ PointedCone.hull ℝ (g '' ({j | g j ∈ τ} \ {k})) := by rw [heq]; exact hk
    exact ((PointedCone.apply_mem_hull_image_iff hg).1 hk').2 rfl
  · by_cases hjk : j = k
    · subst hjk; exact h.symm
    · exact ha0 j fun hjτ => hj ⟨hjτ, hjk⟩

omit [Fintype ι] in
/-- Replacing one generator by `v` gives the cone spanned by the other generators and `v`. -/
theorem hull_range_update_eq_sup [DecidableEq ι] (g : ι → V) (t : ι) (v : V) :
    PointedCone.hull ℝ (Set.range (Function.update g t v)) =
      PointedCone.hull ℝ (g '' {k | k ≠ t}) ⊔ PointedCone.hull ℝ {v} := by
  rw [← Submodule.span_union]
  congr 1
  ext y
  constructor
  · rintro ⟨k, rfl⟩
    by_cases hk : k = t
    · subst hk; exact Or.inr (by simp)
    · exact Or.inl ⟨k, hk, by rw [Function.update_of_ne hk]⟩
  · rintro (⟨k, hk, rfl⟩ | hy)
    · exact ⟨k, Function.update_of_ne hk _ _⟩
    · exact ⟨t, by simpa using hy.symm⟩

omit [Fintype ι] in
/-- Every cone of the star subdivision contained in `η` lies in a cone spanned by `g` with one
generator in `τ` replaced by `v`. -/
theorem exists_le_hull_range_update [DecidableEq ι] (hηΦ : η ∈ Φ.cones)
    (hη : η = PointedCone.hull ℝ (Set.range g)) (hτ : τ.IsFaceOf η) (hv0 : v ≠ 0)
    (hsub : IsFanRationalStarSubdivision Φ Φ' τ v) {δ : PointedCone ℝ V} (hδ : δ ∈ Φ'.cones)
    (hδη : δ ≤ η) :
    ∃ t, g t ∈ τ ∧ δ ≤ PointedCone.hull ℝ (Set.range (Function.update g t v)) := by
  obtain ⟨-, -, -, -, -, hcones⟩ := isFanRationalStarSubdivision_iff.1 hsub
  -- `δ` lies in `F ⊔ ℝ≥0 v` for a face `F` of `η` not containing `τ`
  obtain ⟨F, hF, hτF, hδF⟩ : ∃ F : PointedCone ℝ V, F.IsFaceOf η ∧ ¬ τ ≤ F ∧
      δ ≤ F ⊔ PointedCone.hull ℝ {v} := by
    have hface : ∀ {F : PointedCone ℝ V}, F ∈ Φ.cones → F ≤ η → F.IsFaceOf η := by
      intro F hF hle
      have h := Φ.inf_isFaceOf_left hηΦ hF
      rwa [inf_eq_right.2 hle] at h
    rw [hcones hv0] at hδ
    rcases hδ with ⟨hδΦ, hδτ⟩ | ⟨ρ, hρ, -, γ, hγρ, hγτ, rfl⟩
    · exact ⟨δ, hface hδΦ hδη, hδτ, le_sup_left⟩
    · exact ⟨γ, hface (Φ.mem_of_isFaceOf hρ hγρ) (le_sup_left.trans hδη), hγτ, le_rfl⟩
  have hFeq : F = PointedCone.hull ℝ (g '' {j | g j ∈ F}) :=
    PointedCone.Face.eq_hull_image ⟨F, hF⟩ hη
  have hτeq : τ = PointedCone.hull ℝ (g '' {j | g j ∈ τ}) :=
    PointedCone.Face.eq_hull_image ⟨τ, hτ⟩ hη
  obtain ⟨t, htτ, htF⟩ : ∃ t, g t ∈ τ ∧ g t ∉ F := by
    by_contra hcon
    push Not at hcon
    refine hτF ?_
    rw [hτeq]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨j, hj, rfl⟩
    exact hcon j hj
  refine ⟨t, htτ, hδF.trans ?_⟩
  rw [hull_range_update_eq_sup, hFeq]
  have hsubset : {j | g j ∈ F} ⊆ {k | k ≠ t} := fun j (hj : g j ∈ F) (hjt : j = t) =>
    htF (hjt ▸ hj)
  exact sup_le_sup_right (Submodule.span_mono (Set.image_mono hsubset)) _

omit [Fintype ι] in
/-- Replacing a generator in `τ` by `v` gives a cone of the star subdivision contained in `η`. -/
theorem hull_range_update_mem [DecidableEq ι] (hg : LinearIndependent ℝ g) (hηΦ : η ∈ Φ.cones)
    (hη : η = PointedCone.hull ℝ (Set.range g)) (hτ : τ.IsFaceOf η) (hv0 : v ≠ 0)
    (hsub : IsFanRationalStarSubdivision Φ Φ' τ v) {t : ι} (ht : g t ∈ τ) :
    PointedCone.hull ℝ (Set.range (Function.update g t v)) ∈ Φ'.cones ∧
      PointedCone.hull ℝ (Set.range (Function.update g t v)) ≤ η := by
  obtain ⟨-, hvτ, -, -, -, hcones⟩ := isFanRationalStarSubdivision_iff.1 hsub
  have hface : (PointedCone.hull ℝ (g '' {k | k ≠ t})).IsFaceOf η :=
    PointedCone.isFaceOf_hull_image hg hη _
  rw [hull_range_update_eq_sup]
  constructor
  · rw [hcones hv0]
    exact Or.inr ⟨η, hηΦ, hτ.le, _, hface,
      fun h => (PointedCone.apply_mem_hull_image_iff hg).1 (h ht) rfl, rfl⟩
  · exact sup_le hface.le (Submodule.span_le.2 (Set.singleton_subset_iff.2 (hτ.le hvτ)))

/-- A maximal cone of the star subdivision contained in `η` is spanned by `g` with one generator
in `τ` replaced by `v`. -/
@[blueprint "star_subdivision_maximal_cone"]
theorem exists_eq_hull_range_update_of_maximal [DecidableEq ι] (hg : LinearIndependent ℝ g)
    (hηΦ : η ∈ Φ.cones) (hη : η = PointedCone.hull ℝ (Set.range g)) (hτ : τ.IsFaceOf η)
    (hv0 : v ≠ 0) (hsub : IsFanRationalStarSubdivision Φ Φ' τ v) {δ : PointedCone ℝ V}
    (hδ : Maximal (fun γ => γ ∈ Φ'.cones ∧ γ ≤ η) δ) :
    ∃ t, g t ∈ τ ∧ δ = PointedCone.hull ℝ (Set.range (Function.update g t v)) := by
  obtain ⟨t, ht, hle⟩ := exists_le_hull_range_update hηΦ hη hτ hv0 hsub hδ.1.1 hδ.1.2
  exact ⟨t, ht, le_antisymm hle
    (hδ.2 (hull_range_update_mem hg hηΦ hη hτ hv0 hsub ht) hle)⟩

/-- Replacing a generator in `τ` by `v` keeps the family independent. -/
theorem linearIndependent_update_of_relInt [DecidableEq ι] (hg : LinearIndependent ℝ g)
    {a : ι → ℝ} (hva : v = ∑ k, a k • g k) {t : ι} (hat : a t ≠ 0) :
    LinearIndependent ℝ (Function.update g t v) :=
  hg.update t v ⟨1, one_mem _, Finsupp.equivFunOnFinite.symm a,
    mem_nonZeroDivisors_of_ne_zero (by simpa using hat), by
      rw [one_smul, hva, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
      simp⟩

/-- Replacing a generator in `τ` by `v` gives a maximal cone of the star subdivision among those
contained in `η`. -/
theorem maximal_hull_range_update [DecidableEq ι] (hg : LinearIndependent ℝ g)
    (hηΦ : η ∈ Φ.cones) (hη : η = PointedCone.hull ℝ (Set.range g)) (hτ : τ.IsFaceOf η)
    (hv0 : v ≠ 0) (hsub : IsFanRationalStarSubdivision Φ Φ' τ v) {t : ι} (ht : g t ∈ τ) :
    Maximal (fun γ => γ ∈ Φ'.cones ∧ γ ≤ η)
      (PointedCone.hull ℝ (Set.range (Function.update g t v))) := by
  refine ⟨hull_range_update_mem hg hηΦ hη hτ hv0 hsub ht, fun ε hε hle => ?_⟩
  obtain ⟨-, hvτ, hrel, -, -, -⟩ := isFanRationalStarSubdivision_iff.1 hsub
  obtain ⟨a, hva, hapos, -⟩ := exists_pos_coeff_of_mem_relInt hg hη hτ hvτ hrel
  obtain ⟨s, hs, hεs⟩ := exists_le_hull_range_update hηΦ hη hτ hv0 hsub hε.1 hε.2
  by_cases hst : s = t
  · exact hst ▸ hεs
  exfalso
  have hmem : g s ∈ PointedCone.hull ℝ (Set.range (Function.update g s v)) :=
    hεs (hle (PointedCone.subset_hull ⟨s, Function.update_of_ne hst _ _⟩))
  rw [← Set.image_univ] at hmem
  obtain ⟨c, -, hc, hcsum⟩ := PointedCone.mem_hull_image_iff_sum.1 hmem
  -- compare the coefficients of `g s` and `g t` in `g s = c s • v + ∑ k ≠ s, c k • g k`
  have hsum : ∑ k, (c s * a k + (if k = s then 0 else c k) - if k = s then 1 else 0) • g k = 0 := by
    have h1 : ∑ k, c k • Function.update g s v k =
        c s • v + ∑ k, (if k = s then 0 else c k) • g k := by
      rw [Fintype.sum_eq_add_sum_subtype_ne _ s, Function.update_self,
        Fintype.sum_eq_add_sum_subtype_ne (fun k => (if k = s then 0 else c k) • g k) s,
        ite_eq_left rfl, zero_smul, zero_add]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by rw [Function.update_of_ne k.2, ite_eq_right k.2]
    simp only [sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_smul,
      ← Finset.smul_sum, ← hva, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    simp only [ite_smul, zero_smul] at h1
    rw [← h1, hcsum, sub_self]
  have h := Fintype.linearIndependent_iff.1 hg _ hsum
  have hs1 := h s
  have ht1 := h t
  simp only [ite_true, add_zero, ite_eq_right (Ne.symm hst), sub_zero] at hs1 ht1
  have hcs : 0 < c s := lt_of_le_of_ne (hc s) fun h0 => by rw [← h0] at hs1; norm_num at hs1
  have := mul_pos hcs (hapos t ht)
  linarith [hc t]

end HodgeAtoms
