module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.normal_pole
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.normal_pole_compare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_faithful_base_weak_pole
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pole_change

/-! # Uniqueness of normalized pole functions up to a unit of the base -/

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TopologicalSpace
namespace HodgeAtoms
universe u
set_option quotPrecheck false in
/-- The restriction of a function to a smaller open set. -/
local notation "res[" X ", " h "]" => CommRingCat.Hom.hom ((X).presheaf.map (Quiver.Hom.op (homOfLE h)))
/-- The pull-back of a function along a map of schemes. -/
local notation "pb[" f ", " V ", " T ", " e "]" => CommRingCat.Hom.hom (Scheme.Hom.appLE f V T e)

variable {S : Scheme.{u}} {n : ℕ} {P : PointedPrestableFamily S n} {i j : Fin n}

/-- **Restriction of a normalized pole function to a smaller open set of the base.** -/
theorem NormalPole.exists_restrict {B B₀ : S.Opens} (F : NormalPole P i j B) (hB : B₀ ≤ B) :
    ∃ F₀ : NormalPole P i j B₀, F₀.near = F.near ⊓ P.toBase ⁻¹ᵁ B₀ ∧
      (∀ {N : P.total.Opens} (h₁ : N ≤ F₀.near) (h₂ : N ≤ F.near), res[P.total, h₁] F₀.u = res[P.total, h₂] F.u) ∧
      (∀ {N : P.total.Opens} (h₁ : N ≤ P.toBase ⁻¹ᵁ B₀ ⊓ offMark P i) (h₂ : N ≤ P.toBase ⁻¹ᵁ B ⊓ offMark P i),
        res[P.total, h₁] F₀.h = res[P.total, h₂] F.h) ∧
      ∀ {k : Fin n} (hk : k ≠ i), F₀.at hk = res[S, hB] (F.at hk) := by
  obtain ⟨F₀, a, b, c, d⟩ := F.exists_baseChange (P' := P) (g := 𝟙 S) (φ := 𝟙 P.total)
    (IsPullback.id_horiz P.toBase) (fun m => by rw [Category.comp_id, Category.id_comp]) (B' := B₀) hB
  exact ⟨F₀, a, fun h₁ h₂ => (b h₁ h₂).trans (appLE_id_apply h₂ F.u),
    fun h₁ h₂ => (c h₁ h₂).trans (appLE_id_apply h₂ F.h), fun hk => (d hk).trans (appLE_id_apply hB _)⟩

/-- **A normalized pole function is unique up to a unit of the base.** -/
theorem NormalPole.exists_unit (hg : Stack.GenusZero P.toBase) (hij : j ≠ i) {B B' : S.Opens} (F : NormalPole P i j B)
    (F' : NormalPole P i j B') {s : S} (hs : s ∈ B) (hs' : s ∈ B') :
    ∃ (B₀ : S.Opens) (h : B₀ ≤ B) (h' : B₀ ≤ B') (ε : Γ(S, B₀)), s ∈ B₀ ∧ IsUnit ε ∧
      F.near ⊓ P.toBase ⁻¹ᵁ B₀ = F'.near ⊓ P.toBase ⁻¹ᵁ B₀ ∧
      (∀ {N : P.total.Opens} (h₁ : N ≤ F.near) (h₂ : N ≤ F'.near) (h₃ : N ≤ P.toBase ⁻¹ᵁ B₀),
        res[P.total, h₁] F.u = pb[P.toBase, B₀, N, h₃] ε * res[P.total, h₂] F'.u) ∧
      ∀ {k : Fin n} (hk : k ≠ i), res[S, h'] (F'.at hk) = ε * res[S, h] (F.at hk) := by
  obtain ⟨B₀, hB₀, hs₀, le₀, D, hD⟩ := exists_weakPoleData_le P i hg (B := B ⊓ B') ⟨hs, hs'⟩
    (N := F.near ⊓ F'.near) ⟨F.mark_mem s hs, F'.mark_mem s hs'⟩
  have le : B₀ ≤ B := le₀.trans inf_le_left
  have le' : B₀ ≤ B' := le₀.trans inf_le_right
  obtain ⟨G, Gn, Gu, Gh, Ga⟩ := F.exists_restrict le
  obtain ⟨G', Gn', Gu', Gh', Ga'⟩ := F'.exists_restrict le'
  have w : D.W ≤ G.near := Gn ▸ le_inf (hD.trans inf_le_left) D.le
  have w' : D.W ≤ G'.near := Gn' ▸ le_inf (hD.trans inf_le_right) D.le
  obtain ⟨α, c, v, hα, hv, hc, hh, hv', hu⟩ := G.compare_weak P hg hij hB₀ D w
  obtain ⟨α', c', v', hα', -, hc', hh', hv'', hu'⟩ := G'.compare_weak P hg hij hB₀ D w'
  obtain rfl : c' = c := hc'.trans hc.symm
  obtain rfl : v' = v := hv''.trans hv'.symm
  obtain ⟨β, hβ⟩ := hα.exists_right_inv
  have hε : IsUnit (α' * β) := hα'.mul (IsUnit.of_mul_eq_one_right _ hβ)
  have hhε : G'.h = pb[P.toBase, B₀, _, inf_le_left] (α' * β) * G.h := by
    have k := congrArg (pb[P.toBase, B₀, P.toBase ⁻¹ᵁ B₀ ⊓ offMark P i, inf_le_left]) hβ
    rw [map_mul, map_one] at k
    rw [hh, hh', map_mul]
    linear_combination (- (pb[P.toBase, B₀, P.toBase ⁻¹ᵁ B₀ ⊓ offMark P i, inf_le_left] α') *
      (D.h - pb[P.toBase, B₀, P.toBase ⁻¹ᵁ B₀ ⊓ offMark P i, inf_le_left] c')) * k
  have hat {k : Fin n} (hk : k ≠ i) : G'.at hk = α' * β * G.at hk := by
    rw [G'.at_eq, G.at_eq, hhε, map_mul, marking_appLE_toBase P k _ _ le_rfl, res_self]
  refine ⟨B₀, le, le', α' * β, hs₀, hε, ?_, fun {N} h₁ h₂ h₃ => ?_, fun hk => ?_⟩
  · have hb : P.total.basicOpen G'.h = P.total.basicOpen G.h := by
      rw [hhε, Scheme.basicOpen_mul, Scheme.basicOpen_of_isUnit _ (hε.map _)]
      exact inf_eq_right.mpr (P.total.basicOpen_le _)
    rw [← Gn, ← Gn']
    ext x
    by_cases hx : x ∈ offMark P i
    · have e : x ∈ G.near ⊓ offMark P i ↔ x ∈ G'.near ⊓ offMark P i := by rw [G.near_off, G'.near_off, hb]
      exact ⟨fun h => (e.mp ⟨h, hx⟩).1, fun h => (e.mpr ⟨h, hx⟩).1⟩
    · obtain ⟨t, rfl⟩ : x ∈ Set.range (P.marking i) := by
        by_contra h; exact hx ((mem_offMark P i x).mpr h)
      have ht : (P.marking i t ∈ P.toBase ⁻¹ᵁ B₀) → t ∈ B₀ := fun h => by
        have : (P.marking i ≫ P.toBase) t ∈ B₀ := h
        rwa [P.marking_comp_toBase] at this
      exact ⟨fun h => G'.mark_mem t (ht (G.near_le h)), fun h => G.mark_mem t (ht (G'.near_le h))⟩
  · have l₁ : N ≤ G.near := Gn ▸ le_inf h₁ h₃
    have l₂ : N ≤ G'.near := Gn' ▸ le_inf h₂ h₃
    rw [← Gu l₁ h₁, ← Gu' l₂ h₂, ← sub_eq_zero]
    refine functionRestrict_eq_zero_of_cover (T₁ := D.W) (T₂ := offMark P i) (fun x hx => ?_) _ ?_ ?_
    · by_cases hx' : x ∈ offMark P i
      · exact Opens.mem_sup.mpr (Or.inr hx')
      · obtain ⟨t, rfl⟩ : x ∈ Set.range (P.marking i) := by
          by_contra h; exact hx' ((mem_offMark P i x).mpr h)
        refine Opens.mem_sup.mpr (Or.inl ((D.appLE_marking (mem_offMark P i)).ge ?_))
        exact h₃ hx
    · have a := congrArg (res[P.total, (inf_le_right : N ⊓ D.W ≤ D.W)]) hu
      have a' := congrArg (res[P.total, (inf_le_right : N ⊓ D.W ≤ D.W)]) hu'
      have b := congrArg (pb[P.toBase, B₀, N ⊓ D.W, inf_le_left.trans h₃]) hβ
      have hw := hv.map (res[P.total, (inf_le_right : N ⊓ D.W ≤ D.W)])
      simp only [map_mul, map_one, map_sub, functionRestrict_restrict, functionRestrict_appLE] at a a' b ⊢
      apply hw.mul_right_cancel
      linear_combination (pb[P.toBase, B₀, N ⊓ D.W, inf_le_left.trans h₃] β) * (a - a') -
        (res[P.total, inf_le_left.trans l₁] G.u) * (res[P.total, (inf_le_right : N ⊓ D.W ≤ D.W)] v') * b
    · have a := congrArg (res[P.total, inf_le_inf_right (offMark P i) l₁]) G.mul
      have a' := congrArg (res[P.total, inf_le_inf_right (offMark P i) l₂]) G'.mul
      have b := congrArg (res[P.total, inf_le_inf_right (offMark P i) h₃]) hhε
      simp only [map_mul, map_one, map_sub, functionRestrict_restrict, functionRestrict_appLE] at a a' b ⊢
      linear_combination (- (res[P.total, inf_le_left.trans l₁] G.u)) * a' +
        (res[P.total, inf_le_left.trans l₁] G.u) * (res[P.total, inf_le_left.trans l₂] G'.u) * b +
        (pb[P.toBase, B₀, N ⊓ offMark P i, inf_le_left.trans h₃] α') *
        (pb[P.toBase, B₀, N ⊓ offMark P i, inf_le_left.trans h₃] β) *
        (res[P.total, inf_le_left.trans l₂] G'.u) * a
  · rw [← Ga, ← Ga', hat]

end HodgeAtoms
