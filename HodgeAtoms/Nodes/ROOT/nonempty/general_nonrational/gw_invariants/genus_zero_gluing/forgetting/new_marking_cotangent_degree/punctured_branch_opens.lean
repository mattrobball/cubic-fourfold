module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Topology.KrullDimension
import StacksFrontier.AlgebraicGeometry.AmpleDegreeCriterion.DegreePositiveSection
import StacksFrontier.Topology.Dimension.CechCover
import StacksFrontier.AlgebraicGeometry.Spaces.GeometricEvaluationSections

public section
open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace HodgeAtoms.Stack

/-- A branch parameter has no further zeros after shrinking both the branch
and its image. The punctured branch can also be kept in any dense open. -/
@[blueprint "HodgeAtoms.Stack.existsPuncturedBranchOpens"]
theorem existsPuncturedBranchOpens {B C : Scheme.{u}} [IsIntegral B] [IsNoetherian B]
    (ν : B ⟶ C) (hν : IsClosedMap ν) (hd : topologicalKrullDim B ≤ 1)
    (D : B.Opens) (hg : genericPoint B ∈ D) (p : B)
    (U : C.Opens) (hp : ν p ∈ U) (x : Γ(C, U))
    (hb : Irreducible (B.presheaf.germ (ν ⁻¹ᵁ U) p hp (ν.app U x))) :
    ∃ (U' : C.Opens) (i : U' ≤ U) (V : B.Opens) (hpV : p ∈ V) (hv : V ≤ ν ⁻¹ᵁ U'),
      let x' := C.presheaf.map (homOfLE i).op x
      Irreducible (B.presheaf.germ V p hpV (ν.appLE U' V hv x')) ∧
      genericPoint B ≠ p ∧
      (∀ t ∈ V, t ≠ p → t ∈ D ∧ ν t ∈ C.basicOpen x') ∧
      ∀ y ∈ U', y ∈ Set.range ν → y ≠ ν p → y ∈ C.basicOpen x' := by
  let L := B.basicOpen (ν.app U x)
  have hL : L ≠ ⊥ := by
    intro e
    have hz := (basicOpen_eq_bot_iff _).mp e
    exact hb.ne_zero (by rw [hz, map_zero])
  have hη : genericPoint B ∈ L := by
    by_contra hn
    exact hL (le_bot_iff.mp (fun t ht ↦ (hn ((genericPoint_specializes t).mem_open L.isOpen ht)).elim))
  have hne : genericPoint B ≠ p := by
    intro e
    rw [e] at hη
    exact hb.not_isUnit ((B.mem_basicOpen _ p hp).mp hη)
  let T := D ⊓ L
  obtain ⟨hfin, hcl⟩ := Stacks.Topology.Dimension.finite_compl_and_isClosed_singleton_of_nonempty
    hd T ⟨genericPoint B, hg, hη⟩
  have closed (A : Set B) (ha : A ⊆ (T : Set B)ᶜ) : IsClosed A :=
    Stacks.Topology.Dimension.isClosed_of_finite_of_forall_isClosed_singleton
      (hfin.subset ha) (fun t ht ↦ hcl t (ha ht))
  let R := (T : Set B)ᶜ \ {p}
  let S := (T : Set B)ᶜ \ ν ⁻¹' {ν p}
  let U' := U ⊓ (⟨(ν '' S)ᶜ, (hν S (closed S Set.sdiff_subset)).isOpen_compl⟩ : C.Opens)
  let V := ν ⁻¹ᵁ U' ⊓ (⟨Rᶜ, (closed R Set.sdiff_subset).isOpen_compl⟩ : B.Opens)
  have hpV : p ∈ V := by
    refine ⟨⟨hp, ?_⟩, fun h ↦ h.2 rfl⟩
    rintro ⟨t, ht, he⟩
    exact ht.2 he
  have i : U' ≤ U := inf_le_left
  have hv : V ≤ ν ⁻¹ᵁ U' := inf_le_left
  refine ⟨U', i, V, hpV, hv, ?_, hne, ?_, ?_⟩
  · erw [← Stacks.AlgebraicGeometry.germ_stalkMap_appLE_apply ν hv hpV,
      C.presheaf.germ_res_apply]
    rw [← ν.germ_stalkMap_apply U p hp] at hb
    exact hb
  · intro t ht htp
    have htT : t ∈ T := by by_contra hn; exact ht.2 ⟨hn, htp⟩
    have hl : t ∈ B.basicOpen (ν.app U x) := htT.2
    rw [← Scheme.preimage_basicOpen] at hl
    rw [Scheme.basicOpen_res]
    exact ⟨htT.1, hv ht, hl⟩
  · rintro _ hy ⟨t, rfl⟩ hn
    have htT : t ∈ T := by by_contra h; exact hy.2 ⟨t, ⟨h, hn⟩, rfl⟩
    have hl : t ∈ B.basicOpen (ν.app U x) := htT.2
    rw [← Scheme.preimage_basicOpen] at hl
    rw [Scheme.basicOpen_res]
    exact ⟨hy, hl⟩

end HodgeAtoms.Stack
