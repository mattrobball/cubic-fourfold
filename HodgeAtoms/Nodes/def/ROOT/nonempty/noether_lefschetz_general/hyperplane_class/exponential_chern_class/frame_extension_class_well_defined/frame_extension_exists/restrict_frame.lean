module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_class_well_defined.frame_extension_exists.graded_frame_sheaf.frame_section

@[expose] public section

open CategoryTheory TopologicalSpace Opposite Bundle
open TopologicalSpace.Opens
open scoped ContDiff Manifold

namespace HodgeAtoms

variable (d : ℕ) (Y : Type) [TopologicalSpace Y] [ChartedSpace (Fin d → ℂ) Y]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω Y]
variable (E : Y → Type) [∀ x, AddCommMonoid (E x)] [∀ x, Module ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace ℂ E)] [FiberBundle ℂ E]
  [VectorBundle ℂ ℂ E] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ, Fin d → ℂ)]

@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_class_well_defined.frame_extension_exists.restrict_frame"]
theorem gradedFrameRestrict (U V : Opens Y) (h : V ≤ U)
    (s : LocalFrame d Y E U) (t : LocalFrame d Y E V)
    (ht : ∀ x : V, t.toSection x = s.toSection ⟨x, h x.2⟩) :
    (gradedFrameSheaf d Y E).obj.map (homOfLE h).op (gradedFrameSection d Y E U s) =
      gradedFrameSection d Y E V t := by
  let J := Opens.grothendieckTopology Y
  let P := framePresentationPresheaf d Y E
  let D := Proposed.framePresentationData d Y E
  let ρ : LocalFrame d Y E U → LocalFrame d Y E V := fun a =>
    LocalFrame.mk (fun x => a.toSection (Opens.inclusion h x)) (by
      let _ : ∀ x, AddCommGroup (E x) := fun _ => Module.addCommMonoidToAddCommGroup ℂ
      exact (a.isLocalFrameOn.mono h).congr fun _ x hx => by
        have hxV : x ∈ V := hx
        have hxU : x ∈ U := h hxV
        simp only [hxV, hxU, ↓reduceDIte])
  have hρ : ρ s = t := by
    apply LocalFrame.ext
    funext x
    exact (ht x).symm
  have hclass : (P.map (homOfLE h).op).hom (D.2.2.2 U s) = D.2.2.2 V t := by
    dsimp only [P, framePresentationPresheaf, D, Proposed.framePresentationData]
    rw [AddCommGrpCat.hom_ofHom]
    erw [QuotientAddGroup.lift_mk']
    simp only [AddMonoidHom.comp_apply]
    apply congrArg (QuotientAddGroup.mk' _)
    apply Prod.ext
    · exact map_zero _
    · change FreeAddCommGroup.map ρ (FreeAddCommGroup.of s) = FreeAddCommGroup.of t
      rw [FreeAddCommGroup.map_of_apply, hρ]
  dsimp only [gradedFrameSection, gradedFrameSheaf, presheafToSheaf]
  have hnat := NatTrans.naturality_apply (toSheafify J P)
    (homOfLE h).op (D.2.2.2 U s)
  rw [← hclass]
  exact hnat.symm

end HodgeAtoms

end
