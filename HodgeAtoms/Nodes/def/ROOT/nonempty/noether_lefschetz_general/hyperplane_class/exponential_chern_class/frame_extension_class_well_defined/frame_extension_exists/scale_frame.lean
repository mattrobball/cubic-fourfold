module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_class_well_defined.frame_extension_exists.graded_frame_sheaf.unit_inclusion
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

@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_class_well_defined.frame_extension_exists.scale_frame"]
theorem gradedFrameScale (U : Opens Y) (s t : LocalFrame d Y E U)
    (u : ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y)).obj.obj (op U))
    (ht : ∀ x : U, t.toSection x = (((Additive.toMul u :
      ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y).obj.obj (op U))ˣ).val x) • s.toSection x)) :
    gradedFrameSection d Y E U t =
      (gradedFrameUnitInclusion d Y E).hom.app (op U) u + gradedFrameSection d Y E U s := by
  let J := Opens.grothendieckTopology Y
  let P := framePresentationPresheaf d Y E
  let D := Proposed.framePresentationData d Y E
  let R : AddSubgroup
      (((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y)).obj.obj
          (op U) × FreeAddCommGroup (LocalFrame d Y E U)) :=
    AddSubgroup.closure
      {z | ∃ (v : (((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y)).obj.obj
            (op U))) (a b : LocalFrame d Y E U),
          (∀ x : U, b.toSection x = (((Additive.toMul v :
            ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y).obj.obj (op U))ˣ).val x) • a.toSection x)) ∧
          z = (-v, FreeAddCommGroup.of b - FreeAddCommGroup.of a)}
  have hrel : (-u, FreeAddCommGroup.of t - FreeAddCommGroup.of s) ∈ R := by
    apply AddSubgroup.subset_closure
    exact ⟨u, s, t, ht, rfl⟩
  have hclass : D.2.2.2 U t = D.2.1 U u + D.2.2.2 U s := by
    change QuotientAddGroup.mk' R (0, FreeAddCommGroup.of t) =
      QuotientAddGroup.mk' R (u, 0) + QuotientAddGroup.mk' R (0, FreeAddCommGroup.of s)
    rw [← (QuotientAddGroup.mk' R).map_add, QuotientAddGroup.mk'_eq_mk']
    refine ⟨(u, FreeAddCommGroup.of s - FreeAddCommGroup.of t), ?_, ?_⟩
    · convert R.neg_mem hrel using 1; ext <;> abel
    · ext
      · exact (zero_add u).trans (add_zero u).symm
      · change FreeAddCommGroup.of t + (FreeAddCommGroup.of s + -FreeAddCommGroup.of t) =
          0 + FreeAddCommGroup.of s
        abel
  have hmap : ((toSheafify J P).app (op U)).hom (D.2.2.2 U t) =
      ((toSheafify J P).app (op U)).hom (D.2.1 U u) +
        ((toSheafify J P).app (op U)).hom (D.2.2.2 U s) := by
    calc
      ((toSheafify J P).app (op U)).hom (D.2.2.2 U t) =
          ((toSheafify J P).app (op U)).hom (D.2.1 U u + D.2.2.2 U s) :=
        congrArg ((toSheafify J P).app (op U)).hom hclass
      _ = ((toSheafify J P).app (op U)).hom (D.2.1 U u) +
            ((toSheafify J P).app (op U)).hom (D.2.2.2 U s) :=
        AddMonoidHom.map_add ((toSheafify J P).app (op U)).hom _ _
  dsimp only [gradedFrameSection, gradedFrameUnitInclusion]
  change ((toSheafify J P).app (op U)).hom (D.2.2.2 U t) =
    ((toSheafify J P).app (op U)).hom (D.2.1 U u) +
      ((toSheafify J P).app (op U)).hom (D.2.2.2 U s)
  exact hmap

end HodgeAtoms

end
