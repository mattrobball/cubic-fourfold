module
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.associated_point
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order.product_kernel
import StacksFrontier.CategoryTheory.Sites.InheritedTopology.StackOverMap

public section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj
namespace HodgeAtoms

/-- Translation in a group family is flat because a change of coordinates
identifies it with projection. -/
theorem associatedTargetFlat {S : Scheme.{0}} (G U : Over S) [GrpObj G] [ModObj G U]
    [Flat G.hom] : Flat γ[G,U].left := by
  let g := fst G U
  let u := snd G U
  let e := lift g (g • u)
  let e' := lift g (g⁻¹ • u)
  have h : IsIso e := by
    refine ⟨e', ?_, ?_⟩
    · apply CartesianMonoidalCategory.hom_ext
      · simp [e,e',g]
      · simp only [e,e',g,u,Category.assoc,lift_snd,ModObj.comp_smul,GrpObj.comp_inv,
          lift_fst,inv_smul_smul,Category.id_comp]
    · apply CartesianMonoidalCategory.hom_ext
      · simp [e,e',g]
      · simp only [e,e',g,u,Category.assoc,lift_snd,ModObj.comp_smul,lift_fst,
          smul_inv_smul,Category.id_comp]
  have he : e ≫ u = γ[G,U] := by
    rw [show e = lift g (g • u) from rfl]
    change lift g (g • u) ≫ snd G U = _
    rw [lift_snd]
    change lift (fst G U) (snd G U) ≫ γ[G,U] = _
    simp
  rw [← he, Over.comp_left]
  have : IsIso e.left := (Over.forget S).map_isIso e
  have : Flat u.left := inferInstanceAs (Flat (pullback.snd G.hom U.hom))
  infer_instance

/-- The translated overlap of the trivialization is cartesian by pasting
the ordinary projection square with the associated bundle square. -/
theorem associatedTargetDiagonal {S : Scheme.{0}} {G U X B : Over S}
    [GrpObj G] [ModObj G U] [ModObj G X]
    {π : U ⟶ B} {Y : Over B.left} {cover : U ⊗ X ⟶ (Over.map B.hom).obj Y}
    (h : IsAlgebraicAssociatedBundle γ[G,U] γ[G,X] π Y cover)
    (hπ : γ[G,U] ≫ π = snd G U ≫ π) :
    IsPullback (lift (G ◁ fst U X ≫ γ[G,U]) (G ◁ snd U X ≫ γ[G,X])).left
      (G ◁ fst U X).left (fst U X).left γ[G,U].left := by
  obtain ⟨hp,hi⟩ := (isAlgebraicAssociatedBundle_iff ..).mp h
  have hq := (Stacks.CategoryTheory.Over.isPullback_iff_left _ _ _ _ hp.w).mp hp
  have ht := (isPullback_whiskerLeft_snd_left G (fst U X)).paste_horiz hq
  have hc := congrArg Over.Hom.left hi
  have hb := congrArg Over.Hom.left hπ
  simp only [Over.comp_left] at hc hb
  rw [← hc, ← hb] at ht
  exact ht.of_right (by rw [← Over.comp_left, lift_fst, Over.comp_left]) hq

end HodgeAtoms
