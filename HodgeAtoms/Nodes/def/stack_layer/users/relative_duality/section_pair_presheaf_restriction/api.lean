module
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_presheaf_restriction
import all HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_presheaf_restriction
import StacksFrontier.AlgebraicGeometry.DeRham.RelativePoincareDuality.DeRhamTrace.GradedTargetChase
public section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
universe u
namespace HodgeAtoms.Stack
variable {X X' : StackInGroupoids.{u}} (g : X'.Hom X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
variable (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
variable {W W' : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor} (f : W' ⟶ W)
variable (s : (sectionPairPresheaf g V hX hX').obj (op W))
/-- Restriction composes the underlying algebraic-space maps. -/
theorem sectionPairPresheaf_map_fst : ((sectionPairPresheaf g V hX hX').map f.op s).1 = f.φ ≫ s.1 := by
  have hm := Stacks.CategoryTheory.Functor.heq_map (sectionPairPresheaf.eq_def g V hX hX')
    (rfl : op W = op W) (rfl : op W' = op W') (HEq.rfl : f.op ≍ f.op)
  have hm' := eq_of_heq hm
  rw [hm']
  rfl
/-- The pointwise two-cell of a restricted section pair. -/
theorem sectionPairPresheaf_map_snd_hom_app (T : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ)
    (x : (ofAlgSpace W'.V).toSchPseudofunctor.obj T) :
    HEq (((((sectionPairPresheaf g V hX hX').map f.op s).2.hom.as.app T).toNatTrans.app x))
      ((s.2.hom.as.app T).toNatTrans.app (ULift.up (Discrete.mk (f.φ.hom.app T.as x.down.as))) ≫
        (g.app T).toFunctor.map ((f.α T.as x.down.as).inv)) := by
  have hm := Stacks.CategoryTheory.Functor.heq_map (sectionPairPresheaf.eq_def g V hX hX')
    (rfl : op W = op W) (rfl : op W' = op W') (HEq.rfl : f.op ≍ f.op)
  have hm' := eq_of_heq hm
  rw [hm']
  rfl
/-- The inverse component of the two-cell of a restricted section pair. -/
theorem sectionPairPresheaf_map_snd_inv_app (T : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ)
    (x : (ofAlgSpace W'.V).toSchPseudofunctor.obj T) :
    HEq (((((sectionPairPresheaf g V hX hX').map f.op s).2.inv.as.app T).toNatTrans.app x))
      ((g.app T).toFunctor.map ((f.α T.as x.down.as).hom) ≫
        (s.2.inv.as.app T).toNatTrans.app (ULift.up (Discrete.mk (f.φ.hom.app T.as x.down.as)))) := by
  have hm := Stacks.CategoryTheory.Functor.heq_map (sectionPairPresheaf.eq_def g V hX hX')
    (rfl : op W = op W) (rfl : op W' = op W') (HEq.rfl : f.op ≍ f.op)
  have hm' := eq_of_heq hm
  rw [hm']
  rfl
end HodgeAtoms.Stack
