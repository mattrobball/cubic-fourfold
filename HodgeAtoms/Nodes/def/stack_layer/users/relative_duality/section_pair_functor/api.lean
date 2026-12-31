module

public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor
import all HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor
import StacksFrontier.AlgebraicGeometry.DeRham.RelativePoincareDuality.DeRhamTrace.GradedTargetChase

public section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
universe u
namespace HodgeAtoms.Stack

/-- The section-pair functor acts on chart morphisms by postcomposition. -/
theorem sectionPairFunctor_map_eq {X X' : StackInGroupoids.{u}}
    (g : X'.Hom X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    {V V' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (a : V ⟶ V') :
    (sectionPairFunctor g hX hX').map a = sectionPairPostcomposition g a hX hX' := by
  have hm : HEq ((sectionPairFunctor g hX hX').map a) (sectionPairPostcomposition g a hX hX') := by
    exact Stacks.CategoryTheory.Functor.heq_map (sectionPairFunctor.eq_def g hX hX') rfl rfl (HEq.rfl)
  exact eq_of_heq hm

/-- Postcomposition of a section pair composes its algebraic-space maps. -/
theorem sectionPairFunctor_map_fst {X X' : StackInGroupoids.{u}}
    (g : X'.Hom X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    {V V' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (a : V ⟶ V')
    (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (s : (sectionPairPresheaf g V hX hX').obj (op W)) :
    (((sectionPairFunctor g hX hX').map a).hom.app (op W) s).1 = s.1 ≫ a.φ := by
  rw [sectionPairFunctor_map_eq]
  simp only [sectionPairPostcomposition.eq_def, ObjectProperty.homMk_hom]
  rfl

/-- The pointwise two-cell of a postcomposed section pair. -/
theorem sectionPairFunctor_map_snd_hom_app {X X' : StackInGroupoids.{u}}
    (g : X'.Hom X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    {V V' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (a : V ⟶ V')
    (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (s : (sectionPairPresheaf g V hX hX').obj (op W))
    (T : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ)
    (x : (ofAlgSpace W.V).toSchPseudofunctor.obj T) :
    (((((sectionPairFunctor g hX hX').map a).hom.app (op W) s).2.hom.as.app T).toNatTrans.app x) =
      (a.α T.as (s.1.hom.app T.as x.down.as)).inv ≫ (s.2.hom.as.app T).toNatTrans.app x := by
  have hp := congrArg (fun f : (sectionPairFunctor g hX hX').obj V ⟶
      (sectionPairFunctor g hX hX').obj V' => f.hom.app (op W) s)
    (sectionPairFunctor_map_eq g hX hX' a)
  have hs : HEq ((((sectionPairFunctor g hX hX').map a).hom.app (op W) s).2)
      (((sectionPairPostcomposition g a hX hX').hom.app (op W) s).2) := by
    cases hp
    exact HEq.rfl
  have hc : HEq (((((sectionPairFunctor g hX hX').map a).hom.app (op W) s).2.hom.as.app T).toNatTrans.app x)
      (((((sectionPairPostcomposition g a hX hX').hom.app (op W) s).2.hom.as.app T).toNatTrans.app x)) := by
    cases hs
    exact HEq.rfl
  have hp2 : HEq (((((sectionPairPostcomposition g a hX hX').hom.app (op W) s).2.hom.as.app T).toNatTrans.app x))
      ((a.α T.as (s.1.hom.app T.as x.down.as)).inv ≫ (s.2.hom.as.app T).toNatTrans.app x) := by
    rw [sectionPairPostcomposition.eq_def]
    rfl
  exact eq_of_heq (hc.trans hp2)

end HodgeAtoms.Stack
