module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_presheaf_restriction.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The map into a Cartesian section pair induced by a change of base chart,
including its square of comparison arrows at every point. -/
theorem exists_chart_change_sectionPair {X Y : StackInGroupoids.{u}}
    (g : Y.Hom X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {V V' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    {W W' : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
    (s : (sectionPairPresheaf g V hX hY).obj (op W))
    (s' : (sectionPairPresheaf g V' hX hY).obj (op W'))
    (hs' : Function.Bijective (fun f : W ⟶ W' =>
      (sectionPairPresheaf g V' hX hY).map f.op s'))
    (a : V ⟶ V') :
    ∃! f : W ⟶ W',
      (sectionPairPresheaf g V' hX hY).map f.op s' =
        ((sectionPairFunctor g hX hY).map a).hom.app (op W) s ∧
      f.φ ≫ s'.1 = s.1 ≫ a.φ ∧
      ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : (ofAlgSpace W.V).toSchPseudofunctor.obj T),
        HEq ((g.app T).toFunctor.map (f.α T.as x.down.as).hom ≫
          (s'.2.inv.as.app T).toNatTrans.app ⟨⟨f.φ.hom.app T.as x.down.as⟩⟩)
          ((s.2.inv.as.app T).toNatTrans.app x ≫
            (a.α T.as (s.1.hom.app T.as x.down.as)).hom) := by
  let t := ((sectionPairFunctor g hX hY).map a).hom.app (op W) s
  obtain ⟨f, hf⟩ := hs'.2 t
  refine ⟨f, ⟨hf, ?_, ?_⟩, fun f' hf' => hs'.1 (hf'.1.trans hf.symm)⟩
  · exact (sectionPairPresheaf_map_fst g hX hY V' f s').symm.trans
      ((congrArg (fun y : (sectionPairPresheaf g V' hX hY).obj (op W) => y.1) hf).trans
        (sectionPairFunctor_map_fst g hX hY a W s))
  · intro T x
    have dep {u v : (sectionPairPresheaf g V' hX hY).obj (op W)} (h : u = v) :
        HEq ((u.2.inv.as.app T).toNatTrans.app x) ((v.2.inv.as.app T).toNatTrans.app x) := by
      cases h
      rfl
    refine (sectionPairPresheaf_map_snd_inv_app g hX hY V' f s' T x).symm.trans
      ((dep hf).trans ?_)
    have hi : (Cat.Hom.toNatIso {
          hom := t.2.hom.as.app T
          inv := t.2.inv.as.app T
          hom_inv_id := congrArg (fun m => m.as.app T) t.2.hom_inv_id
          inv_hom_id := congrArg (fun m => m.as.app T) t.2.inv_hom_id }).app x =
        (a.α T.as (s.1.hom.app T.as x.down.as)).symm ≪≫
          (Cat.Hom.toNatIso {
          hom := s.2.hom.as.app T
          inv := s.2.inv.as.app T
          hom_inv_id := congrArg (fun m => m.as.app T) s.2.hom_inv_id
          inv_hom_id := congrArg (fun m => m.as.app T) s.2.inv_hom_id }).app x :=
      Iso.ext (sectionPairFunctor_map_snd_hom_app g hX hY a W s T x)
    exact (congrArg Iso.inv hi).heq

end HodgeAtoms.Stack
