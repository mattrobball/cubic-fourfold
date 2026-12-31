module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualPullbackIsoOfIso.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_difference_add_compose_chartwise.descent

/-!
# Pulling back maps from the dual of a module to conormal sheaves

A map from the dual of a finite locally free module on a chart of a stack to the conormal sheaf of a
closed immersion pulls back along Cartesian squares, and pulling back twice is pulling back along the
composite square.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Composites of morphisms of finite locally free sheaves over a composite pullback, on modules. -/
private theorem comp_pullback_hom {T'' T' T : Scheme.{u}} (f : T'' ⟶ T') (g : T' ⟶ T)
    {E : FiniteLocallyFreeSheaf T} {E' : FiniteLocallyFreeSheaf T'} {E'' : FiniteLocallyFreeSheaf T''}
    (s : (FiniteLocallyFreeSheaf.pullback g).obj E ⟶ E')
    (s' : (FiniteLocallyFreeSheaf.pullback f).obj E' ⟶ E'') :
    eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (f ≫ g) E).symm ≫
        (((FiniteLocallyFreeSheaf.pullbackComp f g).inv.app E ≫
          (FiniteLocallyFreeSheaf.pullback f).map s) ≫ s').hom =
      (Scheme.Modules.pullbackComp f g).inv.app E.obj ≫
        (Scheme.Modules.pullback f).map
          (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g E).symm ≫ s.hom) ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f E').symm ≫ s'.hom := by
  simp only [ObjectProperty.FullSubcategory.comp_hom, FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom,
    FiniteLocallyFreeSheaf.pullback_map_hom, Functor.map_comp, eqToHom_map, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- The comparison of the pullback of the dual of a module on a stack with the dual of its value, for a
composite of two arrows, is the composite of the two comparisons. -/
theorem dualPullbackIsoOfIso_trans_comp {Z : StackInGroupoids.{u}} (N : StackFiniteLocallyFreeModule Z)
    {x'' x' x : Pseudofunctor.CoGrothendieck Z.toSchPseudofunctor} (f : x'' ⟶ x') (g : x' ⟶ x) :
    (dualPullbackIsoOfIso (f.base ≫ g.base) (N.pullback x) (N.pullback x'')
        (stackFiniteLocallyFree_trans N (f ≫ g))).hom =
      (Scheme.Modules.pullbackComp f.base g.base).inv.app (N.pullback x).dual.obj ≫
        (Scheme.Modules.pullback f.base).map
          (dualPullbackIsoOfIso g.base (N.pullback x) (N.pullback x')
            (stackFiniteLocallyFree_trans N g)).hom ≫
          (dualPullbackIsoOfIso f.base (N.pullback x') (N.pullback x'')
            (stackFiniteLocallyFree_trans N f)).hom := by
  have h := congrArg (fun e => e.hom) (stackFiniteLocallyFree_dual_trans_comp N f g)
  have k := comp_pullback_hom f.base g.base
    ((FiniteLocallyFreeSheaf.pullbackDualIso g.base (N.pullback x)).hom ≫
      FiniteLocallyFreeSheaf.dualFunctor.map (stackFiniteLocallyFree_trans N g).inv.op)
    ((FiniteLocallyFreeSheaf.pullbackDualIso f.base (N.pullback x')).hom ≫
      FiniteLocallyFreeSheaf.dualFunctor.map (stackFiniteLocallyFree_trans N f).inv.op)
  rw [dualPullbackIsoOfIso_hom_map, dualPullbackIsoOfIso_hom_map, dualPullbackIsoOfIso_hom_map]
  refine Eq.trans ?_ k
  exact congrArg (fun m : _ ⟶ (N.pullback x'').dual => eqToHom _ ≫ m.hom) h

/-- The inverse comparisons of `dualPullbackIsoOfIso_trans_comp`. -/
private theorem dualPullbackIsoOfIso_trans_comp_inv {Z : StackInGroupoids.{u}}
    (N : StackFiniteLocallyFreeModule Z)
    {x'' x' x : Pseudofunctor.CoGrothendieck Z.toSchPseudofunctor} (f : x'' ⟶ x') (g : x' ⟶ x) :
    (dualPullbackIsoOfIso (f.base ≫ g.base) (N.pullback x) (N.pullback x'')
        (stackFiniteLocallyFree_trans N (f ≫ g))).inv =
      (dualPullbackIsoOfIso f.base (N.pullback x') (N.pullback x'')
          (stackFiniteLocallyFree_trans N f)).inv ≫
        (Scheme.Modules.pullback f.base).map
          (dualPullbackIsoOfIso g.base (N.pullback x) (N.pullback x')
            (stackFiniteLocallyFree_trans N g)).inv ≫
          (Scheme.Modules.pullbackComp f.base g.base).hom.app (N.pullback x).dual.obj := by
  have h := dualPullbackIsoOfIso_trans_comp N f g
  let e₁ := (Scheme.Modules.pullback f.base).mapIso
    (dualPullbackIsoOfIso g.base (N.pullback x) (N.pullback x') (stackFiniteLocallyFree_trans N g))
  let c := (Scheme.Modules.pullbackComp f.base g.base).app (N.pullback x).dual.obj
  have h' : dualPullbackIsoOfIso (f.base ≫ g.base) (N.pullback x) (N.pullback x'')
      (stackFiniteLocallyFree_trans N (f ≫ g)) = c.symm ≪≫ e₁ ≪≫
        dualPullbackIsoOfIso f.base (N.pullback x') (N.pullback x'')
          (stackFiniteLocallyFree_trans N f) := Iso.ext h
  exact (congrArg Iso.inv h').trans (Category.assoc _ _ _)

/-- **Pulling back twice.** The pullback of a map from the dual of a module to a conormal sheaf along a
composite of two Cartesian squares is the pullback of the pullback. -/
theorem dual_to_conormal_pullback_comp {Z : StackInGroupoids.{u}} (N : StackFiniteLocallyFreeModule Z)
    {x'' x' x : Pseudofunctor.CoGrothendieck Z.toSchPseudofunctor} (f : x'' ⟶ x') (g : x' ⟶ x)
    {T T' T'' : Scheme.{u}} {i : x.base ⟶ T} {i' : x'.base ⟶ T'} {i'' : x''.base ⟶ T''}
    [AlgebraicGeometry.IsClosedImmersion i] [AlgebraicGeometry.IsClosedImmersion i']
    [AlgebraicGeometry.IsClosedImmersion i''] {r : T' ⟶ T} {r' : T'' ⟶ T'}
    (sq : IsPullback i' g.base r i) (sq' : IsPullback i'' f.base r' i')
    (h : x'' ⟶ x) (hh : h = f ≫ g) {ρ : T'' ⟶ T} (hρ : ρ = r' ≫ r)
    (sq'' : IsPullback i'' h.base ρ i) (q : (N.pullback x).dual.obj ⟶ i.conormal.obj) :
    (dualPullbackIsoOfIso f.base (N.pullback x') (N.pullback x'')
        (stackFiniteLocallyFree_trans N f)).inv ≫
      (Scheme.Modules.pullback f.base).map
        ((dualPullbackIsoOfIso g.base (N.pullback x) (N.pullback x')
            (stackFiniteLocallyFree_trans N g)).inv ≫
          (Scheme.Modules.pullback g.base).map q ≫ conormalCartesianMap sq) ≫
        conormalCartesianMap sq' =
      (dualPullbackIsoOfIso h.base (N.pullback x) (N.pullback x'')
          (stackFiniteLocallyFree_trans N h)).inv ≫
        (Scheme.Modules.pullback h.base).map q ≫ conormalCartesianMap sq'' := by
  subst hh hρ
  have hc := conormalCartesianMap_pullback_addCompose sq sq'' sq' rfl
  have hc' : (Scheme.Modules.pullbackComp f.base g.base).hom.app i.conormal.obj ≫
      conormalCartesianMap sq'' =
        (Scheme.Modules.pullback f.base).map (conormalCartesianMap sq) ≫ conormalCartesianMap sq' := by
    refine Eq.trans ?_ hc
    refine congrArg (_ ≫ ·) ?_
    simp only [Scheme.Modules.pullbackCongr]
    exact (Category.id_comp _).symm
  have hn := (Scheme.Modules.pullbackComp f.base g.base).hom.naturality q
  refine Eq.symm ((congrArg (· ≫ _) (dualPullbackIsoOfIso_trans_comp_inv N f g)).trans ?_)
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  refine (Category.assoc _ _ _).trans ?_
  refine Eq.trans ?_ ((congrArg (· ≫ _) ((Scheme.Modules.pullback f.base).map_comp _ _)).trans
    (Category.assoc _ _ _)).symm
  refine congrArg (_ ≫ ·) ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn.symm).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hc').trans ?_)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    ((Scheme.Modules.pullback f.base).map_comp _ _).symm)

end HodgeAtoms.Stack
