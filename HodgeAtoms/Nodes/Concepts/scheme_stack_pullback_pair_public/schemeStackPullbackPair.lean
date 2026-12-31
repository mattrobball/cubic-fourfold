module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_pullback
public import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPairApp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_pullback_public.cat_strongTrans_nat_comp_app
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_pullback_public.cat_strongTrans_nat_comp_ext
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_pullback_public.cat_strongTrans_nat_id_ext
public import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products_public.twoFibreProductMapComp_app
public import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products_public.twoFibreProductMapId_app
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory

namespace HodgeAtoms

universe u

attribute [local instance] CategoryTheory.uliftCategory


section Pair

variable {S : Scheme.{u}} {K F H : StackInGroupoids.{u}}
  {f : StackInGroupoids.Hom F (schemeStack S)}
  {g : StackInGroupoids.Hom H (schemeStack S)}
  (A : StackInGroupoids.Hom K F) (B : StackInGroupoids.Hom K H)
  (h : Pseudofunctor.StrongTrans.vcomp A f = Pseudofunctor.StrongTrans.vcomp B g)


/-- The strict pairing into the stack fibre product over a scheme. -/
def schemeStackPullbackPair : StackInGroupoids.Hom K (twoFibreProductStack f g) where
  app V := (schemeStackPullbackPairApp A B h V).toCatHom
  naturality {V W} v := Cat.Hom.isoMk (NatIso.ofComponents
    (fun x => CategoricalPullback.mkIso
      ((Cat.Hom.toNatIso (A.naturality v)).app x)
      ((Cat.Hom.toNatIso (B.naturality v)).app x) Discrete.hom_eq)
    (fun k => CategoricalPullback.hom_ext
      ((A.naturality v).hom.toNatTrans.naturality k)
      ((B.naturality v).hom.toNatTrans.naturality k)))
  naturality_naturality {V W v w} e := by
    obtain rfl := LocallyDiscrete.eq_of_hom e
    obtain rfl : e = 𝟙 _ := Subsingleton.elim _ _
    simp
  naturality_id V := cat_strongTrans_nat_id_ext _ _ _ (fun x => by
    apply CategoricalPullback.hom_ext
    · refine (CategoricalPullback.comp_fst _ _).trans ?_
      have hId := (twoFibreProductMapId_app.{u, u + 1} f g V.as
        ((schemeStackPullbackPairApp A B h V).obj x)).1
      exact (congrArg (_ ≫ ·) hId).trans (cat_strongTrans_nat_id_app A V x)
    · refine (CategoricalPullback.comp_snd _ _).trans ?_
      have hId := (twoFibreProductMapId_app.{u, u + 1} f g V.as
        ((schemeStackPullbackPairApp A B h V).obj x)).2.1
      exact (congrArg (_ ≫ ·) hId).trans (cat_strongTrans_nat_id_app B V x))
  naturality_comp {V W U} v w := cat_strongTrans_nat_comp_ext _ _ _ _ _ (fun x => by
    apply CategoricalPullback.hom_ext
    · refine (CategoricalPullback.comp_fst _ _).trans ?_
      have hComp := (twoFibreProductMapComp_app.{u, u + 1} f g v.as w.as
        ((schemeStackPullbackPairApp A B h V).obj x)).1
      refine (congrArg (_ ≫ ·) hComp).trans ((cat_strongTrans_nat_comp_app A v w x).trans ?_)
      symm
      exact (CategoricalPullback.comp_fst _ _).trans
        (congrArg (_ ≫ ·) (CategoricalPullback.comp_fst _ _))
    · refine (CategoricalPullback.comp_snd _ _).trans ?_
      have hComp := (twoFibreProductMapComp_app.{u, u + 1} f g v.as w.as
        ((schemeStackPullbackPairApp A B h V).obj x)).2.1
      refine (congrArg (_ ≫ ·) hComp).trans ((cat_strongTrans_nat_comp_app B v w x).trans ?_)
      symm
      exact (CategoricalPullback.comp_snd _ _).trans
        (congrArg (_ ≫ ·) (CategoricalPullback.comp_snd _ _)))



end Pair

end HodgeAtoms
