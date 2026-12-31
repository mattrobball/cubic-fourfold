module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.stack_identity_representable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_diagram_public.relativeCechAlgebraicSpaceModels
import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import TauCeti.CategoryTheory.Sites.Descent.Discrete
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint.api

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- A map of source and target Čech levels whose first projection is the
source augmentation followed by `f` and whose second projection is the
indexed chart map, carrying the lift isomorphisms by the chart comparison,
gives the level-`n` presentation map on algebraic-space models. -/
@[blueprint "cech_level_chart_map_eq_model"]
theorem cechLevel_chartMap_eq_model
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (hX : IsAlgebraicStack X) (hS : IsAlgebraicStack S)
    (A : RelativeDmCotangentPresentation f) (n : SemiSimplexCategoryᵒᵖ)
    (c : (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 X.toSchPseudofunctor) A.source.map).obj ⟨n⟩ ⟶
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 S.toSchPseudofunctor) A.base.map).obj ⟨n⟩)
    (hc1 : c ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          ((𝟙 S.toSchPseudofunctor) ≫ relativeCechPowerDiagonal
            (Fin (n.unop.len + 1)) S.toSchPseudofunctor)
          (relativeCechPowerHom (Fin (n.unop.len + 1)) A.base.map) ≅
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          ((𝟙 X.toSchPseudofunctor) ≫ relativeCechPowerDiagonal
            (Fin (n.unop.len + 1)) X.toSchPseudofunctor)
          (relativeCechPowerHom (Fin (n.unop.len + 1)) A.source.map) ≫ f)
    (hc2 : c ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          ((𝟙 S.toSchPseudofunctor) ≫ relativeCechPowerDiagonal
            (Fin (n.unop.len + 1)) S.toSchPseudofunctor)
          (relativeCechPowerHom (Fin (n.unop.len + 1)) A.base.map) ≅
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          ((𝟙 X.toSchPseudofunctor) ≫ relativeCechPowerDiagonal
            (Fin (n.unop.len + 1)) X.toSchPseudofunctor)
          (relativeCechPowerHom (Fin (n.unop.len + 1)) A.source.map) ≫
        relativeCechPowerHom (Fin (n.unop.len + 1))
          (HodgeAtoms.Stack.ofPresheafHom (yoneda.map A.chartMap)))
    (hpoints : ∀ (W : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (x : (relativeCechLevel.{u + 1, u, u, u + 1} (Fin (n.unop.len + 1))
          (𝟙 X.toSchPseudofunctor) A.source.map).obj W),
        Nonempty ((c.app W).toFunctor.obj x ≅
          relativeCechSquarePoint.{u + 1, u, u, u + 1}
            (f := 𝟙 S.toSchPseudofunctor) (f' := 𝟙 X.toSchPseudofunctor)
            (h := f) (h' := f) (t := A.base.map) (t' := A.source.map)
            (b := HodgeAtoms.Stack.ofPresheafHom (yoneda.map A.chartMap))
            ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
              (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm)
            A.chartComm (Fin (n.unop.len + 1)) W x)) :
    Nonempty (((relativeCechAlgebraicSpaceModels hX (𝟙 X.toSchPseudofunctor)
          (stackIdentity_isRepresentable X) A.source n).1.2.inv ≫ c) ≫
        (relativeCechAlgebraicSpaceModels hS (𝟙 S.toSchPseudofunctor)
          (stackIdentity_isRepresentable S) A.base n).1.2.hom ≅
      HodgeAtoms.Stack.ofPresheafHom
        ((relativeCechSquareSourceMap hS hX (𝟙 S.toSchPseudofunctor)
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable S)
          (stackIdentity_isRepresentable X) f f
          ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
            (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm)
          A.base A.source A.chartMap A.chartComm).app n).hom) := by
  obtain ⟨q, hq⟩ := relativeCechSquareSourceMap_hasPoints hS hX
    (𝟙 S.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor)
    (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable X) f f
    ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm)
    A.base A.source A.chartMap A.chartComm
  set Es := (relativeCechAlgebraicSpaceModels hX (𝟙 X.toSchPseudofunctor)
    (stackIdentity_isRepresentable X) A.source n).1.2 with hEs
  set Et := (relativeCechAlgebraicSpaceModels hS (𝟙 S.toSchPseudofunctor)
    (stackIdentity_isRepresentable S) A.base n).1.2 with hEt
  set p := relativeCechSquareSourceMap hS hX (𝟙 S.toSchPseudofunctor)
    (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable S)
    (stackIdentity_isRepresentable X) f f
    ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm)
    A.base A.source A.chartMap A.chartComm with hp
  refine ⟨Pseudofunctor.StrongTrans.isoMk (fun a => ?_) ?_⟩
  · obtain ⟨W⟩ := a
    refine Cat.Hom.isoMk (NatIso.ofComponents (fun z => ?_)
      (fun _ => @Subsingleton.elim _
        ((Pseudofunctor.isDiscrete_ofPresheaf_obj.{u + 1}
          (AlgSpace.toPresheaf.obj
            (relativeCechAlgebraicSpaceModels hS (𝟙 S.toSchPseudofunctor)
              (stackIdentity_isRepresentable S) A.base n).1.1) ⟨W⟩).subsingleton _ _) _ _))
    · obtain ⟨⟨x⟩⟩ := z
      let y := (Es.inv.app ⟨W⟩).toFunctor.obj ⟨⟨x⟩⟩
      have h1 := (hpoints ⟨W⟩ y).some
      have h2 := (relativeCechSquareSourceHasPointsAtForStacks_iff.mp
        ((relativeCechSquareHasPoints_iff.mp hq n W).1) x).some
      have e1 := Pseudofunctor.ofPresheaf.eq_of_hom
        ((Et.hom.app ⟨W⟩).toFunctor.mapIso h1).hom
      have e2 := Pseudofunctor.ofPresheaf.eq_of_hom
        ((Et.hom.app ⟨W⟩).toFunctor.mapIso h2).hom
      have e3 := Pseudofunctor.ofPresheaf.eq_of_hom
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp Et.counit ⟨W⟩)).app
          ⟨⟨(p.app n).hom.app W x⟩⟩).hom
      have hpt : Pseudofunctor.ofPresheaf.objEquiv W
            ((((Es.inv ≫ c) ≫ Et.hom).app ⟨W⟩).toFunctor.obj ⟨⟨x⟩⟩)
          = (p.app n).hom.app W x :=
        e1.trans (e2.symm.trans e3)
      exact Pseudofunctor.ofPresheaf.isoMk (hpt.trans
        (Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj.{u + 1, u, u, u + 1}
          (p.app n).hom ⟨⟨x⟩⟩).symm)
  · intro a b k
    ext z
    exact Subsingleton.elim _ _

end HodgeAtoms.Stack
