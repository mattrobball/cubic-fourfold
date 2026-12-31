module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.«5acaf1165906981cb1c4d238»

/-! # The refinement transitions of the torus-fixed diagram are faithful -/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

variable {S : Scheme.{u}} {T : Grp (Over S)}
  {X : FppfSliceStack S} {A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val}
  (D : TorusFixedDiagram X A) (U : Over S)

/-- Transporting a morphism along an equality of categories and back is heterogeneously
equal to the original morphism. -/
private theorem eqToHom_symm_map_eqToHom_map_heq {C Dd : Cat.{u, u + 1}} (h : C = Dd)
    {x y : C} (θ : x ⟶ y) :
    HEq ((eqToHom h.symm).toFunctor.map ((eqToHom h).toFunctor.map θ)) θ := by
  cases h
  exact HEq.rfl

/-- Applying a functor after transport along an equality of categories and back is
heterogeneously equal to applying it directly. -/
private theorem functor_map_eqToHom_symm_map_eqToHom_map_heq {C Dd : Cat.{u, u + 1}}
    (h : C = Dd) {E : Type*} [Category E] (F : C ⥤ E) {x y : C} (θ : x ⟶ y) :
    HEq (F.map ((eqToHom h.symm).toFunctor.map ((eqToHom h).toFunctor.map θ))) (F.map θ) := by
  cases h
  exact HEq.rfl

/-- The forgetful maps of the torus-fixed diagram are faithful on every fibre. -/
private theorem torusFixedForget_faithful (k : TorusReparametrizations T) (V : Over S)
    [LocallySmall.{u} (HomotopyFixedFiber k.overTarget A V)] :
    ((D.forget.leg k).hom.app ⟨op V⟩).toFunctor.Faithful := by
  have : (HomotopyFixedFiber.evaluate k.overTarget A V).Faithful :=
    homotopyFixedFiber_evaluate_faithful _ A X.property.1 V
  have hcomp : ((eqToHom (D.fiber_eq k V).symm).toFunctor ⋙
        ((D.forget.leg k).hom.app ⟨op V⟩).toFunctor ⋙
          actionFiberInclusion A V).Faithful := by
    rw [D.evaluate k V]
    refine ⟨fun {x y} φ ψ h => ?_⟩
    have h2 := (HomotopyFixedFiber.evaluate k.overTarget A V).map_injective h
    exact (ShrinkHoms.equivalence.{u} (HomotopyFixedFiber k.overTarget A V)).inverse.map_injective h2
  refine ⟨fun {x y} φ ψ h => ?_⟩
  have key : (eqToHom (D.fiber_eq k V)).toFunctor.map φ =
      (eqToHom (D.fiber_eq k V)).toFunctor.map ψ := by
    apply hcomp.map_injective
    simp only [Functor.comp_map]
    apply eq_of_heq
    have hmid : HEq ((((D.forget.leg k).hom.app ⟨op V⟩).toFunctor ⋙
          actionFiberInclusion A V).map φ)
        ((((D.forget.leg k).hom.app ⟨op V⟩).toFunctor ⋙ actionFiberInclusion A V).map ψ) := by
      have heq : (((D.forget.leg k).hom.app ⟨op V⟩).toFunctor ⋙
            actionFiberInclusion A V).map φ =
          (((D.forget.leg k).hom.app ⟨op V⟩).toFunctor ⋙ actionFiberInclusion A V).map ψ := by
        simp only [Functor.comp_map, h]
      rw [heq]
    exact (functor_map_eqToHom_symm_map_eqToHom_map_heq (D.fiber_eq k V)
      (((D.forget.leg k).hom.app ⟨op V⟩).toFunctor ⋙ actionFiberInclusion A V) φ).trans
      (hmid.trans
        (functor_map_eqToHom_symm_map_eqToHom_map_heq (D.fiber_eq k V)
          (((D.forget.leg k).hom.app ⟨op V⟩).toFunctor ⋙ actionFiberInclusion A V) ψ).symm)
  have key2 := congrArg ((eqToHom (D.fiber_eq k V).symm).toFunctor.map) key
  have hcc : HEq ((eqToHom (D.fiber_eq k V).symm).toFunctor.map
        ((eqToHom (D.fiber_eq k V)).toFunctor.map φ))
      ((eqToHom (D.fiber_eq k V).symm).toFunctor.map
        ((eqToHom (D.fiber_eq k V)).toFunctor.map ψ)) := by rw [key2]
  exact eq_of_heq ((eqToHom_symm_map_eqToHom_map_heq (D.fiber_eq k V) φ).symm.trans
    (hcc.trans (eqToHom_symm_map_eqToHom_map_heq (D.fiber_eq k V) ψ)))

/-- A refinement transition of the torus-fixed diagram is faithful on the fibre at `U`. -/
theorem torusFixedRefinement_faithful {i j : TorusReparametrizations T} (a : i ⟶ j) :
    ((D.diagram.map ⟨a⟩).hom.app ⟨op U⟩).toFunctor.Faithful := by
  have : (HomotopyFixedFiber.evaluate i.overTarget A U).Faithful :=
    homotopyFixedFiber_evaluate_faithful _ A X.property.1 U
  have : LocallySmall.{u} (HomotopyFixedFiber i.overTarget A U) :=
    locallySmall_of_faithful (HomotopyFixedFiber.evaluate i.overTarget A U)
  have hfi := torusFixedForget_faithful D i U
  have : (HomotopyFixedFiber.evaluate j.overTarget A U).Faithful :=
    homotopyFixedFiber_evaluate_faithful _ A X.property.1 U
  have : LocallySmall.{u} (HomotopyFixedFiber j.overTarget A U) :=
    locallySmall_of_faithful (HomotopyFixedFiber.evaluate j.overTarget A U)
  have hfj := torusFixedForget_faithful D j U
  refine ⟨fun {x y} φ ψ h => hfi.map_injective ?_⟩
  have hcomp : ((D.diagram.map ⟨a⟩ ≫ D.forget.leg j).hom.app ⟨op U⟩).toFunctor.map φ =
      ((D.diagram.map ⟨a⟩ ≫ D.forget.leg j).hom.app ⟨op U⟩).toFunctor.map ψ := by
    show (((D.diagram.map ⟨a⟩).hom.app ⟨op U⟩).toFunctor ⋙
        ((D.forget.leg j).hom.app ⟨op U⟩).toFunctor).map φ =
      (((D.diagram.map ⟨a⟩).hom.app ⟨op U⟩).toFunctor ⋙
        ((D.forget.leg j).hom.app ⟨op U⟩).toFunctor).map ψ
    simp only [Functor.comp_map, h]
  have e1 := ((D.forget.compare a).hom.hom.as.app ⟨op U⟩).toNatTrans.naturality φ
  have e2 := ((D.forget.compare a).hom.hom.as.app ⟨op U⟩).toNatTrans.naturality ψ
  rw [hcomp] at e1
  have : IsIso (((D.forget.compare a).hom.hom.as.app ⟨op U⟩).toNatTrans.app x) := by
    refine ⟨⟨((D.forget.compare a).inv).hom.as.app ⟨op U⟩ |>.toNatTrans.app x, ?_, ?_⟩⟩
    · exact congrArg (fun η => η.app x)
        (congrArg Cat.Hom₂.toNatTrans
          (congrArg (fun η => η.hom.as.app ⟨op U⟩) (D.forget.compare a).hom_inv_id))
    · exact congrArg (fun η => η.app x)
        (congrArg Cat.Hom₂.toNatTrans
          (congrArg (fun η => η.hom.as.app ⟨op U⟩) (D.forget.compare a).inv_hom_id))
  exact (cancel_epi (((D.forget.compare a).hom.hom.as.app ⟨op U⟩).toNatTrans.app x)).mp
    (e1.symm.trans e2)

end HodgeAtoms
