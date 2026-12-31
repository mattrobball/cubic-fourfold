module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_push_coefficient
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reducedImageFactorization
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.ResidueField
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.flat_proper_atlas_fibre_scheme_rep
public import HodgeAtoms.Nodes.def.stack_layer.representation_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_reduced_image_representable.representation_finite.representation_finite_transport.sup_fully_faithful
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

open Classical in
/-- The comparison morphism from the scheme fibre `C_t` of `C` over `UT` at
`fT c` to a representing scheme `TS` for the fibre of `UW` over `V` at the
lifted residue point, compatible with both projections. Step of
`cartesian_chart_lift_residue`. -/
@[blueprint "cartesian_chart_lift_residue_comparison"]
theorem cartesianChartLift_residue_comparison {K : Type u} [Field K]
    {X Y Y' : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hY' : IsDeligneMumford Y'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p)
    (g : StackOver.Hom Y' Y) (hg : IsFlatMorphismDMStacks g.left)
    (W : IntegralClosedSubstack X)
    (T : IntegralClosedSubstack Y')
    (UW : Scheme.{u})
    (aW : StackInGroupoids.Hom (schemeStack UW) W.W.toStack)
    (UT : Scheme.{u})
    (aT : StackInGroupoids.Hom (schemeStack UT) T.W.toStack)
    (C : Scheme.{u})
    (fW : C ⟶ UW) (fT : C ⟶ UT)
    (c : C)
    (rWT : StackInGroupoids.Hom (schemeStack C)
      (twoFibreProductStack
        ((W.W.inclusionOver X).left.vcomp p.left)
        ((T.W.inclusionOver Y').left.vcomp g.left)))
    (hcompatWTW : Nonempty (Pseudofunctor.StrongTrans.Modification
      (rWT.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        ((W.W.inclusionOver X).left.vcomp p.left)
        ((T.W.inclusionOver Y').left.vcomp g.left)))
      ((HodgeAtoms.schemeStackMap fW).vcomp aW)))
    (hcompatWTT : Nonempty (Pseudofunctor.StrongTrans.Modification
      (rWT.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        ((W.W.inclusionOver X).left.vcomp p.left)
        ((T.W.inclusionOver Y').left.vcomp g.left)))
      ((HodgeAtoms.schemeStackMap fT).vcomp aT)))
    (factor : StackOver.Hom (W.W.toStackOver X)
      ((Classical.choose (reducedImageFactorization hX hY p hp W)).W.toStackOver Y))
    (efac : Nonempty
      (((show W.W.toStack.toSchPseudofunctor ⟶
            (Classical.choose (reducedImageFactorization hX hY p hp W)).W.toStack.toSchPseudofunctor from
          factor.left) ≫
        (show (Classical.choose (reducedImageFactorization hX hY p hp W)).W.toStack.toSchPseudofunctor ⟶
            Y.X.toSchPseudofunctor from
          ((Classical.choose (reducedImageFactorization hX hY p hp W)).W.inclusionOver Y).left)) ≅
      (show W.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          (W.W.inclusionOver X).left) ≫
        (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from p.left)))
    (rV : StackInGroupoids.Hom
      (schemeStack (Spec (UT.residueField (fT c))))
      (Classical.choose (reducedImageFactorization hX hY p hp W)).W.toStack)
    (cell : Nonempty (Pseudofunctor.StrongTrans.Modification
      (rV.vcomp
        ((Classical.choose (reducedImageFactorization hX hY p hp W)).W.inclusionOver Y).left)
      ((((HodgeAtoms.schemeStackMap (UT.fromSpecResidueField (fT c))).vcomp aT).vcomp
          (T.W.inclusionOver Y').left).vcomp g.left)))
    (R : SpaceRep (aW.vcomp factor.left) rV) (TS : Scheme.{u})
    (e : yoneda.obj TS ≅ R.space) (hTS : TS ⟶ UW)
    (gTS : TS ⟶ Spec (UT.residueField (fT c)))
    (hh : yoneda.map hTS = e.hom ≫ R.toSource)
    (hg : yoneda.map gTS = e.hom ≫ R.toBase) :
    ∃ θ : Limits.pullback fT (UT.fromSpecResidueField (fT c)) ⟶ TS,
      θ ≫ hTS = Limits.pullback.fst fT (UT.fromSpecResidueField (fT c)) ≫ fW ∧
      θ ≫ gTS = Limits.pullback.snd fT (UT.fromSpecResidueField (fT c)) := by
  set Ct : Scheme.{u} := Limits.pullback fT (UT.fromSpecResidueField (fT c)) with hCt
  set φ1 : Ct ⟶ C := Limits.pullback.fst fT (UT.fromSpecResidueField (fT c)) with hφ1
  set φ2 : Ct ⟶ Spec (UT.residueField (fT c)) :=
    Limits.pullback.snd fT (UT.fromSpecResidueField (fT c)) with hφ2
  have hcond : φ1 ≫ fT = φ2 ≫ UT.fromSpecResidueField (fT c) :=
    Limits.pullback.condition
  have eV : Nonempty (((aW.vcomp factor.left).app ⟨op Ct⟩).toFunctor.obj
        (ULift.up (Discrete.mk (φ1 ≫ fW))) ≅
      (rV.app ⟨op Ct⟩).toFunctor.obj (ULift.up (Discrete.mk φ2))) := by
    obtain ⟨μW⟩ := hcompatWTW
    obtain ⟨μT⟩ := hcompatWTT
    obtain ⟨μcell⟩ := cell
    obtain ⟨efacIso⟩ := efac
    haveI : IsGroupoid (W.W.toStack.toSchPseudofunctor.obj ⟨op Ct⟩) :=
      W.W.toStack.isGroupoid Ct
    haveI : IsGroupoid (T.W.toStack.toSchPseudofunctor.obj ⟨op Ct⟩) :=
      T.W.toStack.isGroupoid Ct
    haveI : IsGroupoid (Y.X.toSchPseudofunctor.obj ⟨op Ct⟩) :=
      Y.X.isGroupoid Ct
    let α : StackInGroupoids.Hom W.W.toStack Y.X :=
      (show W.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
        (W.W.inclusionOver X).left).vcomp
        (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from p.left)
    let β : StackInGroupoids.Hom T.W.toStack Y.X :=
      (show T.W.toStack.toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor from
        (T.W.inclusionOver Y').left).vcomp
        (show Y'.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from g.left)
    let inclV : StackInGroupoids.Hom
        (Classical.choose (reducedImageFactorization hX hY p hp W)).W.toStack Y.X :=
      (show (Classical.choose (reducedImageFactorization hX hY p hp W)).W.toStack.toSchPseudofunctor ⟶
          Y.X.toSchPseudofunctor from
        ((Classical.choose (reducedImageFactorization hX hY p hp W)).W.inclusionOver Y).left)
    let z : CategoryTheory.Limits.CategoricalPullback
        (α.app ⟨op Ct⟩).toFunctor (β.app ⟨op Ct⟩).toFunctor :=
      (rWT.app ⟨op Ct⟩).toFunctor.obj (ULift.up (Discrete.mk φ1))
    have mW : ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} α β).app ⟨op Ct⟩).toFunctor.obj z ⟶
        (aW.app ⟨op Ct⟩).toFunctor.obj (ULift.up (Discrete.mk (φ1 ≫ fW))) :=
      (μW.app ⟨op Ct⟩).toNatTrans.app (ULift.up (Discrete.mk φ1))
    have mT : ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} α β).app ⟨op Ct⟩).toFunctor.obj z ⟶
        (aT.app ⟨op Ct⟩).toFunctor.obj (ULift.up (Discrete.mk (φ1 ≫ fT))) :=
      (μT.app ⟨op Ct⟩).toNatTrans.app (ULift.up (Discrete.mk φ1))
    let mTiso : ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} α β).app ⟨op Ct⟩).toFunctor.obj z ≅
        (aT.app ⟨op Ct⟩).toFunctor.obj (ULift.up (Discrete.mk (φ1 ≫ fT))) :=
      @asIso _ _ _ _ mT (IsGroupoid.all_isIso mT)
    have mcell : (inclV.app ⟨op Ct⟩).toFunctor.obj
          ((rV.app ⟨op Ct⟩).toFunctor.obj (ULift.up (Discrete.mk φ2))) ⟶
        (β.app ⟨op Ct⟩).toFunctor.obj
          ((aT.app ⟨op Ct⟩).toFunctor.obj
            (ULift.up (Discrete.mk (φ2 ≫ UT.fromSpecResidueField (fT c))))) :=
      (μcell.app ⟨op Ct⟩).toNatTrans.app (ULift.up (Discrete.mk φ2))
    have mfacInv : (α.app ⟨op Ct⟩).toFunctor.obj
          ((aW.app ⟨op Ct⟩).toFunctor.obj (ULift.up (Discrete.mk (φ1 ≫ fW)))) ⟶
        (inclV.app ⟨op Ct⟩).toFunctor.obj
          (((aW.vcomp factor.left).app ⟨op Ct⟩).toFunctor.obj
            (ULift.up (Discrete.mk (φ1 ≫ fW)))) :=
      (efacIso.inv.as.app ⟨op Ct⟩).toNatTrans.app
        ((aW.app ⟨op Ct⟩).toFunctor.obj (ULift.up (Discrete.mk (φ1 ≫ fW))))
    have step1 : (inclV.app ⟨op Ct⟩).toFunctor.obj
          (((aW.vcomp factor.left).app ⟨op Ct⟩).toFunctor.obj
            (ULift.up (Discrete.mk (φ1 ≫ fW)))) ≅
        (α.app ⟨op Ct⟩).toFunctor.obj
          ((aW.app ⟨op Ct⟩).toFunctor.obj (ULift.up (Discrete.mk (φ1 ≫ fW)))) :=
      (asIso mfacInv).symm
    have step2 : (α.app ⟨op Ct⟩).toFunctor.obj
          ((aW.app ⟨op Ct⟩).toFunctor.obj (ULift.up (Discrete.mk (φ1 ≫ fW)))) ≅
        (α.app ⟨op Ct⟩).toFunctor.obj z.fst :=
      ((α.app ⟨op Ct⟩).toFunctor.mapIso (asIso mW)).symm
    have step3 : (α.app ⟨op Ct⟩).toFunctor.obj z.fst ≅
        (β.app ⟨op Ct⟩).toFunctor.obj z.snd := z.iso
    have step4 : (β.app ⟨op Ct⟩).toFunctor.obj z.snd ≅
        (β.app ⟨op Ct⟩).toFunctor.obj
          ((aT.app ⟨op Ct⟩).toFunctor.obj
            (ULift.up (Discrete.mk (φ2 ≫ UT.fromSpecResidueField (fT c))))) :=
      (β.app ⟨op Ct⟩).toFunctor.mapIso mTiso ≪≫
        eqToIso (congrArg (fun m : Ct ⟶ UT =>
          (β.app ⟨op Ct⟩).toFunctor.obj
            ((aT.app ⟨op Ct⟩).toFunctor.obj (ULift.up (Discrete.mk m)))) hcond)
    have step5 : (β.app ⟨op Ct⟩).toFunctor.obj
          ((aT.app ⟨op Ct⟩).toFunctor.obj
            (ULift.up (Discrete.mk (φ2 ≫ UT.fromSpecResidueField (fT c))))) ≅
        (inclV.app ⟨op Ct⟩).toFunctor.obj
          ((rV.app ⟨op Ct⟩).toFunctor.obj (ULift.up (Discrete.mk φ2))) :=
      (asIso mcell).symm
    exact ⟨(closedSubstack_inclusionOver_fullyFaithful Y
      (Classical.choose (reducedImageFactorization hX hY p hp W)).W (op Ct)).preimageIso
      (step1 ≪≫ step2 ≪≫ step3 ≪≫ step4 ≪≫ step5)⟩
  obtain ⟨eV⟩ := eV
  let pt : CategoryTheory.Limits.CategoricalPullback ((aW.vcomp factor.left).app ⟨op Ct⟩).toFunctor
      (rV.app ⟨op Ct⟩).toFunctor :=
    ⟨ULift.up (Discrete.mk (φ1 ≫ fW)), ULift.up (Discrete.mk φ2), eV⟩
  let y : R.space.obj (op Ct) := R.pointOf pt
  have e2 := R.pointOf_eq_iff.mp (R.pointOf_objOf y).symm
  obtain ⟨e2⟩ := e2
  have hfst : (R.objOf y).fst = ULift.up (Discrete.mk (φ1 ≫ fW)) := by
    have h1 := hom_eq (yoneda.obj UW) e2.hom.fst
    exact congrArg (fun m : Ct ⟶ UW => ULift.up (Discrete.mk m)) h1.symm
  have hsnd : (R.objOf y).snd = ULift.up (Discrete.mk φ2) := by
    have h1 := hom_eq (yoneda.obj (Spec (UT.residueField (fT c)))) e2.hom.snd
    exact congrArg (fun m : Ct ⟶ Spec (UT.residueField (fT c)) =>
      ULift.up (Discrete.mk m)) h1.symm
  have hsrc : R.toSource.app (op Ct) y = φ1 ≫ fW :=
    (SpaceRep.toSource_app R (op Ct) y).trans
      (congrArg (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj UW) (op Ct))
        ((congrArg CategoryTheory.Limits.CategoricalPullback.fst
          (SpaceRep.objOf_eq R y).symm).trans hfst))
  have hbase : R.toBase.app (op Ct) y = φ2 :=
    (SpaceRep.toBase_app R (op Ct) y).trans
      (congrArg (Pseudofunctor.ofPresheaf.objEquiv
        (P := yoneda.obj (Spec (UT.residueField (fT c)))) (op Ct)) hsnd)
  refine ⟨yoneda.preimage ((yonedaEquiv.symm y) ≫ e.inv), ?_, ?_⟩
  · apply yoneda.map_injective
    have hcomp : yoneda.map (yoneda.preimage ((yonedaEquiv.symm y) ≫ e.inv) ≫ hTS) =
        yonedaEquiv.symm y ≫ R.toSource := by
      rw [yoneda.map_comp, yoneda.map_preimage, hh, Category.assoc,
        ← Category.assoc e.inv e.hom R.toSource, Iso.inv_hom_id, Category.id_comp]
    rw [hcomp]
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map, Equiv.apply_symm_apply]
    exact hsrc
  · apply yoneda.map_injective
    have hcomp : yoneda.map (yoneda.preimage ((yonedaEquiv.symm y) ≫ e.inv) ≫ gTS) =
        yonedaEquiv.symm y ≫ R.toBase := by
      rw [yoneda.map_comp, yoneda.map_preimage, hg, Category.assoc,
        ← Category.assoc e.inv e.hom R.toBase, Iso.inv_hom_id, Category.id_comp]
    rw [hcomp]
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map, Equiv.apply_symm_apply]
    exact hbase

end HodgeAtoms.Stack
