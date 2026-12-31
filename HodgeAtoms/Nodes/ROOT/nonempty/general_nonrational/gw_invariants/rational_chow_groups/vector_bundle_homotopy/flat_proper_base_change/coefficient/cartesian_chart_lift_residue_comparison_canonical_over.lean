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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.twoFibreProductCompMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.cartesian_chart_lift_residue_comparison_etale
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import TauCeti.CategoryTheory.Sites.Descent.Yoneda
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_reduced_image_representable.representation_finite.representation_finite_transport.sup_fully_faithful
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.twoFibreProductCompMap.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Lift a specified cell out of a scheme through a fibrewise fully faithful inclusion. -/
private theorem residueCellDescent {D : Scheme.{u}} {V Y : StackInGroupoids.{u}}
    (i : V.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (ff : (i.app ⟨op D⟩).toFunctor.FullyFaithful)
    (l r : (schemeStack D).toSchPseudofunctor ⟶ V.toSchPseudofunctor)
    (m : Pseudofunctor.StrongTrans.Modification (l ≫ i) (r ≫ i)) :
    ∃ j : l ≅ r, (j.hom ▷ i).as = m := by
  let F := (Pseudofunctor.yonedaEquiv.{u + 1} V.toSchPseudofunctor D).fullyFaithfulFunctor
  let G := (Pseudofunctor.yonedaEquiv.{u + 1} Y.toSchPseudofunctor D).fullyFaithfulFunctor
  let k := (Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj D) (op D)).symm (𝟙 D)
  have : IsGroupoid (Y.toSchPseudofunctor.obj ⟨op D⟩) := Y.isGroupoid D
  let a := (l.app ⟨op D⟩).toFunctor.obj k
  let b := (r.app ⟨op D⟩).toFunctor.obj k
  let n : (i.app ⟨op D⟩).toFunctor.obj a ⟶ (i.app ⟨op D⟩).toFunctor.obj b :=
    (m.app ⟨op D⟩).toNatTrans.app k
  let j := ff.preimageIso (X := a) (Y := b) (asIso n)
  let J := F.preimageIso (X := l) (Y := r) j
  refine ⟨J, ?_⟩
  have he : J.hom ▷ i = Pseudofunctor.StrongTrans.Hom.of m := by
    apply G.map_injective
    exact (congrArg (i.app ⟨op D⟩).toFunctor.map
      (F.map_preimage (X := l) (Y := r) j.hom)).trans (ff.map_preimage (X := a) (Y := b) n)
  exact congrArg (fun z => z.as) he

/-- Two maps into a represented product are isomorphic when they give the same
point. Pull back the universal object before comparing at the identity. -/
private theorem residueComparisonModification {U S D B : Scheme.{u}} {V : StackInGroupoids.{u}}
    (a : StackInGroupoids.Hom (schemeStack U) V)
    (b : StackInGroupoids.Hom (schemeStack S) V)
    (R : SpaceRep a b) (e : yoneda.obj B ≅ R.space)
    (t : StackInGroupoids.Hom (schemeStack B) (twoFibreProductStack a b))
    (r : StackInGroupoids.Hom (schemeStack D) (twoFibreProductStack a b)) (θ : D ⟶ B)
    (ht : e.hom.app (op B) (𝟙 B) =
      R.pointOf ((t.app ⟨op B⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 B)))))
    (hr : e.hom.app (op D) θ =
      R.pointOf ((r.app ⟨op D⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 D))))) :
    Nonempty (Pseudofunctor.StrongTrans.Modification ((HodgeAtoms.schemeStackMap θ).vcomp t) r) := by
  let k := (Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj D) (op D)).symm (𝟙 D)
  let j := (Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj B) (op B)).symm (𝟙 B)
  let z := (t.app ⟨op B⟩).toFunctor.obj j
  have hn : R.space.map θ.op (e.hom.app (op B) (𝟙 B)) = e.hom.app (op D) θ := by
    exact (NatTrans.naturality_apply e.hom θ.op (𝟙 B)).symm.trans
      (congrArg (e.hom.app (op D)) (Category.comp_id θ))
  have hobj : ((HodgeAtoms.schemeStackMap θ).app ⟨op D⟩).toFunctor.obj k =
      ((schemeStack B).toSchPseudofunctor.map θ.op.toLoc).toFunctor.obj j := by
    dsimp only [k]
    rw [schemeStackMap_app_obj_point θ (b := op D), Category.id_comp]
    exact Pseudofunctor.eq_map_obj_ofPresheaf_objEquiv_symm_id B (Y := ⟨op D⟩)
      ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj B) (op D)).symm θ)
  have hpt : R.pointOf ((t.app ⟨op D⟩).toFunctor.obj
        (((HodgeAtoms.schemeStackMap θ).app ⟨op D⟩).toFunctor.obj k)) =
      R.pointOf ((r.app ⟨op D⟩).toFunctor.obj k) := by
    rw [hobj]
    have hres := R.pointOf_restrict θ.op z
    exact (R.pointOf_eq_iff.mpr ⟨(Cat.Hom.toNatIso (t.naturality θ.op.toLoc)).app j⟩).trans
      (hres.trans ((congrArg (R.space.map θ.op) ht.symm).trans (hn.trans hr)))
  obtain ⟨iso⟩ := R.pointOf_eq_iff.mp hpt
  let F := (Pseudofunctor.yonedaEquiv.{u + 1}
    (twoFibreProductStack a b).toSchPseudofunctor D).fullyFaithfulFunctor
  exact ⟨(F.preimageIso (X := (HodgeAtoms.schemeStackMap θ).vcomp t) (Y := r) iso).hom.as⟩

open Classical in
/-- Let `C_t` be the scheme fibre of `fT` at `fT c`. Canonical lifts of `C_t` and
`TS` into the 2-fibre product `Z` of `UW` through
the factorisation with `Spec κ(fT c)` over `V`, together with the comparison
`θ : C_t ⟶ TS` transported from the lift of `C_t` through the representing
equivalence, so that `θ` then `tsLift` is isomorphic to `rCt` over `Z`. The lift
of `C_t` is by lifting `rWT` to `W ×_Y UT` using the `T`-leg comparison,
base-changing to `E = W ×_V Spec κ(fT c)`, then lifting through the base
change `Z ⟶ E` of `aW` using `fW`. Step of `cartesian_chart_lift_residue`. -/
@[blueprint "cartesian_chart_lift_residue_comparison_canonical_over"]
theorem cartesianChartLift_residue_comparison_canonical_over {K : Type u} [Field K]
    {X Y Y' : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (_hY' : IsDeligneMumford Y'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p)
    (g : StackOver.Hom Y' Y) (_hg : IsFlatMorphismDMStacks g.left)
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
    ∃ (σ : StackInGroupoids.Hom
        (schemeStack (Limits.pullback fT (UT.fromSpecResidueField (fT c))))
        (twoFibreProductStack factor.left rV))
      (rCt : StackInGroupoids.Hom
        (schemeStack (Limits.pullback fT (UT.fromSpecResidueField (fT c))))
        (twoFibreProductStack (aW.vcomp factor.left) rV))
      (tsLift : StackInGroupoids.Hom (schemeStack TS)
        (twoFibreProductStack (aW.vcomp factor.left) rV))
      (θ : Limits.pullback fT (UT.fromSpecResidueField (fT c)) ⟶ TS)
      (eσ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack (Limits.pullback fT (UT.fromSpecResidueField (fT c)))).toSchPseudofunctor)
          (G := (Classical.choose (reducedImageFactorization hX hY p hp W)).W.toStack.toSchPseudofunctor))
        (((HodgeAtoms.schemeStackMap
            (Limits.pullback.fst fT (UT.fromSpecResidueField (fT c)) ≫ fW)).vcomp aW).vcomp
          factor.left)
        ((HodgeAtoms.schemeStackMap
            (Limits.pullback.snd fT (UT.fromSpecResidueField (fT c)))).vcomp rV))
      (ets : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack TS).toSchPseudofunctor)
          (G := (Classical.choose (reducedImageFactorization hX hY p hp W)).W.toStack.toSchPseudofunctor))
        ((HodgeAtoms.schemeStackMap hTS).vcomp (aW.vcomp factor.left))
        ((HodgeAtoms.schemeStackMap gTS).vcomp rV)),
      (θ ≫ hTS = Limits.pullback.fst fT (UT.fromSpecResidueField (fT c)) ≫ fW) ∧
      (θ ≫ gTS = Limits.pullback.snd fT (UT.fromSpecResidueField (fT c))) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        ((HodgeAtoms.schemeStackMap θ).vcomp tsLift) rCt) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (σ.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} factor.left rV))
        ((HodgeAtoms.schemeStackMap
          (Limits.pullback.fst fT (UT.fromSpecResidueField (fT c)) ≫ fW)).vcomp aW)) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (σ.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} factor.left rV))
        (HodgeAtoms.schemeStackMap
          (Limits.pullback.snd fT (UT.fromSpecResidueField (fT c))))) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (rCt.vcomp (twoFibreProductCompMap aW factor.left rV)) σ) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (rCt.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          (aW.vcomp factor.left) rV))
        (HodgeAtoms.schemeStackMap
          (Limits.pullback.fst fT (UT.fromSpecResidueField (fT c)) ≫ fW))) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (rCt.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (aW.vcomp factor.left) rV))
        (HodgeAtoms.schemeStackMap
          (Limits.pullback.snd fT (UT.fromSpecResidueField (fT c))))) ∧
        (eσ.hom ▷ (show (Classical.choose (reducedImageFactorization hX hY p hp W)).W.toStack.toSchPseudofunctor ⟶
          Y.X.toSchPseudofunctor from
          ((Classical.choose (reducedImageFactorization hX hY p hp W)).W.inclusionOver Y).left)).as =
          cartesianChartTransportedCellAux hX hY p hp g W T UW aW UT aT C fW fT c rWT
            hcompatWTW.some hcompatWTT.some factor efac.some rV cell.some ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification σ
          (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} factor.left rV
            ((HodgeAtoms.schemeStackMap
              (Limits.pullback.fst fT (UT.fromSpecResidueField (fT c)) ≫ fW)).vcomp aW)
            (HodgeAtoms.schemeStackMap
              (Limits.pullback.snd fT (UT.fromSpecResidueField (fT c)))) eσ)) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (tsLift.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          (aW.vcomp factor.left) rV))
        (HodgeAtoms.schemeStackMap hTS)) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (tsLift.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (aW.vcomp factor.left) rV))
        (HodgeAtoms.schemeStackMap gTS)) ∧
        (ets.hom ▷ (show (Classical.choose (reducedImageFactorization hX hY p hp W)).W.toStack.toSchPseudofunctor ⟶
          Y.X.toSchPseudofunctor from
          ((Classical.choose (reducedImageFactorization hX hY p hp W)).W.inclusionOver Y).left)).as =
          cartesianChartTransportedTsCellAux hX hY p hp W UW aW UT C fT c factor rV R TS e hTS gTS hh hg ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification tsLift
          (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (aW.vcomp factor.left) rV
            (HodgeAtoms.schemeStackMap hTS)
            (HodgeAtoms.schemeStackMap gTS) ets)) ∧
      (e.hom.app (op TS) (𝟙 TS) =
        R.pointOf ((tsLift.app ⟨op TS⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 TS))))) ∧
      (e.hom.app (op (Limits.pullback fT (UT.fromSpecResidueField (fT c)))) θ =
        R.pointOf ((rCt.app ⟨op (Limits.pullback fT (UT.fromSpecResidueField (fT c)))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 (Limits.pullback fT (UT.fromSpecResidueField (fT c)))))))) ∧
      (let D := Limits.pullback fT (UT.fromSpecResidueField (fT c))
       let k := (Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj D) (op D)).symm (𝟙 D)
       let w := HodgeAtoms.schemeStackMap
         (Limits.pullback.fst fT (UT.fromSpecResidueField (fT c)) ≫ fW)
       let s := HodgeAtoms.schemeStackMap (Limits.pullback.snd fT (UT.fromSpecResidueField (fT c)))
       (rCt.app ⟨op D⟩).toFunctor.obj k =
         (show Limits.CategoricalPullback ((aW.vcomp factor.left).app ⟨op D⟩).toFunctor
             (rV.app ⟨op D⟩).toFunctor from
           ⟨(w.app ⟨op D⟩).toFunctor.obj k, (s.app ⟨op D⟩).toFunctor.obj k,
            TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} factor.left rV (w.vcomp aW) s eσ
              ⟨op D⟩ k⟩)) := by
  let Ct := Limits.pullback fT (UT.fromSpecResidueField (fT c))
  let uW : Ct ⟶ UW := Limits.pullback.fst fT (UT.fromSpecResidueField (fT c)) ≫ fW
  let uS : Ct ⟶ Spec (UT.residueField (fT c)) :=
    Limits.pullback.snd fT (UT.fromSpecResidueField (fT c))
  let m := cartesianChartTransportedCellAux hX hY p hp g W T UW aW UT aT C fW fT c rWT
    hcompatWTW.some hcompatWTT.some factor efac.some rV cell.some
  let V := (Classical.choose (reducedImageFactorization hX hY p hp W)).W
  let i : V.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := (V.inclusionOver Y).left
  let w := HodgeAtoms.schemeStackMap uW
  let s := HodgeAtoms.schemeStackMap uS
  let a := aW.vcomp factor.left
  let l := w.vcomp aW
  obtain ⟨eσ, heσ⟩ := residueCellDescent (D := Ct) (V := V.toStack) (Y := Y.X) i
    (closedSubstack_inclusionOver_fullyFaithful Y V (op Ct)) (l.vcomp factor.left)
    (s.vcomp rV) m
  let σ : StackInGroupoids.Hom (schemeStack Ct) (twoFibreProductStack factor.left rV) :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} factor.left rV l s eσ
  let k := (Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj Ct) (op Ct)).symm (𝟙 Ct)
  let j := TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} factor.left rV l s eσ ⟨op Ct⟩ k
  let F := (Pseudofunctor.yonedaEquiv.{u + 1} V.toStack.toSchPseudofunctor Ct).fullyFaithfulFunctor
  let eZ := F.preimageIso (X := w.vcomp a) (Y := s.vcomp rV) j
  let rCt : StackInGroupoids.Hom (schemeStack Ct) (twoFibreProductStack a rV) :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} a rV w s eZ
  have hj : TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} a rV w s eZ ⟨op Ct⟩ k = j := by
    apply Iso.ext
    exact F.map_preimage (X := w.vcomp a) (Y := s.vcomp rV) j.hom
  have hrCt : (rCt.app ⟨op Ct⟩).toFunctor.obj k =
      (show Limits.CategoricalPullback (a.app ⟨op Ct⟩).toFunctor (rV.app ⟨op Ct⟩).toFunctor from
        ⟨(w.app ⟨op Ct⟩).toFunctor.obj k, (s.app ⟨op Ct⟩).toFunctor.obj k, j⟩) :=
    congrArg (fun v => (show Limits.CategoricalPullback
        (a.app ⟨op Ct⟩).toFunctor (rV.app ⟨op Ct⟩).toFunctor from
        ⟨(w.app ⟨op Ct⟩).toFunctor.obj k, (s.app ⟨op Ct⟩).toFunctor.obj k, v⟩)) hj
  have hbc : Nonempty (Pseudofunctor.StrongTrans.Modification
      (rCt.vcomp (twoFibreProductCompMap aW factor.left rV)) σ) := by
    have hz : ((twoFibreProductCompMap aW factor.left rV).app ⟨op Ct⟩).toFunctor.obj
        ((rCt.app ⟨op Ct⟩).toFunctor.obj k) = (σ.app ⟨op Ct⟩).toFunctor.obj k := by
      refine (twoFibreProductCompMap_app_obj aW factor.left rV ⟨op Ct⟩
        ((rCt.app ⟨op Ct⟩).toFunctor.obj k)).trans ?_
      exact congrArg (fun v => (show Limits.CategoricalPullback
          (factor.left.app ⟨op Ct⟩).toFunctor (rV.app ⟨op Ct⟩).toFunctor from
          ⟨(l.app ⟨op Ct⟩).toFunctor.obj k, (s.app ⟨op Ct⟩).toFunctor.obj k, v⟩)) hj
    let H := (Pseudofunctor.yonedaEquiv.{u + 1}
      (twoFibreProductStack factor.left rV).toSchPseudofunctor Ct).fullyFaithfulFunctor
    exact ⟨(H.preimageIso (X := rCt.vcomp (twoFibreProductCompMap aW factor.left rV))
      (Y := σ) (eqToIso hz)).hom.as⟩
  obtain ⟨ets, hets, hts⟩ := cartesianChartTransportedTsCellAux_spec
    hX hY p hp W UW aW UT C fT c factor rV R TS e hTS gTS hh hg
  let tsLift : StackInGroupoids.Hom (schemeStack TS) (twoFibreProductStack a rV) :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} a rV
      (HodgeAtoms.schemeStackMap hTS) (HodgeAtoms.schemeStackMap gTS) ets
  let z := (rCt.app ⟨op Ct⟩).toFunctor.obj k
  let θ : Ct ⟶ TS := e.inv.app (op Ct) (R.pointOf z)
  have hθ : e.hom.app (op Ct) θ = R.pointOf z :=
    ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id (op Ct)) (R.pointOf z)
  have hsrc : θ ≫ hTS = uW := by
    have he : θ ≫ hTS = R.toSource.app (op Ct) (e.hom.app (op Ct) θ) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hh (op Ct)) θ
    refine he.trans ((congrArg (R.toSource.app (op Ct)) hθ).trans
      ((R.toSource_pointOf z).trans ?_))
    exact (congrArg (Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj UW) (op Ct))
      (schemeStackMap_app_obj_point uW (b := op Ct) (𝟙 Ct))).trans (Category.id_comp uW)
  have hbase : θ ≫ gTS = uS := by
    have he : θ ≫ gTS = R.toBase.app (op Ct) (e.hom.app (op Ct) θ) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hg (op Ct)) θ
    refine he.trans ((congrArg (R.toBase.app (op Ct)) hθ).trans
      ((R.toBase_pointOf z).trans ?_))
    exact (congrArg (Pseudofunctor.ofPresheaf.objEquiv.{u + 1}
      (P := yoneda.obj (Spec (UT.residueField (fT c)))) (op Ct))
      (schemeStackMap_app_obj_point uS (b := op Ct) (𝟙 Ct))).trans (Category.id_comp uS)
  exact ⟨σ, rCt, tsLift, θ, eσ, ets, hsrc, hbase,
    residueComparisonModification a rV R e tsLift rCt θ hts hθ,
    ⟨(TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} factor.left rV l s eσ).hom.as⟩,
    ⟨(TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} factor.left rV l s eσ).hom.as⟩,
    hbc,
    ⟨(TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} a rV w s eZ).hom.as⟩,
    ⟨(TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} a rV w s eZ).hom.as⟩,
    heσ, ⟨Pseudofunctor.StrongTrans.Modification.id σ⟩,
    ⟨(TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} a rV
      (HodgeAtoms.schemeStackMap hTS) (HodgeAtoms.schemeStackMap gTS) ets).hom.as⟩,
    ⟨(TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} a rV
      (HodgeAtoms.schemeStackMap hTS) (HodgeAtoms.schemeStackMap gTS) ets).hom.as⟩,
    hets, ⟨Pseudofunctor.StrongTrans.Modification.id tsLift⟩, hts, hθ, hrCt⟩

end HodgeAtoms.Stack
