module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.RingTheory.HopkinsLevitzki
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.space_rep_point_trans_base_change_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.pointTrans_schemeStackMap_modification
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.point_trans_modification_of_hom
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.space_rep_of_modification
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree_base_change_rep.compare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_stack_cartesian_comparison_public.schemeStackCartesianComparison
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import TauCeti.AlgebraicGeometry.Stack.OfSheaf
import Mathlib.CategoryTheory.Triangulated.Adjunction

import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u


/-- The chart pullback in `genericChartPullbackFiniteGenericCommonFibre` is a
representation of the fibre of `q` over `aV`, with projection `h0`. -/
private theorem existsSpaceRepChartPullback {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    {W : IntegralClosedSubstack S} {V : IntegralClosedSubstack X}
    {U_V P : Scheme.{u}}
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (h0 : P ⟶ U_V)
    (aW0 : StackInGroupoids.Hom (schemeStack P) W.W.toStack)
    (hcart0 : IsTwoCartesian aW0 (HodgeAtoms.schemeStackMap h0) q.left aV) :
    ∃ R : SpaceRep q.left aV, ∃ e : R.space ≅ yoneda.obj P,
      R.toBase = e.hom ≫ yoneda.map h0 := by
  classical
  obtain ⟨comm', hequiv⟩ := hcart0.exists_lift_isEquivalence
  let eLift := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} q.left aV aW0
    (HodgeAtoms.schemeStackMap h0) comm'
  let R_P : SpaceRep q.left aV := {
    space := yoneda.obj P
    isAlgebraicSpace := TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.yoneda_obj P
    equiv := fun b => (eLift.app ⟨b⟩).toFunctor
    isEquivalence := hequiv
    naturality := fun {b b'} u => Cat.Hom.toNatIso (eLift.naturality u.toLoc) }
  have htoBaseP : R_P.toBase = yoneda.map h0 := by
    ext b x
    change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U_V) b (R_P.objOf x).snd =
      (yoneda.map h0).app b x
    change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U_V) b
        (((HodgeAtoms.schemeStackMap h0).app ⟨b⟩).toFunctor.obj
          (ULift.up (Discrete.mk x))) = (yoneda.map h0).app b x
    rw [HodgeAtoms.schemeStackMap_def]
    rfl
  exact ⟨R_P, Iso.refl _, by simp [htoBaseP]⟩

/-- Base change of the chart-pullback representation along the common-field
morphism `Spec.map a ≫ fromSpecResidueField`. -/
private theorem existsSpaceRepBaseChangePullback {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    {W : IntegralClosedSubstack S} {V : IntegralClosedSubstack X}
    {U_V P : Scheme.{u}}
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (h0 : P ⟶ U_V)
    (R_P : SpaceRep q.left aV) (eP : yoneda.obj P ≅ R_P.space)
    (hR_P : R_P.toBase = eP.inv ≫ yoneda.map h0)
    (hUV : IsIntegral U_V)
    {Lf : Type u} [Field Lf]
    (a : U_V.residueField (genericPoint U_V) →+* Lf)
    (mU : Spec (CommRingCat.of Lf) ⟶ U_V)
    (hmU : mU = Spec.map (CommRingCat.ofHom a) ≫
      U_V.fromSpecResidueField (genericPoint U_V)) :
    ∃ Rc : SpaceRep q.left
        ((HodgeAtoms.schemeStackMap mU).vcomp aV),
      ∃ e : Rc.space ≅ yoneda.obj (Limits.pullback h0 mU),
        yoneda.preimage (e.inv ≫ Rc.toBase) =
          Limits.pullback.snd h0 mU := by
  classical
  have hgP : yoneda.map h0 = eP.hom ≫ R_P.toBase := by
    rw [hR_P, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  let T' : Scheme.{u} := Limits.pullback h0 mU
  let fst'2 : T' ⟶ P := Limits.pullback.fst h0 mU
  let snd'2 : T' ⟶ Spec (CommRingCat.of Lf) := Limits.pullback.snd h0 mU
  have hpull : IsPullback fst'2 snd'2 h0 mU := IsPullback.of_hasPullback h0 mU
  obtain ⟨eCart, ep, eq, -⟩ :=
    HodgeAtoms.Stack.schemeStackCartesianComparison h0 mU snd'2 fst'2 hpull
  let Lmap := eCart.hom
  have hL : (∀ b : Scheme.{u}ᵒᵖ, ((Lmap.app ⟨b⟩).toFunctor).IsEquivalence) ∧
      (∀ (b : Scheme.{u}ᵒᵖ) (x : (schemeStack T').toSchPseudofunctor.obj ⟨b⟩),
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (HodgeAtoms.schemeStackMap h0) (HodgeAtoms.schemeStackMap mU)).app
            ⟨b⟩).toFunctor.obj ((Lmap.app ⟨b⟩).toFunctor.obj x) =
          ((HodgeAtoms.schemeStackMap snd'2).app ⟨b⟩).toFunctor.obj x) := by
    refine ⟨?_, ?_⟩
    · intro b
      have η := Iso.mk (eCart.unit.hom.as.app ⟨b⟩) (eCart.unit.inv.as.app ⟨b⟩)
        (congrArg (fun z => z.as.app ⟨b⟩) eCart.unit.hom_inv_id)
        (congrArg (fun z => z.as.app ⟨b⟩) eCart.unit.inv_hom_id)
      have ε := Iso.mk (eCart.counit.hom.as.app ⟨b⟩) (eCart.counit.inv.as.app ⟨b⟩)
        (congrArg (fun z => z.as.app ⟨b⟩) eCart.counit.hom_inv_id)
        (congrArg (fun z => z.as.app ⟨b⟩) eCart.counit.inv_hom_id)
      apply Functor.IsEquivalence.mk' (eCart.inv.app ⟨b⟩).toFunctor
      · simpa using CategoryTheory.Cat.Hom.toNatIso η
      · simpa using CategoryTheory.Cat.Hom.toNatIso ε
    · intro b x
      apply pt_injective (P := yoneda.obj (Spec (CommRingCat.of Lf)))
      exact hom_eq (yoneda.obj (Spec (CommRingCat.of Lf)))
        ((eq.hom.as.app ⟨b⟩).toNatTrans.app x)
  let E := Classical.choose
    (HodgeAtoms.Stack.finitePointFiberDegreeBaseChangeRepCompare q.left mU aV R_P P
      eP h0 hgP)
  have hE := Classical.choose_spec
    (HodgeAtoms.Stack.finitePointFiberDegreeBaseChangeRepCompare q.left mU aV R_P P
      eP h0 hgP)
  let Rc : SpaceRep q.left ((HodgeAtoms.schemeStackMap mU).vcomp aV) := {
    space := yoneda.obj T'
    isAlgebraicSpace := TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.yoneda_obj T'
    equiv := fun b => (Lmap.app ⟨b⟩).toFunctor ⋙ (E.app ⟨b⟩).toFunctor
    isEquivalence := by
      intro b
      let _ : ((Lmap.app ⟨b⟩).toFunctor).IsEquivalence := hL.1 b
      let _ : ((E.app ⟨b⟩).toFunctor).IsEquivalence := hE.1 b
      let eL := Functor.asEquivalence ((Lmap.app ⟨b⟩).toFunctor)
      let eE := Functor.asEquivalence ((E.app ⟨b⟩).toFunctor)
      change (eL.trans eE).functor.IsEquivalence
      infer_instance
    naturality := fun {b b'} u =>
      Cat.Hom.toNatIso ((Lmap.vcomp E).naturality u.toLoc) }
  have hbase : yoneda.preimage ((Iso.refl _).hom ≫ Rc.toBase) =
      Limits.pullback.snd h0 mU := by
    apply yoneda.map_injective
    rw [yoneda.map_preimage]
    ext b x
    change Rc.toBase.app b x = (yoneda.map snd'2).app b x
    rw [SpaceRep.toBase_app]
    let x₀ : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
        (yoneda.obj T')).obj ⟨b⟩ := ⟨⟨x⟩⟩
    have hEproj := hE.2 b ((Lmap.app ⟨b⟩).toFunctor.obj x₀)
    have hLproj := hL.2 b x₀
    change Pseudofunctor.ofPresheaf.objEquiv
        (P := yoneda.obj (Spec (CommRingCat.of Lf))) b
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left
          ((HodgeAtoms.schemeStackMap mU).vcomp aV)).app ⟨b⟩).toFunctor.obj
          ((E.app ⟨b⟩).toFunctor.obj ((Lmap.app ⟨b⟩).toFunctor.obj x₀))) =
      (yoneda.map snd'2).app b x
    rw [hEproj, hLproj]
    change Pseudofunctor.ofPresheaf.objEquiv
        (P := yoneda.obj (Spec (CommRingCat.of Lf))) b
        (((Pseudofunctor.ofPresheafMap (P := yoneda.obj T')
          (Q := yoneda.obj (Spec (CommRingCat.of Lf)))
          (yoneda.map snd'2)).app ⟨b⟩).toFunctor.obj x₀) =
      (yoneda.map snd'2).app b x
    rw [Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj]
    dsimp only [x₀, Pseudofunctor.ofPresheaf.objEquiv, Equiv.coe_fn_mk]
    exact rfl
  exact ⟨Rc, Iso.refl _, hbase⟩

/-- Minted sub-step of `genericChartPullbackFiniteGenericCommon`: over
a fixed common field `Lf` (with `a`, `b` and an isomorphism in `V`
over `Spec Lf` as in
`genericChartPullbackFiniteGenericCommonField`), the base change of
the generic fibre of the chart pullback `h0` to `Spec Lf` is
isomorphic over `Spec Lf` to the base change of the finite scheme
fibre over `rV` from `hrep`. Route: the 2-Cartesian square identifies
the generic fibre of `h0`, base-changed to `Lf`, as a representation
of the fibre of `q` over the `aV`-object over `Spec Lf`; the given
isomorphism identifies that object with the `rV`-object over
`Spec Lf`, whose fibre representation is the base change of the
representation in `hrep` (`finitePointFiberDegree_common_field_common_fiber_representation`
is the degree form of this transfer). Searched common field finite
fibre representation pullback.snd: no packaged scheme-level iso of
the two base-changed fibres, so it is proved here. BRIDGED via the chart
representation from the 2-Cartesian square, its base change to the
common field, `spaceRep_pointTrans_baseChange_rep` for the `rV`
fibre, transport across `hiso` by `spaceRep_of_modification`, and
`space_representation_iso_over_base`. -/
@[blueprint "generic_chart_pullback_finite_generic_common_fibre"]
theorem genericChartPullbackFiniteGenericCommonFibre {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (hq : IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties S W)
      (closedSubstack_inherits_stack_properties X V) q)
    (U_V : Scheme.{u}) (hUV : IsIntegral U_V) (hUVne : Nonempty U_V)
    (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (haV : IsRepresentableWith (HoldsViaSome @Etale) aV)
    (hgenU : closure {StackPoints.ofScheme aV (genericPoint U_V)} = Set.univ)
    (F : Type u) [Field F]
    (rV : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) V.W.toStack)
    (hgen : closure {StackPoints.ofScheme rV (IsLocalRing.closedPoint F)} = Set.univ)
    (hrep : ∃ (R : SpaceRep q.left rV) (T : Scheme.{u})
        (e : yoneda.obj T ≅ R.space),
        IsFinite (yoneda.preimage (e.hom ≫ R.toBase)))
    (P : Scheme.{u}) (h0 : P ⟶ U_V)
    (aW0 : StackInGroupoids.Hom (schemeStack P) W.W.toStack)
    (hcart0 : IsTwoCartesian aW0 (HodgeAtoms.schemeStackMap h0) q.left aV)
    (Lf : Type u) [Field Lf]
    (a : U_V.residueField (genericPoint U_V) →+* Lf) (b : F →+* Lf)
    (hiso : (aV.app ⟨op (Spec (CommRingCat.of Lf))⟩).toFunctor.obj
        (ULift.up (Discrete.mk
          (Spec.map (CommRingCat.ofHom a) ≫
            U_V.fromSpecResidueField (genericPoint U_V)))) ≅
      (rV.app ⟨op (Spec (CommRingCat.of Lf))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (Spec.map (CommRingCat.ofHom b))))) :
    ∃ (T : Scheme.{u}) (f : T ⟶ Spec (CommRingCat.of F)) (_ : IsFinite f)
      (e : Limits.pullback (Limits.pullback.snd h0 (U_V.fromSpecResidueField (genericPoint U_V)))
          (Spec.map (CommRingCat.ofHom a)) ≅
        Limits.pullback f (Spec.map (CommRingCat.ofHom b))),
      e.hom ≫ Limits.pullback.snd f (Spec.map (CommRingCat.ofHom b)) =
        Limits.pullback.snd (Limits.pullback.snd h0
          (U_V.fromSpecResidueField (genericPoint U_V))) (Spec.map (CommRingCat.ofHom a)) := by
  classical
  obtain ⟨R0, T0, e0, hfin0⟩ := hrep
  obtain ⟨R_P, eP0, hR_P0⟩ := existsSpaceRepChartPullback q aV h0 aW0 hcart0
  let mU : Spec (CommRingCat.of Lf) ⟶ U_V :=
    Spec.map (CommRingCat.ofHom a) ≫ U_V.fromSpecResidueField (genericPoint U_V)
  obtain ⟨Rc, eRc, hbaseRc⟩ := existsSpaceRepBaseChangePullback q aV h0 R_P eP0.symm hR_P0 hUV a mU rfl
  obtain ⟨mPt⟩ := pointTrans_schemeStackMap_modification U_V
    (Spec (CommRingCat.of Lf)) mU aV
  obtain ⟨R_A, eiA, htbA⟩ := spaceRep_of_modification
    (fun T => V.W.toStack.isGroupoid T) mPt Rc
  have h1A : eiA.inv ≫ R_A.toBase = Rc.toBase := by
    rw [← Iso.symm_hom, htbA, Iso.symm_hom, Iso.inv_hom_id_assoc]
    exact rfl
  let isoTA := (Limits.pullbackLeftPullbackSndIso h0
    (U_V.fromSpecResidueField (genericPoint U_V)) (Spec.map (CommRingCat.ofHom a))).symm
  have hiso_inv_snd := Limits.pullbackLeftPullbackSndIso_hom_snd h0
    (U_V.fromSpecResidueField (genericPoint U_V)) (Spec.map (CommRingCat.ofHom a))
  let eAgoal : yoneda.obj (Limits.pullback (Limits.pullback.snd h0
        (U_V.fromSpecResidueField (genericPoint U_V)))
        (Spec.map (CommRingCat.ofHom a))) ≅ R_A.space :=
    (yoneda.mapIso isoTA).symm ≪≫ eRc.symm ≪≫ eiA.symm
  have hprojA : yoneda.preimage (eAgoal.hom ≫ R_A.toBase) =
      Limits.pullback.snd (Limits.pullback.snd h0
        (U_V.fromSpecResidueField (genericPoint U_V)))
        (Spec.map (CommRingCat.ofHom a)) := by
    apply yoneda.map_injective
    rw [yoneda.map_preimage]
    have hmapRc : yoneda.map (Limits.pullback.snd h0 mU) = eRc.inv ≫ Rc.toBase := by
      rw [← hbaseRc, yoneda.map_preimage]
    simp only [eAgoal]
    rw [Iso.trans_hom]
    erw [Iso.trans_hom]
    simp only [Category.assoc]
    erw [h1A, ← hmapRc, ← yoneda.map_comp, hiso_inv_snd]
  obtain ⟨R_B, eB, hfinB, hprojB⟩ :=
    spaceRep_pointTrans_baseChange_rep q.left (Spec.map (CommRingCat.ofHom b)) rV R0 T0 e0 hfin0
  obtain ⟨mX⟩ := exists_pointTrans_modification V.W.toStack.toSchPseudofunctor
    (Spec (CommRingCat.of Lf)) hiso.hom
  obtain ⟨R_B', eiB, htbB⟩ := spaceRep_of_modification
    (fun T => V.W.toStack.isGroupoid T) mX R_B
  obtain ⟨e_sp, he_sp⟩ := space_representation_iso_over_base R_A R_B'
  let e_pres : yoneda.obj (Limits.pullback (Limits.pullback.snd h0
        (U_V.fromSpecResidueField (genericPoint U_V)))
        (Spec.map (CommRingCat.ofHom a))) ≅
      yoneda.obj (Limits.pullback (yoneda.preimage (e0.hom ≫ R0.toBase))
        (Spec.map (CommRingCat.ofHom b))) :=
    eAgoal ≪≫ e_sp ≪≫ eiB ≪≫ eB.symm
  let eS : (Limits.pullback (Limits.pullback.snd h0
        (U_V.fromSpecResidueField (genericPoint U_V)))
        (Spec.map (CommRingCat.ofHom a))) ≅
      (Limits.pullback (yoneda.preimage (e0.hom ≫ R0.toBase))
        (Spec.map (CommRingCat.ofHom b))) :=
    CategoryTheory.Yoneda.fullyFaithful.preimageIso e_pres
  refine ⟨T0, yoneda.preimage (e0.hom ≫ R0.toBase), hfin0, eS, ?_⟩
  apply yoneda.map_injective
  have hmapB : yoneda.map (Limits.pullback.snd (yoneda.preimage (e0.hom ≫ R0.toBase))
        (Spec.map (CommRingCat.ofHom b))) = eB.hom ≫ R_B.toBase := by
    rw [← hprojB, yoneda.map_preimage]
  have hmapS : yoneda.map eS.hom = e_pres.hom := by
    simp [eS]
  rw [yoneda.map_comp, hmapS, hmapB]
  change ((eAgoal ≪≫ e_sp ≪≫ eiB ≪≫ eB.symm).hom ≫ (eB.hom ≫ R_B.toBase)) = _
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← hprojA, yoneda.map_preimage]
  erw [← htbB, he_sp]

end HodgeAtoms.Stack
