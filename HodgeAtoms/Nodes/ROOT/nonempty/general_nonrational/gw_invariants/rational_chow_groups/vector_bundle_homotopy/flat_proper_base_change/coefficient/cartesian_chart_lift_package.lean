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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.cartesian_chart_lift_atlas_hit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.cartesian_chart_lift_whisker_mod
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.cartesian_chart_lift_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.cartesian_chart_lift_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.cartesian_chart_lift_reflect_specializes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_lift_generization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.product_separated_dm_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.product_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.bicategory

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

open Classical in
/-- The scheme representing `UW ×_X X' ×_{Y'} UT` for étale charts `aW` of
`W` at `ηW` and `aT` of `T` at `φ z`, with the points `z`, `z'` lifted to
comparable points of it, their chart projections forced by the
compatibilities over `X` and over `Y'`. The map to the 2-fibre product
`W ×_Y T` is representably étale. Step of
`cartesian_generic_fibre_antichain_chart_lift`. -/
@[blueprint "cartesian_chart_lift_package"]
theorem cartesianChartLift_package {K : Type u} [Field K]
    {X Y Y' : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hY' : IsDeligneMumford Y'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p)
    (g : StackOver.Hom Y' Y) (hg : IsFlatMorphismDMStacks g.left)
    (g' : StackOver.Hom (StackOver.twoFibreProduct p g) X)
    (hg'proj : g'.left = TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left)
    (hg' : IsFlatMorphismDMStacks g'.left)
    (hX' : IsDeligneMumford (StackOver.twoFibreProduct p g).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.twoFibreProduct p g) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.twoFibreProduct p g))
    (hp' : IsProperMorphismDMStacks hX' hY' (StackOver.twoFibreProductSnd p g))
    (W : IntegralClosedSubstack X)
    (T : IntegralClosedSubstack Y')
    (Z : {Z : IntegralClosedSubstack (StackOver.twoFibreProduct p g) //
      IsInverseImageComponent g' W Z})
    (ηW : dmFiniteTypeProperStacks.points W.W.toStack)
    (φ : dmFiniteTypeProperStacks.points Z.1.W.toStack →
      dmFiniteTypeProperStacks.points T.W.toStack)
    (hφ : ∀ z, T.W.pointsMap (φ z) =
      stackPointsMap (StackOver.twoFibreProductSnd p g).left (Z.1.W.pointsMap z))
    (z z' : dmFiniteTypeProperStacks.points Z.1.W.toStack)
    (hz : stackPointsMap g'.left (Z.1.W.pointsMap z) = W.W.pointsMap ηW)
    (hz' : stackPointsMap g'.left (Z.1.W.pointsMap z') = W.W.pointsMap ηW)
    (hgen : @Specializes _ (dmFiniteTypeProperStacks.pointsTopology Z.1.W.toStack)
      z' z)
    (hφeq : φ z' = φ z)
    (UW : Scheme.{u})
    (aW : StackInGroupoids.Hom (schemeStack UW) W.W.toStack)
    (haW : IsRepresentableWith (HoldsViaSome @Etale) aW)
    (UT : Scheme.{u})
    (aT : StackInGroupoids.Hom (schemeStack UT) T.W.toStack)
    (haT : IsRepresentableWith (HoldsViaSome @Etale) aT)
    (huW : ∃ uW : UW, StackPoints.ofScheme aW uW = ηW)
    (huT : ∃ uT : UT, StackPoints.ofScheme aT uT = φ z) :
    ∃ (C : Scheme.{u})
      (rC : StackInGroupoids.Hom (schemeStack C) (StackOver.twoFibreProduct p g).X)
      (rWT : StackInGroupoids.Hom (schemeStack C)
        (twoFibreProductStack
          ((W.W.inclusionOver X).left.vcomp p.left)
          ((T.W.inclusionOver Y').left.vcomp g.left)))
      (fW : C ⟶ UW) (fT : C ⟶ UT)
      (pT : UT ⟶ Spec (CommRingCat.of K)) (pC : C ⟶ Spec (CommRingCat.of K))
      (c c' : C),
      IsRepresentableWith (HoldsViaSome @Etale) rWT ∧
      c' ⤳ c ∧
      StackPoints.ofScheme rC c = Z.1.W.pointsMap z ∧
      StackPoints.ofScheme rC c' = Z.1.W.pointsMap z' ∧
      StackPoints.ofScheme aW (fW c) = ηW ∧
      StackPoints.ofScheme aW (fW c') = ηW ∧
      StackPoints.ofScheme aT (fT c) = φ z ∧
      StackPoints.ofScheme aT (fT c') = φ z' ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification (rC.vcomp g'.left)
        ((HodgeAtoms.schemeStackMap fW).vcomp
          (aW.vcomp (W.W.inclusionOver X).left))) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (rC.vcomp (StackOver.twoFibreProductSnd p g).left)
        ((HodgeAtoms.schemeStackMap fT).vcomp
          (aT.vcomp (T.W.inclusionOver Y').left))) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (rWT.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          ((W.W.inclusionOver X).left.vcomp p.left)
          ((T.W.inclusionOver Y').left.vcomp g.left)))
        ((HodgeAtoms.schemeStackMap fW).vcomp aW)) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (rWT.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          ((W.W.inclusionOver X).left.vcomp p.left)
          ((T.W.inclusionOver Y').left.vcomp g.left)))
        ((HodgeAtoms.schemeStackMap fT).vcomp aT)) ∧
      pC = fT ≫ pT ∧
      LocallyOfFiniteType pC := by
  classical
  obtain ⟨C, rWT, fW, fT, pT, pC, hrWT, modW, modT, hpCeq, hLFT, hhit⟩ :=
    cartesianChartLift_atlas_hit hY p g W T UW aW haW UT aT haT
  obtain ⟨L, hLdef, modL1, modL2, hLclosed, hLff⟩ :=
    cartesianChartLift_map p g g' hg'proj W T
  obtain ⟨wz, wz', hwzfst, hwz'fst, hwzsnd, hwz'snd, hwzL, hwz'L⟩ :=
    cartesianChartLift_points p g g' W T Z ηW φ hφ z z' hz hz' hg'proj L hLdef
  obtain ⟨uW, huW'⟩ := huW
  obtain ⟨uT, huT'⟩ := huT
  -- The point `c` over `wz` comes from the hit clause of the atlas-hit lemma:
  -- the projections of `wz` are hit by the chart points `uW`, `uT`.
  obtain ⟨c, hc⟩ := hhit wz uW uT (huW'.trans hwzfst.symm) (huT'.trans hwzsnd.symm)
  have hspecX' : @Specializes _
      (dmFiniteTypeProperStacks.pointsTopology (StackOver.twoFibreProduct p g).X)
      (stackPointsMap L wz') (stackPointsMap L wz) := by
    rw [hwzL, hwz'L]
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points Z.1.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology _
    letI : TopologicalSpace
        (dmFiniteTypeProperStacks.points (StackOver.twoFibreProduct p g).X) :=
      dmFiniteTypeProperStacks.pointsTopology _
    have hcont : @Continuous _ _
        (dmFiniteTypeProperStacks.pointsTopology Z.1.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology (StackOver.twoFibreProduct p g).X)
        (Z.1.W.pointsMap) :=
      (ClosedSubstack.pointsMap_embedding Z.1.W).continuous
    exact hgen.map hcont
  have hwzspec : @Specializes _
      (dmFiniteTypeProperStacks.pointsTopology
        (twoFibreProductStack ((W.W.inclusionOver X).left.vcomp p.left)
          ((T.W.inclusionOver Y').left.vcomp g.left))) wz' wz :=
    cartesianChartLift_reflect_specializes L hLclosed
      (fun U => Classical.choice (hLff U)) hspecX'
  let compW : StackOver.Hom (W.W.toStackOver X) Y :=
    (show StackOver.toOver (W.W.toStackOver X) ⟶ StackOver.toOver X from
      (W.W.inclusionOver X)) ≫
    (show StackOver.toOver X ⟶ StackOver.toOver Y from p)
  let compT : StackOver.Hom (T.W.toStackOver Y') Y :=
    (show StackOver.toOver (T.W.toStackOver Y') ⟶ StackOver.toOver Y' from
      (T.W.inclusionOver Y')) ≫
    (show StackOver.toOver Y' ⟶ StackOver.toOver Y from g)
  set WTOver := StackOver.twoFibreProduct compW compT with hWTOver
  have hWTft : dmFiniteTypeProperStacks.IsFiniteTypeStack WTOver :=
    twoFibreProduct_finiteType _ _
      (closedSubstack_inherits_stack_properties X W).1 hY.1
      (closedSubstack_inherits_stack_properties Y' T).1
      (closedSubstack_inherits_stack_properties X W).2.1 hY.2.1
      (closedSubstack_inherits_stack_properties Y' T).2.1
      (closedSubstack_inherits_stack_properties X W).2.2 hY.2.2
      (closedSubstack_inherits_stack_properties Y' T).2.2
  have hWTsepDM := product_separated_dm_stack compW compT
    (closedSubstack_inherits_stack_properties X W).2.2 hY.2.2
    (closedSubstack_inherits_stack_properties Y' T).2.2
    (closedSubstack_inherits_stack_properties X W).2.1 hY.2.1
    (closedSubstack_inherits_stack_properties Y' T).2.1
    (closedSubstack_inherits_stack_properties X W).1 hY.1
    (closedSubstack_inherits_stack_properties Y' T).1
  obtain ⟨c', hc'spec, hc'⟩ := etaleChart_lift_generization WTOver
    ⟨hWTsepDM.2, hWTsepDM.1, hWTft⟩ rWT hrWT c wz' (by erw [hc]; exact hwzspec)
  obtain ⟨mw⟩ := modW
  obtain ⟨mt⟩ := modT
  have hof : ∀ {Z' : StackInGroupoids.{u}} {S' T' : Scheme.{u}} (f : S' ⟶ T')
      (t : StackInGroupoids.Hom (schemeStack T') Z') (s : S'),
      StackPoints.ofScheme ((HodgeAtoms.schemeStackMap f).vcomp t) s =
        StackPoints.ofScheme t (f.base s) := by
    intro Z' S' T' f t s
    let Ks : Scheme.{u} := Spec (S'.residueField s)
    let cs : Ks ⟶ S' := S'.fromSpecResidueField s
    let r : Ks ⟶ Spec (T'.residueField (f.base s)) := Spec.map (f.residueFieldMap s)
    have hr : r ≫ T'.fromSpecResidueField (f.base s) = cs ≫ f :=
      f.SpecMap_residueFieldMap_fromSpecResidueField s
    refine Quot.sound ⟨Ks, ⟨S'.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      𝟙 Ks, r, ⟨?_⟩⟩
    let ZF := Z'.toSchPseudofunctor
    have i1 : (ZF.map (𝟙 Ks).op.toLoc).toFunctor.obj
          ((ZF.map cs.op.toLoc).toFunctor.obj
            ((t.app ⟨op S'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 S' ≫ f))))) ≅
        (ZF.map cs.op.toLoc).toFunctor.obj
          ((t.app ⟨op S'⟩).toFunctor.obj (ULift.up (Discrete.mk f))) :=
      (Cat.Hom.toNatIso (ZF.mapId ⟨op Ks⟩)).app _ ≪≫
        (ZF.map cs.op.toLoc).toFunctor.mapIso
          (eqToIso (congrArg (t.app ⟨op S'⟩).toFunctor.obj
            (congrArg (fun m => ULift.up (Discrete.mk m)) (Category.id_comp f))))
    have htNat : (t.app ⟨op S'⟩).toFunctor.obj (ULift.up (Discrete.mk f)) ≅
        (ZF.map f.op.toLoc).toFunctor.obj
          ((t.app ⟨op T'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T')))) := by
      have hcid : ((schemeStack T').toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 T'))) = ULift.up (Discrete.mk f) := by
        change ULift.up (Discrete.mk (f ≫ 𝟙 T')) = ULift.up (Discrete.mk f)
        rw [Category.comp_id]
      exact eqToIso (congrArg (t.app ⟨op S'⟩).toFunctor.obj hcid.symm) ≪≫
        (Cat.Hom.toNatIso (t.naturality f.op.toLoc)).app _
    have i2 : (ZF.map cs.op.toLoc).toFunctor.obj
          ((t.app ⟨op S'⟩).toFunctor.obj (ULift.up (Discrete.mk f))) ≅
        (ZF.map (cs ≫ f).op.toLoc).toFunctor.obj
          ((t.app ⟨op T'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T')))) :=
      (ZF.map cs.op.toLoc).toFunctor.mapIso htNat ≪≫
        ((Cat.Hom.toNatIso (ZF.mapComp f.op.toLoc cs.op.toLoc)).app _).symm
    have i3 : (ZF.map (cs ≫ f).op.toLoc).toFunctor.obj
          ((t.app ⟨op T'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T')))) ≅
        (ZF.map r.op.toLoc).toFunctor.obj
          ((ZF.map (T'.fromSpecResidueField (f.base s)).op.toLoc).toFunctor.obj
            ((t.app ⟨op T'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T'))))) :=
      eqToIso (congrArg (fun m : Ks ⟶ T' =>
        (ZF.map m.op.toLoc).toFunctor.obj
          ((t.app ⟨op T'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T'))))) hr.symm) ≪≫
        (Cat.Hom.toNatIso (ZF.mapComp (T'.fromSpecResidueField (f.base s)).op.toLoc
          r.op.toLoc)).app _
    exact i1 ≪≫ i2 ≪≫ i3
  have keyW : ∀ s : C, StackPoints.ofScheme rWT s = wz →
      StackPoints.ofScheme aW (fW s) = ηW := by
    intro s hs
    erw [← hof fW aW s, ← StackPoints.ofScheme_eq_of_modification mw s,
      ← stackPointsMap_ofScheme_comp, hs]
    exact hwzfst
  have keyW' : ∀ s : C, StackPoints.ofScheme rWT s = wz' →
      StackPoints.ofScheme aW (fW s) = ηW := by
    intro s hs
    erw [← hof fW aW s, ← StackPoints.ofScheme_eq_of_modification mw s,
      ← stackPointsMap_ofScheme_comp, hs]
    exact hwz'fst
  have keyT : ∀ s : C, StackPoints.ofScheme rWT s = wz →
      StackPoints.ofScheme aT (fT s) = φ z := by
    intro s hs
    erw [← hof fT aT s, ← StackPoints.ofScheme_eq_of_modification mt s,
      ← stackPointsMap_ofScheme_comp, hs]
    exact hwzsnd
  have keyT' : ∀ s : C, StackPoints.ofScheme rWT s = wz' →
      StackPoints.ofScheme aT (fT s) = φ z' := by
    intro s hs
    erw [← hof fT aT s, ← StackPoints.ofScheme_eq_of_modification mt s,
      ← stackPointsMap_ofScheme_comp, hs]
    exact hwz'snd
  obtain ⟨μ1⟩ := modL1
  obtain ⟨μ2⟩ := modL2
  have mod1 : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((rWT.vcomp L).vcomp g'.left)
      ((HodgeAtoms.schemeStackMap fW).vcomp
        (aW.vcomp (W.W.inclusionOver X).left))) := by
    obtain ⟨h⟩ := cartesianChartLift_whiskerModComp rWT L
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        ((W.W.inclusionOver X).left.vcomp p.left)
        ((T.W.inclusionOver Y').left.vcomp g.left))
      g'.left (W.W.inclusionOver X).left aW (HodgeAtoms.schemeStackMap fW) ⟨μ1⟩ ⟨mw⟩
    exact ⟨h.as⟩
  have mod2 : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((rWT.vcomp L).vcomp (StackOver.twoFibreProductSnd p g).left)
      ((HodgeAtoms.schemeStackMap fT).vcomp
        (aT.vcomp (T.W.inclusionOver Y').left))) := by
    obtain ⟨h⟩ := cartesianChartLift_whiskerModComp rWT L
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        ((W.W.inclusionOver X).left.vcomp p.left)
        ((T.W.inclusionOver Y').left.vcomp g.left))
      (StackOver.twoFibreProductSnd p g).left (T.W.inclusionOver Y').left aT
      (HodgeAtoms.schemeStackMap fT) ⟨μ2⟩ ⟨mt⟩
    exact ⟨h.as⟩
  refine ⟨C, rWT.vcomp L, rWT, fW, fT, pT, pC, c, c', hrWT, hc'spec, ?_, ?_,
    keyW c hc, keyW' c' hc', keyT c hc, ?_, mod1, mod2, ⟨mw⟩, ⟨mt⟩, hpCeq, hLFT⟩
  · erw [← stackPointsMap_ofScheme_comp, hc]
    exact hwzL
  · erw [← stackPointsMap_ofScheme_comp, hc']
    exact hwz'L
  · rw [keyT' c' hc', hφeq]

end HodgeAtoms.Stack
