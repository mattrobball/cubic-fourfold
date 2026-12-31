module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_point_cover.compat
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_equivalence_of_surjective.points_map_mk
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».chow.stack_points.representative.api
import HodgeAtoms.Nodes.«def».chow.stack_points.eqvGen_rel_iff
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.pullObj_mk
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g
import HodgeAtoms.Nodes.«def».stack_layer.stackification.fppf_local
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import TauCeti.CategoryTheory.Sites.Descent.Yoneda
import TauCeti.AlgebraicGeometry.Sites.Fppf.Covering
import Mathlib.AlgebraicGeometry.Sites.MorphismProperty
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck

/-! # Local lifts of charts of the colimit stack to a stage, and covering of points -/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

variable {X : StackInGroupoids.{u}}

/-- Isomorphic objects over a scheme give the same point at every point of the scheme. -/
theorem ofObj_eq_of_iso {T : Scheme.{u}} {z z' : X.toSchPseudofunctor.obj ⟨op T⟩}
    (e : z ≅ z') (s : T) : StackPoints.ofObj z s = StackPoints.ofObj z' s := by
  apply Quot.sound
  exact ⟨Spec (T.residueField s), ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _,
    𝟙 _, ⟨(X.toSchPseudofunctor.map (𝟙 (Spec (T.residueField s))).op.toLoc).toFunctor.mapIso
      ((X.toSchPseudofunctor.map (T.fromSpecResidueField s).op.toLoc).toFunctor.mapIso e)⟩⟩

/-- Restricting an object along a scheme morphism and evaluating at a point gives the point
of the original object at the image point. -/
theorem ofObj_map {A T : Scheme.{u}} (g : A ⟶ T) (z : X.toSchPseudofunctor.obj ⟨op T⟩)
    (a : A) :
    StackPoints.ofObj ((X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj z) a =
      StackPoints.ofObj z (g a) := by
  have mapComp : ∀ {A B T : Scheme.{u}} (g₁ : A ⟶ B) (g₂ : B ⟶ T)
      (z : X.toSchPseudofunctor.obj ⟨op T⟩),
      (X.toSchPseudofunctor.map g₁.op.toLoc).toFunctor.obj
          ((X.toSchPseudofunctor.map g₂.op.toLoc).toFunctor.obj z) ≅
        (X.toSchPseudofunctor.map (g₁ ≫ g₂).op.toLoc).toFunctor.obj z :=
    fun g₁ g₂ z =>
      ((Cat.Hom.toNatIso (X.toSchPseudofunctor.mapComp g₂.op.toLoc g₁.op.toLoc)).app z).symm
  apply Quot.sound
  refine ⟨Spec (A.residueField a), ⟨A.residueField a, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _,
    Spec.map (g.residueFieldMap a), ⟨?_⟩⟩
  exact (Cat.Hom.toNatIso (X.toSchPseudofunctor.mapId _)).app _ ≪≫ mapComp _ _ _ ≪≫
    eqToIso (by rw [Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]) ≪≫
    (mapComp _ _ _).symm

/-- The point of a chart precomposed with a scheme morphism is the point of the chart at the
image point. -/
theorem ofScheme_schemeStackMap_comp {V U : Scheme.{u}} (g : V ⟶ U)
    (p : StackInGroupoids.Hom (schemeStack U) X) (v : V) :
    StackPoints.ofScheme (Pseudofunctor.StrongTrans.vcomp (schemeStackMap g) p) v =
      StackPoints.ofScheme p (g v) := by
  have key : ∀ {A T : Scheme.{u}} (h : A ⟶ T) (z : X.toSchPseudofunctor.obj ⟨op T⟩)
      (a : A), StackPoints.ofObj ((X.toSchPseudofunctor.map h.op.toLoc).toFunctor.obj z) a =
        StackPoints.ofObj z (h a) := fun h z a => ofObj_map h z a
  have discIso : ∀ {A : Scheme.{u}} {M N : (Pseudofunctor.ofPresheaf (yoneda.obj U)).obj
        ⟨op A⟩}, pt (yoneda.obj U) M = pt (yoneda.obj U) N → (M ≅ N) :=
    fun h => ⟨homOfEq (yoneda.obj U) h, homOfEq (yoneda.obj U) h.symm, Subsingleton.elim _ _,
      Subsingleton.elim _ _⟩
  have pnat : ∀ {A : Scheme.{u}} (h : A ⟶ U),
      (p.app (.mk (op A))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (A ⟶ U)) from ⟨⟨h⟩⟩) ≅
        (X.toSchPseudofunctor.map h.op.toLoc).toFunctor.obj
          ((p.app (.mk (op U))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)) :=
    fun h => (p.app _).toFunctor.mapIso (discIso (by exact Category.comp_id h)) ≪≫
      (Cat.Hom.toNatIso (p.naturality h.op.toLoc)).app _
  rw [StackPoints.ofScheme_eq_ofObj, StackPoints.ofScheme_eq_ofObj]
  refine (ofObj_eq_of_iso ?_ v).trans (key g _ v)
  exact pnat g

end HodgeAtoms.Stack

namespace HodgeAtoms

variable {S : Scheme.{u}} {T : Grp (Over S)} [IsFiltered (TorusReparametrizations T)]
  {X : FppfSliceStack S} {A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val}

/-- Every chart of the colimit stack lifts to some stage after a flat finitely presented
morphism of schemes hitting a prescribed point. -/
theorem ReparametrizedHomotopyFixedData.exists_stage_chart
    (R : ReparametrizedHomotopyFixedData X A)
    (hpw : ∀ (W : Over S) (q : R.colimit.pointwise.obj ⟨op W⟩),
      ∃ (j : TorusReparametrizations T)
        (x : (R.stages.diagram.obj ⟨j⟩).val.obj ⟨op W⟩),
        Nonempty (((R.colimit.pointwiseCocone.leg j).app ⟨op W⟩).toFunctor.obj x ≅ q))
    (hl : ∀ k, (R.colimit.cocone.leg k).hom =
      R.colimit.pointwiseCocone.leg k ≫ R.colimit.stackification.η)
    {U : Scheme.{u}} (p : StackInGroupoids.Hom (schemeStack U) R.stackOver.X) (u0 : U) :
    ∃ (V : Scheme.{u}) (g : V ⟶ U), Flat g ∧ LocallyOfFinitePresentation g ∧
      ∃ v0 : V, g v0 = u0 ∧
        ∃ (j : TorusReparametrizations T)
          (q : StackInGroupoids.Hom (schemeStack V) (R.stages.stageOver j).X),
          (∀ v, StackPoints.ofScheme
              (Pseudofunctor.StrongTrans.vcomp q (R.stageToColimitOver j).left) v =
            StackPoints.ofScheme
              (Pseudofunctor.StrongTrans.vcomp (schemeStackMap g) p) v) ∧
          ∃ (gj : V ⟶ S) (xj : (R.stages.diagram.obj ⟨j⟩).val.obj ⟨op (Over.mk gj)⟩),
            Nonempty ((q.app (.mk (op V))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (V ⟶ V)) from ⟨⟨𝟙 V⟩⟩) ≅
              (inclFibre (F := (R.stages.diagram.obj ⟨j⟩).val) V gj).obj xj) := by
  classical
  let L := R.colimit.stackification.stack
  let pObj : R.stackOver.X.toSchPseudofunctor.obj (.mk (op U)) :=
    (p.app (.mk (op U))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)
  obtain ⟨gU, y, hy⟩ : ∃ (gU : U ⟶ S) (y : L.val.obj ⟨op (Over.mk gU)⟩),
      pObj = (inclFibre (F := L.val) U gU).obj y :=
    ⟨_, _, (SliceExtension.mk_eta (F := L.val) pObj).symm⟩
  have hloc : R.colimit.stackification.η.IsLocallyEssSurj (Scheme.fppfTopology.over S) :=
    Stackification.fppf_isLocallyEssSurj R.colimit.stackification
  obtain ⟨Rcov, hRcov, hlift⟩ := hloc.exists_covering_lift y
  rw [over_toGrothendieck_eq_toGrothendieck_comap_forget] at hRcov
  obtain ⟨R₀, hR₀, hle₀⟩ :=
    (Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition).mp hRcov
  rw [Precoverage.mem_comap_iff] at hR₀
  obtain ⟨ι, Y, g, rfl⟩ := R₀.exists_eq_ofArrows
  rw [Presieve.map_ofArrows] at hR₀
  obtain ⟨hsurj, hflatlfp⟩ := (AlgebraicGeometry.Scheme.ofArrows_mem_precoverage_iff _).mp hR₀
  obtain ⟨i, ⟨v0, hv0⟩⟩ := hsurj u0
  have hmem : (Presieve.ofArrows Y g) (g i) := Presieve.ofArrows.mk i
  have hγ : Rcov.arrows (g i) := hle₀ (Y i) (g i) hmem
  obtain ⟨qpw, ⟨cη⟩⟩ := hlift (g i) hγ
  obtain ⟨j, xW, ⟨cpw⟩⟩ := hpw (Y i) qpw
  have cslice : ((R.colimit.cocone.leg j).hom.app ⟨op (Y i)⟩).toFunctor.obj xW ≅
      (L.val.map (g i).op.toLoc).toFunctor.obj y := by
    rw [hl j]
    exact (R.colimit.stackification.η.app ⟨op (Y i)⟩).toFunctor.mapIso cpw ≪≫ cη
  obtain ⟨cA⟩ := R.stageToColimitOver_inclFibre_iso j (Y i).left (Y i).hom xW
  have cB : (inclFibre (F := L.val) (Y i).left (Y i).hom).obj
        ((L.val.map (g i).op.toLoc).toFunctor.obj y) ≅
      (R.stackOver.X.toSchPseudofunctor.map (g i).left.op.toLoc).toFunctor.obj pObj :=
    eqToIso (pullObj_mk (g i) y) ≪≫ eqToIso (congrArg _ hy.symm)
  have hiso : ((R.stageToColimitOver j).left.app (.mk (op (Y i).left))).toFunctor.obj
        ((inclFibre (F := (R.stages.diagram.obj ⟨j⟩).val) (Y i).left (Y i).hom).obj xW) ≅
      (R.stackOver.X.toSchPseudofunctor.map (g i).left.op.toLoc).toFunctor.obj pObj :=
    cA ≪≫ (inclFibre (F := L.val) (Y i).left (Y i).hom).mapIso cslice ≪≫ cB
  set q := Pseudofunctor.yonedaPullbackObj.{u + 1} (R.stages.stageOver j).X.toSchPseudofunctor
    (Y i).left ((inclFibre (F := (R.stages.diagram.obj ⟨j⟩).val) (Y i).left (Y i).hom).obj xW)
    with hqdef
  have eq : ((R.stages.stageOver j).X.toSchPseudofunctor.map (𝟙 (Y i).left).op.toLoc).toFunctor.obj
        ((inclFibre (F := (R.stages.diagram.obj ⟨j⟩).val) (Y i).left (Y i).hom).obj xW) ≅
      (inclFibre (F := (R.stages.diagram.obj ⟨j⟩).val) (Y i).left (Y i).hom).obj xW :=
    (Cat.Hom.toNatIso (((R.stages.stageOver j).X.toSchPseudofunctor).mapId
      (.mk (op (Y i).left)))).app _
  refine ⟨(Y i).left, (g i).left, (hflatlfp i).1, (hflatlfp i).2, v0, hv0, j, q,
    fun v => ?_, ⟨(Y i).hom, xW, ⟨eq⟩⟩⟩
  rw [Stack.ofScheme_schemeStackMap_comp, StackPoints.ofScheme_eq_ofObj,
    StackPoints.ofScheme_eq_ofObj]
  refine (Stack.ofObj_eq_of_iso
    (z' := (R.stackOver.X.toSchPseudofunctor.map (g i).left.op.toLoc).toFunctor.obj pObj) ?_ v).trans ?_
  · exact ((R.stageToColimitOver j).left.app (.mk (op (Y i).left))).toFunctor.mapIso eq ≪≫ hiso
  · exact Stack.ofObj_map (g i).left pObj v

/-- Every point of the reparametrized fixed stack is in the range of some stage points map. -/
theorem ReparametrizedHomotopyFixedData.exists_points_eq
    (R : ReparametrizedHomotopyFixedData X A)
    (hpw : ∀ (W : Over S) (q : R.colimit.pointwise.obj ⟨op W⟩),
      ∃ (j : TorusReparametrizations T)
        (x : (R.stages.diagram.obj ⟨j⟩).val.obj ⟨op W⟩),
        Nonempty (((R.colimit.pointwiseCocone.leg j).app ⟨op W⟩).toFunctor.obj x ≅ q))
    (hl : ∀ k, (R.colimit.cocone.leg k).hom =
      R.colimit.pointwiseCocone.leg k ≫ R.colimit.stackification.η)
    (pt : Stack.StackPoints R.stackOver.X) :
    ∃ (j : TorusReparametrizations T) (ξ : Stack.StackPoints (R.stages.stageOver j).X),
      Classical.choose (Stack.points_map_continuous (R.stageToColimitOver j).left) ξ = pt := by
  obtain ⟨⟨T', hT', o⟩, rfl⟩ := Quot.exists_rep
    (show Stack.StackPoints R.stackOver.X from pt)
  obtain ⟨u0⟩ : Nonempty T' := by
    obtain ⟨κ, hκ, ⟨e⟩⟩ := hT'
    have := hκ.toField
    exact ⟨e.inv (Classical.choice (inferInstance : Nonempty (Spec κ)))⟩
  let p : StackInGroupoids.Hom (schemeStack T') R.stackOver.X :=
    Pseudofunctor.yonedaPullbackObj.{u + 1} R.stackOver.X.toSchPseudofunctor T' o
  have key : ∀ (Z : StackInGroupoids.{u}) (y : Z.toSchPseudofunctor.obj (.mk (op T'))),
      Stack.StackPoints.ofObj y u0 = Stack.StackPoints.mk (X := Z) ⟨T', hT', y⟩ := by
    intro Z y
    have hs : IsSpecOfField (Spec (T'.residueField u0)) :=
      ⟨T'.residueField u0, Field.toIsField _, ⟨Iso.refl _⟩⟩
    rw [Stack.StackPoints.ofObj_eq_quot_mk]
    refine (Stack.StackPoints.mk_eq_quot_mk
      (⟨Spec (T'.residueField u0), hs,
        (Z.toSchPseudofunctor.map (T'.fromSpecResidueField u0).op.toLoc).toFunctor.obj y⟩ :
        StackFieldPoint Z.toSchPseudofunctor)).symm.trans ?_
    rw [Stack.StackPoints.mk_eq_mk]
    exact Relation.EqvGen.rel _ _ (Stack.StackPoints.rel_iff.mpr
      ⟨Spec (T'.residueField u0), hs, 𝟙 _, T'.fromSpecResidueField u0,
        ⟨(Cat.Hom.toNatIso (Z.toSchPseudofunctor.mapId
          (.mk (op (Spec (T'.residueField u0)))))).app _⟩⟩)
  have hp0 : Stack.StackPoints.ofScheme p u0 =
      Quot.mk _ (⟨T', hT', o⟩ : StackFieldPoint R.stackOver.X.toSchPseudofunctor) := by
    rw [Stack.StackPoints.ofScheme_eq_ofObj]
    refine (Stack.ofObj_eq_of_iso (z' := o) ?_ u0).trans ?_
    · exact (Cat.Hom.toNatIso (R.stackOver.X.toSchPseudofunctor.mapId
        (.mk (op T')))).app o
    · exact (key R.stackOver.X o).trans (Stack.StackPoints.mk_eq_quot_mk _)
  obtain ⟨V, g, -, -, v0, hv0, j, q, hq, -⟩ := R.exists_stage_chart hpw hl p u0
  refine ⟨j, Stack.StackPoints.ofScheme q v0, ?_⟩
  have hf := (Classical.choose_spec
    (Stack.points_map_continuous (R.stageToColimitOver j).left)).2
  have h1 := hf V q v0
  refine ((congrArg _ (Stack.dmFiniteTypeProperStacks_pointOfScheme q v0).symm).trans h1).trans ?_
  exact (Stack.dmFiniteTypeProperStacks_pointOfScheme
    (Pseudofunctor.StrongTrans.vcomp q (R.stageToColimitOver j).left) v0).trans
    ((hq v0).trans ((Stack.ofScheme_schemeStackMap_comp g p v0).trans
      ((congrArg _ hv0).trans hp0)))

end HodgeAtoms
