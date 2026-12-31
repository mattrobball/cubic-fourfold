module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_stage_colimit_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_stage_colimit_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.fibre_iso
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_equivalence_of_surjective.points_map_mk
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».chow.stack_points.representative.api
import HodgeAtoms.Nodes.«def».chow.stack_points.eqvGen_rel_iff
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.pullObj_mk
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g
import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Evaluation

/-! # Lifting along refinements from a stage which meets every point of the colimit -/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

/-- If the points of the `i`-th stage surject onto those of the colimit stack, then every object of
a later stage lifts to the `i`-th stage at every point, after a morphism over `S` reaching it. -/
theorem torusFixedStage_exists_lift_of_surjective
    {S : Scheme.{u}} {T : Grp (Over S)} [IsFiltered (TorusReparametrizations T)]
    {X : FppfSliceStack S} {A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val}
    (R : ReparametrizedHomotopyFixedData X A) {i m : TorusReparametrizations T} (a : i ⟶ m)
    (hff : ∀ V : Over S, ((R.colimit.cocone.leg m).hom.app ⟨op V⟩).toFunctor.Full ∧
      ((R.colimit.cocone.leg m).hom.app ⟨op V⟩).toFunctor.Faithful)
    (hsurj : Function.Surjective
      (Classical.choose (Stack.points_map_continuous (R.stageToColimitOver i).left)))
    (W : Over S) (z : (R.stages.diagram.obj ⟨m⟩).val.obj ⟨op W⟩) (w : W.left) :
    ∃ (V : Over S) (q : V ⟶ W), w ∈ Set.range q.left ∧
      ∃ x : (R.stages.diagram.obj ⟨i⟩).val.obj ⟨op V⟩,
        Nonempty (((R.stages.diagram.map ⟨a⟩).hom.app ⟨op V⟩).toFunctor.obj x ≅
          ((R.stages.diagram.obj ⟨m⟩).val.map q.op.toLoc).toFunctor.obj z) := by
  let Yi := R.stages.diagram.obj ⟨i⟩
  let Ym := R.stages.diagram.obj ⟨m⟩
  let L := R.colimit.stackification.stack
  let p : Spec (W.left.residueField w) ⟶ W.left := W.left.fromSpecResidueField w
  have hR : IsSpecOfField (Spec (W.left.residueField w)) :=
    ⟨W.left.residueField w, Field.toIsField _, ⟨Iso.refl _⟩⟩
  let Vp : Over S := Over.mk (p ≫ W.hom)
  let qp : Vp ⟶ W := Over.homMk p
  let z' := (Ym.val.map qp.op.toLoc).toFunctor.obj z
  let Lz := ((R.colimit.cocone.leg m).hom.app ⟨op Vp⟩).toFunctor.obj z'
  let o : (R.stackOver).X.toSchPseudofunctor.obj (.mk (op (Spec (W.left.residueField w)))) :=
    (inclFibre (F := L.val) (Spec (W.left.residueField w)) (p ≫ W.hom)).obj Lz
  let φ := (R.stageToColimitOver i).left
  have hf := (Classical.choose_spec (Stack.points_map_continuous φ)).2
  obtain ⟨y, hy⟩ := hsurj (StackPoints.mk (X := (R.stackOver).X) ⟨_, hR, o⟩)
  obtain ⟨⟨T0, hT0, x0⟩, rfl⟩ := Quot.exists_rep
    (show StackPoints ((R.stages.stageOver i).X) from y)
  have h1 : StackPoints.mk (X := (R.stackOver).X) ⟨T0, hT0, (φ.app (.mk (op T0))).toFunctor.obj x0⟩ =
      StackPoints.mk (X := (R.stackOver).X) ⟨_, hR, o⟩ := by
    exact (Stack.points_map_apply_mk φ _ hf T0 hT0 x0).symm.trans
      ((congrArg _ (StackPoints.mk_eq_quot_mk _)).trans hy)
  rw [StackPoints.mk_eq_mk, StackPoints.eqvGen_rel_iff] at h1
  obtain ⟨M, hM, i', j, ⟨e⟩⟩ := Stack.StackPoints.rel_iff.mp h1
  let x1 := ((R.stages.stageOver i).X.toSchPseudofunctor.map i'.op.toLoc).toFunctor.obj x0
  have e1 : (φ.app (.mk (op M))).toFunctor.obj x1 ≅
      ((R.stackOver).X.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj o :=
    (Cat.Hom.toNatIso (φ.naturality i'.op.toLoc)).app x0 ≪≫ e
  obtain ⟨g, x2, hx⟩ : ∃ (g : M ⟶ S) (x2 : Yi.val.obj ⟨op (Over.mk g)⟩),
      x1 = (inclFibre (F := Yi.val) M g).obj x2 :=
    ⟨_, _, (SliceExtension.mk_eta (F := Yi.val) x1).symm⟩
  have hc : Nonempty ((φ.app (.mk (op M))).toFunctor.obj ((inclFibre (F := Yi.val) M g).obj x2) ≅
      (inclFibre (F := L.val) M g).obj
        (((R.colimit.cocone.leg i).hom.app ⟨op (Over.mk g)⟩).toFunctor.obj x2)) := by
    obtain ⟨c, hc⟩ := Stack.StackOver.ofSliceMap_comparison Yi.property.1 L.property.1
      Yi.property.2 L.property.2 (R.colimit.cocone.leg i).hom
    have := Stack.nonempty_inclFibre_iso_of_comparison Yi.property.1 L.property.1
      Yi.property.2 L.property.2 (R.colimit.cocone.leg i).hom _ c hc M g x2
    rwa [← R.stageToColimitOver_def i] at this
  obtain ⟨c⟩ := hc
  let V : Over S := Over.mk (j ≫ p ≫ W.hom)
  let qj : V ⟶ Vp := Over.homMk j
  let q : V ⟶ W := qj ≫ qp
  let z2 := (Ym.val.map q.op.toLoc).toFunctor.obj z
  have e2 : ((R.stackOver).X.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj o ≅
      (inclFibre (F := L.val) M (j ≫ p ≫ W.hom)).obj
        (((R.colimit.cocone.leg m).hom.app ⟨op V⟩).toFunctor.obj z2) := by
    refine eqToIso (Stack.pullObj_mk (F := L.val) (w₁ := p ≫ W.hom) qj Lz).symm ≪≫
      (inclFibre (F := L.val) M (j ≫ p ≫ W.hom)).mapIso ?_
    refine ((Cat.Hom.toNatIso ((R.colimit.cocone.leg m).hom.naturality qj.op.toLoc)).app z').symm ≪≫
      ((R.colimit.cocone.leg m).hom.app ⟨op V⟩).toFunctor.mapIso ?_
    exact ((Cat.Hom.toNatIso (Ym.val.mapComp qp.op.toLoc qj.op.toLoc)).app z).symm
  have d : (inclFibre (F := L.val) M g).obj
        (((R.colimit.cocone.leg i).hom.app ⟨op (Over.mk g)⟩).toFunctor.obj x2) ≅
      (inclFibre (F := L.val) M (j ≫ p ≫ W.hom)).obj
        (((R.colimit.cocone.leg m).hom.app ⟨op V⟩).toFunctor.obj z2) :=
    c.symm ≪≫ eqToIso (congrArg (φ.app (.mk (op M))).toFunctor.obj hx.symm) ≪≫ e1 ≪≫ e2
  obtain rfl : g = j ≫ p ≫ W.hom := Stack.eq_of_inclFibre_iso d
  have d' : ((R.colimit.cocone.leg i).hom.app ⟨op V⟩).toFunctor.obj x2 ≅
      ((R.colimit.cocone.leg m).hom.app ⟨op V⟩).toFunctor.obj z2 :=
    (inclFibre (F := L.val) M (j ≫ p ≫ W.hom)).preimageIso d
  have θ := (TauCeti.CategoryTheory.Pseudofunctor.eval Cat.{u, u + 1}
    (⟨op V⟩ : LocallyDiscrete (Over S)ᵒᵖ)).toPrelaxFunctor.map₂Iso
    ((stackUnderlying (Scheme.fppfTopology.over S)).toPrelaxFunctor.map₂Iso
      (R.colimit.cocone.compare a))
  have := (hff V).1
  have := (hff V).2
  refine ⟨V, q, ?_, x2, ⟨((R.colimit.cocone.leg m).hom.app ⟨op V⟩).toFunctor.preimageIso
    ((Cat.Hom.toNatIso θ).app x2 ≪≫ d')⟩⟩
  obtain ⟨κ, hκ, ⟨eM⟩⟩ := hM
  have := hκ.toField
  let t : M := eM.inv (Classical.choice (inferInstance : Nonempty (Spec κ)))
  exact ⟨t, W.left.fromSpecResidueField_apply w (j t)⟩

end HodgeAtoms
