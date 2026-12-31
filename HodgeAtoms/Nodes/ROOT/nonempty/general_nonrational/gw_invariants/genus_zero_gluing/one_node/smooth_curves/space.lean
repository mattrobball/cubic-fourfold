module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.stable_map_slice_charts.universal_curve_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model_total_aux
import HodgeAtoms.Nodes.def.stack_layer.slice_extension.fiber_core
import HodgeAtoms.Nodes.def.stack_layer.slice_extension.is_prestack_public.inclFibre

public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] CategoryTheory.uliftCategory CategoryTheory.Pseudofunctor.StrongTrans.homCategory
set_option backward.isDefEq.respectTransparency false

open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open MarkedCurveSections

/-- Over a slice chart the universal curve is represented by the total space
of the marked family at the identity, with its given structure map. -/
theorem universalCurveSlice_chartSpace {S M : Scheme.{0}} {n : ℕ}
    (q : (schemeStack M).toSchPseudofunctor ⟶ sliceExtension (prestableCurveStack n S)) :
    let z := (q.app ⟨op M⟩).toFunctor.obj
      (show ULift.{1} (Discrete (M ⟶ M)) from ⟨⟨𝟙 _⟩⟩)
    let z' : (prestableCurveStack n S).obj ⟨op (Over.mk (SliceExtension.g z))⟩ :=
      (SliceExtension.base_eq z).symm ▸ z.1.fiber
    ∃ (R : SpaceRep (sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver S)) q)
      (e : (familyOf z').space.left.obj ≅ R.space),
      e.hom ≫ R.toBase = (familyOf z').space.hom.hom := by
  intro z z'
  obtain ⟨i,b,hi,⟨ib⟩,hr⟩ := exists_universalCurveSlice_classifying S n
  let U := Over.mk (SliceExtension.g z)
  let y := ((q ≫ b).app ⟨op M⟩).toFunctor.obj
    (show ULift.{1} (Discrete (M ⟶ M)) from ⟨⟨𝟙 _⟩⟩)
  have hz : (i.app ⟨op U⟩).toFunctor.obj z' = z := by
    rw [hi.choose U]
    exact SliceExtension.mk_eta z
  let eb : y ≅ z' :=
    (b.app ⟨op M⟩).toFunctor.mapIso (eqToIso hz.symm) ≪≫
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ib ⟨op U⟩)).app z'
  obtain ⟨R,e,he,_⟩ := (universalPrestableCurve.{0} n).fibres M (q ≫ b)
  obtain ⟨R',d,hd⟩ := hr M q R
  refine ⟨R', curveModelSpaceIsoOfIso eb.symm ≪≫ e ≪≫ d.symm, ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← hd, Iso.inv_hom_id_assoc, he]
  exact curveModelSpaceHomCompOfIso eb.symm

end HodgeAtoms.Stack
