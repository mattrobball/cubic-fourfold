module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.insertion_chart_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.prestable_extra_mark_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.universal_stable_map_lift_genus_zero_fibres.sliceExtension_mk_pull_iso
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre

public section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
open MarkedCurveSections

set_option backward.isDefEq.respectTransparency false in
/-- On any test, a marked chart classifies each pointed model of its pullback. -/
@[blueprint "HodgeAtoms.Stack.insertion_target_chart"]
theorem insertion_target_chart {n : ℕ} {S T : Scheme.{0}}
    (h : (schemeStack T).toSchPseudofunctor ⟶ sliceExtension (prestableCurveStack n S))
    (D : PointedPrestableFamily T n) :
    let idT : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩ := ⟨⟨𝟙 T⟩⟩
    let z := (h.app ⟨op T⟩).toFunctor.obj idT
    let z' : (prestableCurveStack n S).obj ⟨op (Over.mk (SliceExtension.g z))⟩ :=
      (SliceExtension.base_eq z).symm ▸ z.1.fiber
    let C := familyOf z'
    ∀ (e : yoneda.obj D.total ≅ C.space.left.obj),
      e.hom ≫ C.space.hom.hom = yoneda.map D.toBase →
      (∀ j, yoneda.map (D.marking j) ≫ e.hom = (C.marking j).hom) →
      ∀ (W : Scheme.{0}) (l : W ⟶ T) (k : W ⟶ S), k = l ≫ SliceExtension.g z →
        ∀ (P : PointedPrestableFamily W n) (v : P.total ⟶ D.total),
          IsPullback v P.toBase D.toBase l →
          (∀ j, P.marking j ≫ v = l ≫ D.marking j) →
          ∀ y : (prestableCurveStack n S).obj ⟨op (Over.mk k)⟩,
            (MarkedCurveFamily.ofPointed P ≅ familyOf y) →
            Nonempty (SliceExtension.mk k y ≅ (h.app ⟨op W⟩).toFunctor.obj ⟨⟨l⟩⟩) := by
  intro idT z z' C e hb hm W l k hk P v hp hv y i
  subst k
  obtain ⟨b,_⟩ := insertion_chart_model D C e hb hm l P v hp hv
  let B := prestableCurveStack n S
  let g := SliceExtension.g z
  let f : Over.mk (l ≫ g) ⟶ Over.mk g := Over.homMk l rfl
  let a := (B.map f.op.toLoc).toFunctor.obj z'
  let F := (markedCurveFamilies n).obj ⟨op W⟩
  let j : (ShrinkHoms.inverse F).obj y ≅ (ShrinkHoms.inverse F).obj a :=
    ObjectProperty.isoMk _ (Core.isoMk (i.symm ≪≫ b))
  let m : y ≅ a := (ShrinkHoms.functor F).mapIso j
  let p := ((schemeStack T).toSchPseudofunctor.map l.op.toLoc).toFunctor.obj idT
  have he : p = (show (schemeStack T).toSchPseudofunctor.obj ⟨op W⟩ from ⟨⟨l⟩⟩) :=
    congrArg (fun t : W ⟶ T => ULift.up.{1} (Discrete.mk t)) (Category.comp_id l)
  let r := ((sliceExtension B).map l.op.toLoc).toFunctor
  exact ⟨(inclFibre (F := B) W (l ≫ g)).mapIso m ≪≫
    sliceExtension_mk_pull_iso B g l z' ≪≫ r.mapIso (eqToIso (SliceExtension.mk_eta z)) ≪≫
    ((Cat.Hom.toNatIso (h.naturality l.op.toLoc)).app idT).symm ≪≫
    (h.app ⟨op W⟩).toFunctor.mapIso (eqToIso he)⟩

end HodgeAtoms.Stack
