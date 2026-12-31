module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.label_loop
public import HodgeAtoms.Nodes.Concepts.stable_map_labelled_curve_forgetting
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.degreeStableMapCoherentAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_glued
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_data_public.Family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.forgetting_witness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.label_forgetting.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.quotient_label_support
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families_public.id_left_hom
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families_public.comp_left_hom
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "v[" T ", " U "]" => (yonedaGrp.obj T).singleObjSection.toFunctor.obj (op U)

set_option backward.isDefEq.respectTransparency false in
/-- Let `α` be a transformation from a trivial torus action to the action on stable maps, and
`d` the chosen transformation forgetting the target. The marked curve that `α` followed by `d`
attaches to a point `x` is the curve of the stable map that `α` attaches to `x`: there is one
isomorphism of total spaces, over the base and matching the markings, under which the map of
total spaces of the label loop of every `g` is the curve map of the label `g`. -/
theorem bigJFixed_label_loop_total (Y : SmoothProjectiveComplexVariety) (T : Grp (Over S))
    (hT : IsSplitTorusOver T) [ModObj T.X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let B := (degreeStableMapCoherentAction Y T hT n β).action
    ∀ {X : FppfSliceStack S} (α : (trivialCoherentAction (yonedaGrp.obj T) X.val).action ⟶ B)
      (U : Over S) (x : X.val.obj ⟨op U⟩),
    let d := (stableMapLabelledCurveForgetting Y T hT n β).choose
    let y := (α.app ⟨v[T, U]⟩).toFunctor.obj x
    let z₀ : MarkedCurveSections.Family n U.left := ((α ≫ d).app ⟨v[T, U]⟩).toFunctor.obj x
    let A := MarkedCurveSections.familyOf z₀
    ∃ τ : A.space.left.obj ≅ yoneda.obj y.obj.of.obj.curve.total,
      τ.hom ≫ yoneda.map y.obj.of.obj.curve.toBase = A.space.hom.hom ∧
      (∀ j, (A.marking j).hom ≫ τ.hom = yoneda.map (y.obj.of.obj.curve.marking j)) ∧
      ∀ g : U ⟶ T.X,
        let b : v[T, U] ⟶ v[T, U] := ⟨𝟙 _, g⟩
        let a : y ⟶ (B.map b.toLoc).toFunctor.obj y :=
          (α.app ⟨v[T, U]⟩).toFunctor.map ((X.val.mapId ⟨op U⟩).inv.toNatTrans.app x) ≫
            (α.naturality b.toLoc).hom.toNatTrans.app x
        HodgeAtoms.markedCurveTotalMap
            (bigJFixed_label_loop U x g (Y := markedCurveStack n) (α ≫ d)) ≫ τ.hom =
          τ.hom ≫ yoneda.map (a.hom.iso.hom.hom.curve.hom ≫
            pullback.fst y.obj.of.obj.curve.toBase (𝟙 U.left)) := by
  let := degreeStableMapProperty_isClosed Y n β
  intro B X α U x
  have hw : (stableMapLabelledCurveForgetting Y T hT n β).choose =
      stableMapLabelledCurveForgettingWitness Y T hT n β :=
    bigJFixed_forgetting_witness Y T hT n β
  rw [hw]
  intro d y z₀ A
  obtain ⟨e, he⟩ := bigJFixed_label_forgetting Y T hT n β U y
  have l₁ : e.inv.1.left.hom ≫ e.hom.1.left.hom = 𝟙 _ :=
    (MarkedCurveFamily.comp_left_hom _ _).symm.trans
      ((congrArg (fun m => m.1.left.hom) e.inv_hom_id).trans (MarkedCurveFamily.id_left_hom _))
  have l₂ : e.hom.1.left.hom ≫ e.inv.1.left.hom = 𝟙 _ :=
    (MarkedCurveFamily.comp_left_hom _ _).symm.trans
      ((congrArg (fun m => m.1.left.hom) e.hom_inv_id).trans (MarkedCurveFamily.id_left_hom _))
  refine ⟨⟨e.inv.1.left.hom, e.hom.1.left.hom, l₁, l₂⟩, ?_, ?_, ?_⟩
  · exact congrArg InducedCategory.Hom.hom (Over.w e.inv.1)
  · exact fun j => congrArg InducedCategory.Hom.hom (e.inv.2 j)
  · intro g b a
    have hz : bigJFixed_label_loop U x g (Y := markedCurveStack n) (α ≫ d) =
        ⟨𝟙 _, (d.app ⟨v[T, U]⟩).toFunctor.map a ≫ (d.naturality b.toLoc).hom.toNatTrans.app y⟩ := by
      refine coGrothendieck_hom_ext (bigJFixed_label_base U x g (α ≫ d)) ?_
      refine (bigJFixed_label_fiber U x g (α ≫ d)).trans (heq_of_eq ?_)
      refine (congrArg (_ ≫ ·)
        (Pseudofunctor.StrongTrans.comp_naturality_hom_app α d b.toLoc x)).trans ?_
      refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
      exact (CategoryTheory.Functor.map_comp (d.app ⟨v[T, U]⟩).toFunctor
        ((α.app ⟨v[T, U]⟩).toFunctor.map ((X.val.mapId ⟨op U⟩).inv.toNatTrans.app x))
        ((α.naturality b.toLoc).hom.toNatTrans.app x)).symm
    have h := he g a
    refine (congrArg (fun k => HodgeAtoms.markedCurveTotalMap k ≫ e.inv.1.left.hom) hz).trans ?_
    refine Eq.trans ?_ (congrArg (e.inv.1.left.hom ≫ ·) h)
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine Eq.trans ?_ (congrArg (· ≫ _) l₁.symm)
    refine Eq.trans ?_ (Category.id_comp _).symm
    exact Category.assoc _ _ _

end HodgeAtoms
