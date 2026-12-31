module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import HodgeAtoms.Nodes.def.stack_layer.users.concepts.universal_stable_marked_curve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_schemes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.ofPointed_genusZero
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullObj_g
import TauCeti.CategoryTheory.Sites.Descent.Yoneda

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.def.stack_layer.slice_extension

attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms.Stack

universe u

/-- Stable curves give charts by forgetting the extra markings without contraction. -/
@[blueprint "stable_marking_forgetful_charts"]
theorem stableMarkingForgetfulCharts (S : Scheme.{u}) (n : ℕ) :
    let F := prestableCurveStack n S
    let I := {m : ℕ // 3 ≤ n + m}
    ∀ (hG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩))
      (hS : F.IsStack (Scheme.fppfTopology.over S)),
      let B := StackOver.ofSlice F hG hS
      ∃ (M : I → Over S)
        (q : ∀ m, StackInGroupoids.Hom (schemeStack (M m).left) B.X),
        (∀ m, LocallyOfFinitePresentation (M m).hom ∧
          homOfStrongTrans ((q m).vcomp B.toBase) = yoneda.map (M m).hom ∧
          ∃ U : universalStableMarkedCurve (M m) (n + m.val),
            let D := (markedCurveFamilies n).obj ⟨op (M m).left⟩
            let z := ((q m).app ⟨op (M m).left⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete ((M m).left ⟶ (M m).left)) from ⟨⟨𝟙 _⟩⟩)
            let z' : F.obj ⟨op (Over.mk (SliceExtension.g z))⟩ :=
              (SliceExtension.base_eq z).symm ▸ z.1.fiber
            let C := ((ShrinkHoms.inverse D).obj z').obj.of
            ∃ e : yoneda.obj U.family.obj.of.obj.curve.total ≅ C.space.left.obj,
              e.hom ≫ C.space.hom.hom = yoneda.map U.family.obj.of.obj.curve.toBase ∧
              ∀ i : Fin n,
                yoneda.map (U.family.obj.of.obj.curve.marking (Fin.castAdd m.val i)) ≫ e.hom =
                  (C.marking i).hom) := by
  intro F I hG hS B
  have hEx : ∀ m : I,
      ∃ (Mm : Over S) (qm : StackInGroupoids.Hom (schemeStack Mm.left) B.X),
        LocallyOfFinitePresentation Mm.hom ∧
        homOfStrongTrans (qm.vcomp B.toBase) = yoneda.map Mm.hom ∧
        ∃ U : universalStableMarkedCurve Mm (n + m.val),
          let D := (markedCurveFamilies n).obj ⟨op Mm.left⟩
          let z := (qm.app ⟨op Mm.left⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (Mm.left ⟶ Mm.left)) from ⟨⟨𝟙 _⟩⟩)
          let z' : F.obj ⟨op (Over.mk (SliceExtension.g z))⟩ :=
            (SliceExtension.base_eq z).symm ▸ z.1.fiber
          let C := ((ShrinkHoms.inverse D).obj z').obj.of
          ∃ e : yoneda.obj U.family.obj.of.obj.curve.total ≅ C.space.left.obj,
            e.hom ≫ C.space.hom.hom = yoneda.map U.family.obj.of.obj.curve.toBase ∧
            ∀ i : Fin n,
              yoneda.map (U.family.obj.of.obj.curve.marking (Fin.castAdd m.val i)) ≫ e.hom =
                (C.marking i).hom := by
    intro m
    rcases stableMarkedCurveSchemes.{u} (n + m.val) m.property with ⟨MZ, _, UZ, hB⟩
    rcases hB S with ⟨Mm, hLfp, U, _⟩
    let P_full : PointedPrestableFamily Mm.left (n + m.val) := U.family.obj.of.obj.curve
    let P_n : PointedPrestableFamily Mm.left n := P_full.reindex (Fin.castAddEmb m.val)
    let C₀ : MarkedCurveFamily Mm.left n := MarkedCurveFamily.ofPointed P_n
    have hG0 : Stack.GenusZero P_n.toBase := U.family.obj.of.property
    have hC₀ : C₀.GenusZero := MarkedCurveFamily.ofPointed_genusZero hG0
    let D := (markedCurveFamilies n).obj ⟨op Mm.left⟩
    let objFam : D := ⟨Core.mk C₀, hC₀⟩
    let x₀ : F.obj ⟨op (Over.mk Mm.hom)⟩ := (ShrinkHoms.functor D).obj objFam
    let y : B.X.toSchPseudofunctor.obj ⟨op Mm.left⟩ := SliceExtension.mk Mm.hom x₀
    let qm : StackInGroupoids.Hom (schemeStack Mm.left) B.X :=
      Pseudofunctor.yonedaPullbackObj.{u + 1} B.X.toSchPseudofunctor Mm.left y
    refine ⟨Mm, qm, hLfp, ?_, U, ?_⟩
    · ext T f
      have hpull : (qm.app ⟨T⟩).toFunctor.obj ⟨⟨f⟩⟩ = (SliceExtension.pull f).obj y :=
        Pseudofunctor.yonedaPullbackApp_toFunctor_obj.{u + 1} B.X.toSchPseudofunctor Mm.left y ⟨T⟩ ⟨⟨f⟩⟩
      change SliceExtension.g ((qm.app ⟨T⟩).toFunctor.obj ⟨⟨f⟩⟩) = f ≫ Mm.hom
      rw [hpull, SliceExtension.pullObj_g f y, SliceExtension.mk_g]
    · dsimp only
      let z := (qm.app ⟨op Mm.left⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (Mm.left ⟶ Mm.left)) from ⟨⟨𝟙 _⟩⟩)
      let z' : F.obj ⟨op (Over.mk (SliceExtension.g z))⟩ :=
        (SliceExtension.base_eq z).symm ▸ z.1.fiber
      let C := ((ShrinkHoms.inverse D).obj z').obj.of
      let Mpt : LocallyDiscrete Scheme.{u}ᵒᵖ := ⟨op Mm.left⟩
      let f_id : Mpt ⟶ Mpt :=
        (Over.forget S).op.toPseudofunctor.map
          (Over.homMk (𝟙 Mm.left) rfl :
            Over.mk (𝟙 Mm.left ≫ Mm.hom) ⟶ Over.mk Mm.hom).op.toLoc
      have hid : f_id = 𝟙 Mpt := by
        change ((𝟙 Mm.left).op).toLoc = 𝟙 Mpt
        rw [op_id]
        exact Quiver.Hom.id_toLoc (op Mm.left)
      have hz' : (z' : (markedCurveStack n).obj Mpt) =
          ((markedCurveStack n).map (𝟙 Mpt)).toFunctor.obj x₀ := by
        change ((markedCurveStack n).map f_id).toFunctor.obj x₀ =
          ((markedCurveStack n).map (𝟙 Mpt)).toFunctor.obj x₀
        exact congrArg (fun g : Mpt ⟶ Mpt => ((markedCurveStack n).map g).toFunctor.obj x₀) hid
      let isoX : (x₀ : (markedCurveStack n).obj Mpt) ≅ z' :=
        ((Cat.Hom.toNatIso ((markedCurveStack n).mapId Mpt)).app x₀).symm ≪≫
          eqToIso hz'.symm
      let isoD : objFam ≅ (ShrinkHoms.inverse D).obj z' :=
        ((ShrinkHoms.equivalence D).unitIso.app objFam) ≪≫
          (ShrinkHoms.inverse D).mapIso isoX
      let eMCF : C₀ ≅ C := isoD.hom.hom.iso
      let e : yoneda.obj U.family.obj.of.obj.curve.total ≅ C.space.left.obj :=
        { hom := eMCF.hom.1.left.hom
          inv := eMCF.inv.1.left.hom
          hom_inv_id := by
            have h := congrArg (fun φ : C₀ ⟶ C₀ => φ.1.left.hom) eMCF.hom_inv_id
            rw [MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.id_left_hom] at h
            exact h
          inv_hom_id := by
            have h := congrArg (fun φ : C ⟶ C => φ.1.left.hom) eMCF.inv_hom_id
            rw [MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.id_left_hom] at h
            exact h }
      refine ⟨e, ?_, fun i => ?_⟩
      · have hw := congrArg InducedCategory.Hom.hom (Over.w eMCF.hom.1)
        exact hw
      · exact congrArg InducedCategory.Hom.hom (eMCF.hom.2 i)
  exact ⟨fun m => (hEx m).choose, fun m => (hEx m).choose_spec.choose,
    fun m => (hEx m).choose_spec.choose_spec⟩

end HodgeAtoms.Stack
