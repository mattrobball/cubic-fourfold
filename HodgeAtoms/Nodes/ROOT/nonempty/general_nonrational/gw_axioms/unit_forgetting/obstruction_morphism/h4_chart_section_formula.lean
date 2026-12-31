module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_curve_space_section_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf_pointOf_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono.api

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
open MarkedCurveSections
set_option backward.isDefEq.respectTransparency false in
/-- Compute the section in the curve chart on an arbitrary representative of a fibre point. -/
theorem forgettingChartSectionFormula {n : ℕ} {S : Scheme.{0}}
    (iC : (universalPrestableCurve.{0} n).over S ⟶
      (Over.forget S).op.toPseudofunctor.comp
        (sliceExtension ((universalPrestableCurve.{0} n).over S)))
    (iB : prestableCurveStack n S ⟶
      (Over.forget S).op.toPseudofunctor.comp
        (sliceExtension (prestableCurveStack n S)))
    (q : sliceExtension ((universalPrestableCurve.{0} n).over S) ⟶
      sliceExtension (prestableCurveStack n S))
    (bCurve : sliceExtension (prestableCurveStack n S) ⟶ markedCurveStack.{0} n)
    (ib : iB ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft bCurve ≅
      𝟙 (prestableCurveStack n S))
    (iq : iC ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft q ≅
      (universalPrestableCurve.{0} n).projectionOver S ≫ iB)
    (hC : IsSliceInclusion.{1, 0, 0, 1} ((universalPrestableCurve.{0} n).over S) iC)
    (hB : IsSliceInclusion.{1, 0, 0, 1} (prestableCurveStack n S) iB)
    {T' : Scheme.{0}}
    (h' : (schemeStack T').toSchPseudofunctor ⟶
      sliceExtension (prestableCurveStack n S))
    (R' : SpaceRep q h') :
    let idT' : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩ := ⟨⟨𝟙 T'⟩⟩
    let tCurve : (schemeStack T').toSchPseudofunctor ⟶ markedCurveStack n := h' ≫ bCurve
    let X₀ : MarkedCurveSections.Family n T' := (tCurve.app ⟨op T'⟩).toFunctor.obj idT'
    let Ccurve : MarkedCurveFamily T' n := MarkedCurveSections.familyOf X₀
    ∃ eR : R'.space ≅ Ccurve.space.left.obj,
      eR.hom ≫ Ccurve.space.hom.hom = R'.toBase ∧
      ∀ (W : Scheme.{0}) (z : (TauCeti.Stack.twoFiberProduct q h').obj ⟨op W⟩)
        (v : W ⟶ T') (_hv : z.snd.down.as = v)
        (hw : ((schemeStack T').toSchPseudofunctor.map v.op.toLoc).toFunctor.obj idT' = z.snd)
        (k : W ⟶ S) (c₀ : ((universalPrestableCurve.{0} n).over S).obj ⟨op (Over.mk k)⟩)
        (l : z.fst ≅ (iC.app ⟨op (Over.mk k)⟩).toFunctor.obj c₀),
        ∃ pt : (pullback Ccurve.space.hom.hom (yoneda.map v)).obj (op W),
          (pullback.fst Ccurve.space.hom.hom (yoneda.map v)).app (op W) pt =
            eR.hom.app (op W) (R'.pointOf z) ∧
          (familyHom (fibreCurveComparison q bCurve h' v idT' z hw ≫
            (bCurve.app ⟨op W⟩).toFunctor.map ((q.app ⟨op W⟩).toFunctor.map l.hom) ≫
            liftCurveComparison ((universalPrestableCurve.{0} n).projectionOver S)
              iC iB q bCurve ib iq (s := ⟨op (Over.mk k)⟩) c₀)).left.hom.app (op W) pt =
          c₀.val.section_.hom.app (op W) (𝟙 W) := by
  intro idT' tCurve X₀ Ccurve
  obtain ⟨eR, he, hs⟩ := stableMapCurveSpaceSectionIso iC iB q bCurve ib iq hC hB h' R'
  refine ⟨eR, he, ?_⟩
  intro W z v hv hw k c₀ l
  let x := R'.pointOf z
  let y := R'.objOf x
  let d := Ccurve.space.hom.hom
  have hx : R'.toBase.app (op W) x = v := (R'.toBase_pointOf z).trans hv
  have hy : ((schemeStack T').toSchPseudofunctor.map v.op.toLoc).toFunctor.obj idT' = y.snd := by
    have h := R'.objOf_snd x
    rw [hx] at h
    exact hw.trans ((ULift.ext (Discrete.ext hv)).trans ((schemePt_eq_mk v).symm.trans h.symm))
  let a := eR.hom.app (op W) x
  have ha : yonedaEquiv.symm a ≫ d = 𝟙 (yoneda.obj W) ≫ yoneda.map v := by
    rw [Category.id_comp]
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact (congrArg (fun j => j.app (op W) x) he).trans (hx.trans (Category.id_comp v).symm)
  let φ := pullback.lift _ _ ha
  let pt := φ.app (op W) (𝟙 W)
  have hf : (pullback.fst d (yoneda.map v)).app (op W) pt = a :=
    (congrArg (fun j => j.app (op W) (𝟙 W)) (pullback.lift_fst _ _ ha)).trans
      (yonedaEquiv.apply_symm_apply a)
  have hg : (pullback.snd d (yoneda.map v)).app (op W) pt = 𝟙 W :=
    congrArg (fun j => j.app (op W) (𝟙 W)) (pullback.lift_snd _ _ ha)
  obtain ⟨g⟩ := R'.objOf_pointOf_iso z
  let ec := (((CategoricalPullback.π₁ _ _).mapIso g) ≪≫ l).symm
  refine ⟨pt, hf, ?_⟩
  have hh := hs W x v hx hy k c₀ ec pt hf hg
  let Q := (q.app ⟨op W⟩).toFunctor
  let H := (h'.app ⟨op W⟩).toFunctor
  let B := (bCurve.app ⟨op W⟩).toFunctor
  have hsq : y.iso.inv ≫ Q.map g.hom.fst = H.map g.hom.snd ≫ z.iso.inv := by
    have h : Q.map g.hom.fst ≫ z.iso.hom = y.iso.hom ≫ H.map g.hom.snd := g.hom.w
    erw [Iso.inv_comp_eq, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hcomp : fibreCurveComparison q bCurve h' v idT' y hy ≫ B.map (Q.map ec.inv) =
      fibreCurveComparison q bCurve h' v idT' z hw ≫ B.map (Q.map l.hom) := by
    have hc : ec.inv = g.hom.fst ≫ l.hom := rfl
    have ht : (tCurve.app ⟨op W⟩).toFunctor.map (eqToHom hy) ≫ B.map (H.map g.hom.snd) =
        (tCurve.app ⟨op W⟩).toFunctor.map (eqToHom hw) := by
      exact ((tCurve.app ⟨op W⟩).toFunctor.map_comp _ g.hom.snd).symm.trans
        (congrArg _ (HodgeAtoms.schemeStack_hom_subsingleton _ _ _))
    let N := (tCurve.naturality v.op.toLoc).inv.toNatTrans.app idT'
    let L := (tCurve.app ⟨op W⟩).toFunctor
    rw [fibreCurveComparison_def, fibreCurveComparison_def]
    change (N ≫ L.map (eqToHom hy) ≫ B.map y.iso.inv) ≫ B.map (Q.map ec.inv) =
      (N ≫ L.map (eqToHom hw) ≫ B.map z.iso.inv) ≫ B.map (Q.map l.hom)
    have hsq' : B.map y.iso.inv ≫ B.map (Q.map g.hom.fst) =
        B.map (H.map g.hom.snd) ≫ B.map z.iso.inv := by
      rw [← B.map_comp, hsq, B.map_comp]
    erw [hc, Q.map_comp, B.map_comp]
    simp only [Category.assoc]
    erw [← Category.assoc (B.map y.iso.inv), hsq', Category.assoc (B.map (H.map g.hom.snd)),
      ← Category.assoc (L.map (eqToHom hy)), ht]
  erw [← Category.assoc (fibreCurveComparison q bCurve h' v idT' z hw), ← hcomp,
    Category.assoc (fibreCurveComparison q bCurve h' v idT' y hy)]
  exact hh

end HodgeAtoms.Stack
