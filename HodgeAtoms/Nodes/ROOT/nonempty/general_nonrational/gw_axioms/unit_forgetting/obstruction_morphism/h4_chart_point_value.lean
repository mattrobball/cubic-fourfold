module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h4_chart_section_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h4_chart_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.family_hom_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.test_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_aux.api
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
open MarkedCurveSections
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- A fibre point in a chart classified by a slice family evaluates to its
transported section followed by the restriction projection. -/
theorem forgettingChartPointValue {n : ℕ} {S : Scheme.{0}}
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
    {M₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}} {M : SchPseudofunctor.{0}}
    (p₀ : M₀ ⟶ prestableCurveStack n S)
    (iM : M₀ ⟶ (Over.forget S).op.toPseudofunctor.comp M)
    (p : M ⟶ sliceExtension (prestableCurveStack n S))
    (ip : iM ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft p ≅ p₀ ≫ iB)
    (T : Over S) (H : (schemeStack T.left).toSchPseudofunctor ⟶ M)
    (u : M₀.obj ⟨op T⟩)
    (σ : (H.app ⟨op T.left⟩).toFunctor.obj ⟨⟨𝟙 T.left⟩⟩ ≅ (iM.app ⟨op T⟩).toFunctor.obj u)
    (R : SpaceRep q (H ≫ p)) :
    let X := (p₀.app ⟨op T⟩).toFunctor.obj u
    ∃ θ : R.space ≅ (familyOf X).space.left.obj,
      θ.hom ≫ (familyOf X).space.hom.hom = R.toBase ∧
      ∀ (W : Over S) (f : W ⟶ T)
        (z : (TauCeti.Stack.twoFiberProduct q (H ≫ p)).obj ⟨op W.left⟩)
        (_hv : z.snd.down.as = f.left)
        (hw : ((schemeStack T.left).toSchPseudofunctor.map f.left.op.toLoc).toFunctor.obj
          ⟨⟨𝟙 T.left⟩⟩ = z.snd),
        let s := (⟨op W⟩ : LocallyDiscrete (Over S)ᵒᵖ)
        let t := (⟨op W.left⟩ : LocallyDiscrete Scheme.{0}ᵒᵖ)
        let y := (M₀.map f.op.toLoc).toFunctor.obj u
        let τ := (H.app t).toFunctor.mapIso (eqToIso hw.symm) ≪≫
          (Cat.Hom.toNatIso (H.naturality f.left.op.toLoc)).app ⟨⟨𝟙 T.left⟩⟩ ≪≫
          (M.map f.left.op.toLoc).toFunctor.mapIso σ ≪≫
          ((Cat.Hom.toNatIso (iM.naturality f.op.toLoc)).app u).symm
        ∀ (c : ((universalPrestableCurve.{0} n).over S).obj s)
          (l : z.fst ≅ (iC.app s).toFunctor.obj c)
          (ε : c.obj ≅ (p₀.app s).toFunctor.obj y),
        (q.app t).toFunctor.map l.hom ≫ (iq.hom.as.app s).toNatTrans.app c ≫
          (iB.app s).toFunctor.map ε.hom =
        z.iso.hom ≫ (p.app t).toFunctor.map τ.hom ≫ (ip.hom.as.app s).toNatTrans.app y →
        θ.hom.app (op W.left) (R.pointOf z) =
          (c.val.section_.hom ≫ (familyHom ε.hom).left.hom ≫
            (familyHom ((p₀.naturality f.op.toLoc).hom.toNatTrans.app u)).left.hom ≫
            pullback.fst (familyOf X).space.hom.hom (yoneda.map f.left)).app (op W.left) (𝟙 W.left) := by
  intro X
  let x : (schemeStack T.left).toSchPseudofunctor.obj ⟨op T.left⟩ := ⟨⟨𝟙 T.left⟩⟩
  let F := (H ≫ p) ≫ bCurve
  let X₀ : Family n T.left := (F.app ⟨op T.left⟩).toFunctor.obj x
  let m : X₀ ⟶ X := (bCurve.app ⟨op T.left⟩).toFunctor.map
    ((p.app ⟨op T.left⟩).toFunctor.map σ.hom) ≫ liftCurveComparison p₀ iM iB p bCurve ib ip u
  have hm : IsIso m := by
    let j := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ip ⟨op T⟩)).app u
    let k := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ib ⟨op T⟩)).app X
    have hj : j.hom = (ip.hom.as.app ⟨op T⟩).toNatTrans.app u := by
      simp only [j, Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    have hk : k.hom = (ib.hom.as.app ⟨op T⟩).toNatTrans.app X := by
      simp only [k, Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    unfold m
    erw [liftCurveComparison_def, ← hj, ← hk]
    exact IsIso.comp_isIso
  let j : (familyOf X₀).space.left.obj ≅ (familyOf X).space.left.obj :=
    ⟨(familyHom m).left.hom, (familyHom (inv m)).left.hom,
      by rw [← familyHom_comp_left_hom, IsIso.hom_inv_id, familyHom_id_left_hom_aux],
      by rw [← familyHom_comp_left_hom, IsIso.inv_hom_id, familyHom_id_left_hom_aux]; rfl⟩
  obtain ⟨e, he, hs⟩ := forgettingChartSectionFormula iC iB q bCurve ib iq hC hB (H ≫ p) R
  refine ⟨e ≪≫ j, ?_, ?_⟩
  · have hj : j.hom ≫ (familyOf X).space.hom.hom = (familyOf X₀).space.hom.hom :=
      congrArg (·.hom) (Over.w (familyHom m))
    erw [Iso.trans_hom, Category.assoc, hj]
    exact he
  intro W f z hv hw s t y τ c l ε hz
  obtain ⟨pt, hf, hg⟩ := hs W.left z f.left hv hw W.hom c l
  let L := liftCurveComparison ((universalPrestableCurve.{0} n).projectionOver S)
    iC iB q bCurve ib iq (s := s) c
  let B := (bCurve.app t).toFunctor
  let Q := (q.app t).toFunctor
  let P := (p.app t).toFunctor
  let C := fibreCurveComparison q bCurve (H ≫ p) f.left x z hw ≫ B.map (Q.map l.hom) ≫ L
  let a := (p₀.naturality f.op.toLoc).hom.toNatTrans.app u
  have hformula : (C ≫ ε.hom) ≫ a =
      ((markedCurveStack n).map f.left.op.toLoc).toFunctor.map m := by
    have hr := forgettingChartRestriction p₀ iM iB p bCurve ib ip f H x u σ z.snd hw
    have hn : (ib.hom.as.app s).toNatTrans.app c.obj ≫ ε.hom =
        B.map ((iB.app s).toFunctor.map ε.hom) ≫
        (ib.hom.as.app s).toNatTrans.app ((p₀.app s).toFunctor.obj y) :=
      ((ib.hom.as.app s).toNatTrans.naturality ε.hom).symm
    have hgl : z.iso.inv ≫ Q.map l.hom ≫ (iq.hom.as.app s).toNatTrans.app c ≫
        (iB.app s).toFunctor.map ε.hom = P.map τ.hom ≫ (ip.hom.as.app s).toNatTrans.app y := by
      erw [hz, Iso.inv_hom_id_assoc]
    unfold C L
    rw [fibreCurveComparison_def, liftCurveComparison_def]
    simp only [Category.assoc]
    erw [← Category.assoc ((ib.hom.as.app s).toNatTrans.app c.obj), hn]
    simp only [Category.assoc]
    erw [← B.map_comp_assoc ((iq.hom.as.app s).toNatTrans.app c),
      ← B.map_comp_assoc (Q.map l.hom), ← B.map_comp_assoc z.iso.inv, hgl, B.map_comp (P.map τ.hom)]
    rw [liftCurveComparison_def] at hr
    simp only [Category.assoc] at hr ⊢
    exact hr
  have htotal := familyHom_restrict_fst n f.left m
  erw [← hformula, familyHom_comp_left_hom, familyHom_comp_left_hom,
    Category.assoc, Category.assoc] at htotal
  have hpt := congrArg (fun g => g.app (op W.left) pt) htotal
  change (familyHom m).left.hom.app (op W.left) (e.hom.app (op W.left) (R.pointOf z)) = _
  erw [← hf, ← hpt]
  change ((familyHom ε.hom).left.hom ≫ (familyHom a).left.hom ≫
    pullback.fst (familyOf X).space.hom.hom (yoneda.map f.left)).app (op W.left)
      ((familyHom C).left.hom.app (op W.left) pt) = _
  erw [hg]
  rfl

end HodgeAtoms.Stack
