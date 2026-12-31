module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.insertion_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.insertion_chart_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.insertion_section_model
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families

public section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
open MarkedCurveSections
set_option backward.isDefEq.respectTransparency false in
/-- The universal curve over a smooth marking chart is a chart of the same
relative dimension. On every test it carries the tautological section. -/
@[blueprint "HodgeAtoms.Stack.insertion_source_chart"]
theorem insertion_source_chart {n : ℕ} {S : Scheme.{0}}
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
    (R : SpaceRep q h')
    (hCG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (((universalPrestableCurve.{0} n).over S).obj ⟨T⟩))
    (hCS : ((universalPrestableCurve.{0} n).over S).IsStack (Scheme.fppfTopology.over S))
    (hBG : ∀ T : (Over S)ᵒᵖ, IsGroupoid ((prestableCurveStack n S).obj ⟨T⟩))
    (hBS : (prestableCurveStack n S).IsStack (Scheme.fppfTopology.over S))
    (H : MorphismProperty Scheme.{0}) (hh : IsRepresentableWith (HoldsViaSome H) h')
    (D : PointedPrestableFamily T' n) :
    let idT' : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩ := ⟨⟨𝟙 T'⟩⟩
    let z := (h'.app ⟨op T'⟩).toFunctor.obj idT'
    let z' : (prestableCurveStack n S).obj ⟨op (Over.mk (SliceExtension.g z))⟩ :=
      (SliceExtension.base_eq z).symm ▸ z.1.fiber
    let C := familyOf z'
    ∀ (e : yoneda.obj D.total ≅ C.space.left.obj),
      e.hom ≫ C.space.hom.hom = yoneda.map D.toBase →
      (∀ j, yoneda.map (D.marking j) ≫ e.hom = (C.marking j).hom) →
      ∃ f : (schemeStack D.total).toSchPseudofunctor ⟶
          sliceExtension ((universalPrestableCurve.{0} n).over S),
        IsRepresentableWith (HoldsViaSome H) f ∧
        ∀ (W : Scheme.{0}) (l : W ⟶ D.total) (k : W ⟶ S),
          k = (l ≫ D.toBase) ≫ SliceExtension.g z →
          ∀ (P : PointedPrestableFamily W n) (v : P.total ⟶ D.total) (s : W ⟶ P.total),
            IsPullback v P.toBase D.toBase (l ≫ D.toBase) →
            (∀ j, P.marking j ≫ v = (l ≫ D.toBase) ≫ D.marking j) →
            s ≫ P.toBase = 𝟙 _ → s ≫ v = l →
            ∃ x : ((universalPrestableCurve.{0} n).over S).obj ⟨op (Over.mk k)⟩,
              Nonempty (SliceExtension.mk k x ≅ (f.app ⟨op W⟩).toFunctor.obj ⟨⟨l⟩⟩) ∧
              ∃ b : MarkedCurveFamily.ofPointed P ≅ familyOf x.obj,
                yoneda.map s ≫ b.hom.1.left.hom = x.val.section_.hom := by
  intro idT' z z' C e hb hm
  let X : Family n T' := (bCurve.app ⟨op T'⟩).toFunctor.obj z
  let A := familyOf X
  let t : LocallyDiscrete (Over S)ᵒᵖ := ⟨op (Over.mk (SliceExtension.g z))⟩
  have hzi : (iB.app t).toFunctor.obj z' = z :=
    (Functor.congr_obj (hB.1 _) z').trans (SliceExtension.mk_eta z)
  let u : z' ⟶ X := (ib.inv.as.app t).toNatTrans.app z' ≫
    (bCurve.app ⟨op T'⟩).toFunctor.map (eqToHom hzi)
  let j : C ≅ A := ((ShrinkHoms.inverse ((markedCurveFamilies n).obj ⟨op T'⟩)).map u).hom.iso
  let a : C.space.left.obj ≅ A.space.left.obj :=
    ⟨j.hom.1.left.hom,j.inv.1.left.hom,
      congrArg (fun t => t.1.left.hom) j.hom_inv_id,
      congrArg (fun t => t.1.left.hom) j.inv_hom_id⟩
  let E := e ≪≫ a
  have hE : E.hom ≫ A.space.hom.hom = yoneda.map D.toBase := by
    have hw : a.hom ≫ A.space.hom.hom = C.space.hom.hom :=
      congrArg InducedCategory.Hom.hom (Over.w j.hom.1)
    rw [show E.hom = e.hom ≫ a.hom from rfl,Category.assoc, hw, hb]
  have hEm (i : Fin n) : yoneda.map (D.marking i) ≫ E.hom = (A.marking i).hom := by
    rw [show E.hom = e.hom ≫ a.hom from rfl, ← Category.assoc, hm]
    exact congrArg InducedCategory.Hom.hom (j.hom.2 i)
  obtain ⟨r,_,hr⟩ := insertion_section_model iC iB q bCurve ib iq hC hB h' R
  let I := r ≪≫ E.symm
  obtain ⟨f,hf,hval⟩ := insertion_pullback_chart
    (U := (StackOver.ofSlice ((universalPrestableCurve.{0} n).over S) hCG hCS).X)
    (M := (StackOver.ofSlice (prestableCurveStack n S) hBG hBS).X) (π := q) (x := h') R I hh
  refine ⟨f,hf,?_⟩
  intro W l k hk P v s hp hv hs hl
  obtain ⟨b,hb'⟩ := insertion_chart_model D A E hE hEm (l ≫ D.toBase) P v hp hv
  let p := yoneda.map s ≫ b.hom.1.left.hom
  have hp1 : p ≫ pullback.fst A.space.hom.hom (yoneda.map (l ≫ D.toBase)) =
      yonedaEquiv.symm (r.hom.app (op W) (I.inv.app (op W) l)) := by
    dsimp only [p]
    rw [Category.assoc, hb', ← Category.assoc, ← yoneda.map_comp, hl]
    apply yonedaEquiv.eq_symm_apply.mpr
    rw [yonedaEquiv_comp]
    have hi : I.inv ≫ r.hom = E.hom := by
      change (E.hom ≫ r.inv) ≫ r.hom = _
      rw [Category.assoc, r.inv_hom_id]
      exact Category.comp_id E.hom
    exact (congrArg (fun t => E.hom.app (op W) t) (yonedaEquiv_yoneda_map l)).trans
      (congrArg (fun t => t.app (op W) l) hi.symm)
  have hp2 : p ≫ (A.pullback (l ≫ D.toBase)).space.hom.hom = 𝟙 _ := by
    have hw : b.hom.1.left.hom ≫ (A.pullback (l ≫ D.toBase)).space.hom.hom =
        yoneda.map P.toBase := congrArg InducedCategory.Hom.hom (Over.w b.hom.1)
    dsimp only [p]
    rw [Category.assoc, hw, ← yoneda.map_comp, hs, yoneda.map_id]
  obtain ⟨x,⟨i⟩,m,hm'⟩ := hr W (I.inv.app (op W) l) (l ≫ D.toBase) k hk p hp1 hp2
  exact ⟨x,⟨i ≪≫ eqToIso (hval W l).symm⟩,b ≪≫ m,
    (Category.assoc (yoneda.map s) b.hom.1.left.hom m.hom.1.left.hom).symm.trans hm'⟩

end HodgeAtoms.Stack
