module

public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.TorusStableMapPostcompositionAction
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.degreeStableMapAct
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
import all HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.degreeStableMapStrictSliceAction
import all HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.restrictMarkedMapStrictSliceAction
import all HodgeAtoms.Nodes.Concepts.stable_map_slice_action_morphism_public.sliceExtensionActionGroupPoint
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.total_proj

public section
open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- On included slice objects the absolute stable map action acts by the
given group point on the stable map over its test scheme. -/
theorem postcompIncludedPoint (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (act : TorusStableMapPostcompositionAction Y T hT n β) :
    let S := Spec (.of ℂ)
    letI := degreeStableMapProperty_isClosed Y n β
    let P := (degreeStableMapProperty Y n β).fullsubcategory
    let M := stableMapDMRealization Y n β
    ∀ (W : Scheme.{0}) (k : W ⟶ S) (g : Over.mk k ⟶ T.X) (x : P.obj ⟨op (Over.mk k)⟩)
      (z : (groupSchemeActionProduct T.X M).X.toSchPseudofunctor.obj ⟨op W⟩),
      z.fst.down.as = g.left → z.snd = (inclFibre (F := P) W k).obj x →
      (act.descendedAction.smul.app ⟨op W⟩).toFunctor.obj z =
        (inclFibre (F := P) W k).obj ((degreeStableMapAct Y T hT n β (Over.mk k) g).obj x) := by
  intro S P M W k g x z hg hx
  let := degreeStableMapProperty_isClosed Y n β
  rw [act.smul_is_descent]
  rcases z with ⟨t, u, i⟩
  change u = _ at hx
  subst u
  let hG := HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β
  let hS := HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β
  let z : (groupSchemeActionProduct T.X M).X.toSchPseudofunctor.obj ⟨op W⟩ :=
    ⟨t, (inclFibre (F := P) W k).obj x, i⟩
  let v : Over.mk k ⟶ T.X := sliceExtensionActionGroupPoint (T := T) hG hS W z
  have hv : v = g := by
    apply Over.OverMorphism.ext
    exact (Category.id_comp t.down.as).trans hg
  change (inclFibre (F := P) W k).obj
    ((degreeStableMapAct Y T hT n β (Over.mk k) v).obj x) = _
  rw [hv]

/-- Acting on the comparison to an included slice point lifts its
postcomposition, with the original comparison under any strict invariant map. -/
theorem postcompIncludedIso (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (act : TorusStableMapPostcompositionAction Y T hT n β) :
    let S := Spec (.of ℂ)
    letI := degreeStableMapProperty_isClosed Y n β
    let P := (degreeStableMapProperty Y n β).fullsubcategory
    let M := stableMapDMRealization Y n β
    ∀ {i : P ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension P)}
      (_hi : IsSliceInclusion.{1, 0, 0, 1} P i)
      {B : SchPseudofunctor.{0}} (p : M.X.toSchPseudofunctor ⟶ B)
      (_hp : act.descendedAction.smul.vcomp p = (groupSchemeActionProjectionPseudofunctor T.X M).vcomp p)
      (W : Scheme.{0}) (k : W ⟶ S) (g : Over.mk k ⟶ T.X) (x : P.obj ⟨op (Over.mk k)⟩)
      (z : (groupSchemeActionProduct T.X M).X.toSchPseudofunctor.obj ⟨op W⟩)
      (_hg : z.fst.down.as = g.left),
      let j := (i.app ⟨op (Over.mk k)⟩).toFunctor
      let R := (p.app ⟨op W⟩).toFunctor
      ∀ l : z.snd ≅ j.obj x,
      ∃ a : (act.descendedAction.smul.app ⟨op W⟩).toFunctor.obj z ≅
          j.obj ((degreeStableMapAct Y T hT n β (Over.mk k) g).obj x),
        HEq (R.map a.hom) (R.map l.hom) := by
  intro S P M i hi B p hp W k g x z hg j R l
  let t := (⟨op W⟩ : LocallyDiscrete Scheme.{0}ᵒᵖ)
  let z' : (groupSchemeActionProduct T.X M).X.toSchPseudofunctor.obj t :=
    ⟨z.fst, j.obj x, z.iso ≪≫ (M.toBase.app t).toFunctor.mapIso l⟩
  let e : z ≅ z' := CategoricalPullback.mkIso (Iso.refl _) l Discrete.hom_eq
  let A := (act.descendedAction.smul.app t).toFunctor
  have hj : j = inclFibre (F := P) W k := hi.choose (Over.mk k)
  have h := postcompIncludedPoint Y T hT n β act W k g x z' hg (Functor.congr_obj hj x)
  let y := (degreeStableMapAct Y T hT n β (Over.mk k) g).obj x
  have ha : A.obj z' = j.obj y := h.trans (Functor.congr_obj hj y).symm
  refine ⟨A.mapIso e ≪≫ eqToIso ha, ?_⟩
  have hf : A ⋙ R = ((groupSchemeActionProjectionPseudofunctor T.X M).app t).toFunctor ⋙ R :=
    congrArg (fun v => (v.app t).toFunctor) hp
  have hm := Functor.congr_hom hf e.hom
  simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Functor.map_comp, eqToHom_map]
  exact (CategoryTheory.comp_eqToHom_heq _ _).trans
    ((heq_of_eq hm).trans ((CategoryTheory.eqToHom_comp_heq _ _).trans
      (CategoryTheory.comp_eqToHom_heq _ _)))

end HodgeAtoms.Stack
