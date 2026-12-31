module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.prestable_extra_mark_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_prestable_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.ofPointed_genusZero

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_fiber_contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_stable_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_retarget
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.injective_stability
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.prestable_extra_mark_api.api

public section
open CategoryTheory Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections

set_option backward.isDefEq.respectTransparency false in
/-- A pointed model of the contraction identifies the inserted family on a chart.
Retargeting both curves to the old curve supplies stability even for fewer than three marks. -/
@[blueprint "HodgeAtoms.Stack.insertion_chart_comparison"]
theorem insertion_chart_comparison {S : Scheme.{0}} {n : ℕ}
    {i : (universalPrestableCurve.{0} n).over S ⟶ prestableCurveStack (n+1) S}
    (hi : IsPrestableExtraMarkMorphism i)
    (T : Over S) (x : ((universalPrestableCurve.{0} n).over S).obj ⟨op T⟩)
    (P : PointedPrestableFamily T.left (n+1)) (Q : PointedPrestableFamily T.left n)
    (hP : GenusZero P.toBase) (hQ : GenusZero Q.toBase)
    (c : P.total ⟶ Q.total) (hc : c ≫ Q.toBase = P.toBase)
    (δ : T.left ⟶ Q.total) (hδ : δ ≫ Q.toBase = 𝟙 _)
    (hx : extraMarkFiberDescription (Nat.succ_pos n)
      (PrestableMap.const (q := 𝟙 T.left) P (𝟙 _) (by simp))
      (PrestableMap.const (q := 𝟙 T.left) Q (𝟙 _) (by simp)) (Iso.refl _) c hc δ hδ)
    (e : familyOf x.obj ≅ MarkedCurveFamily.ofPointed Q)
    (he : x.val.section_.hom ≫ e.hom.1.left.hom = yoneda.map δ) :
    Nonempty (MarkedCurveFamily.ofPointed P ≅ familyOf ((i.app ⟨op T⟩).toFunctor.obj x)) := by
  let G : PrestableMap Q.toBase n := ⟨Q, 𝟙 _, Category.id_comp _⟩
  let F : PrestableMap Q.toBase (n+1) := ⟨P, c ≫ 𝟙 _, by rw [Category.comp_id, hc]⟩
  have sG : G.IsStableMap := isStableMap_of_universallyInjective G
    (show UniversallyInjective (𝟙 Q.total) from inferInstance)
  have ht := extraMarkFiberDescription_retarget (q := Q.toBase)
    (PrestableMap.const (q := 𝟙 T.left) P (𝟙 _) (by simp))
    (PrestableMap.const (q := 𝟙 T.left) Q (𝟙 _) (by simp)) c hc δ hδ hx (𝟙 _) (Category.id_comp _)
  have hF := isStableMap_of_extraMarkFiberDescription (Nat.succ_pos n) F G hP hQ sG c hc δ hδ ht
  have hf := isForgottenMarkFiberContraction_of_extraMarkFiberDescription F G hP hQ sG c hc δ hδ ht
  obtain ⟨_,_,h0,hm,_⟩ := (extraMarkFiberDescription_iff _ _ _ _ _ _ _ _).mp hx
  obtain ⟨r,_,_,hloc⟩ := hi.exists_witness
  obtain ⟨_,_,cover,hcover⟩ := hloc T x
  let s : SplitEpi (familyOf x.obj).space.hom.hom :=
    ⟨x.val.section_.hom, congrArg (·.hom) x.val.id⟩
  have hs : s.section_ ≫ e.hom.1.left.hom = yoneda.map (P.marking 0 ≫ c) := by
    change P.marking 0 ≫ c = δ at h0
    rw [h0]
    exact he
  have h := forgettingPrestableExpansionComparison F G hP hQ hF sG c hc hf rfl hm
    (MarkedCurveFamily.ofPointed_genusZero hP) ((i.app ⟨op T⟩).toFunctor.obj x)
    (familyOf x.obj) e s hs (r T x).left.hom cover
  have hm' := h (fun j => by
    obtain ⟨A,B,a,b,k,hk,d,hd,h1,h2,h3⟩ := hcover j
    have h1a := congrArg InducedCategory.Hom.hom h1
    exact ⟨A,B,a,b,k,hk,d,hd,h1a,h2,h3⟩)
  obtain ⟨m,_,_⟩ := hm'
  exact ⟨((ShrinkHoms.inverse ((markedCurveFamilies (n+1)).obj ⟨op T.left⟩)).map m).hom.iso⟩

end HodgeAtoms.Stack
