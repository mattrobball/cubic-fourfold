module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_section
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp.evaluation.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_eval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_eval
public section

open CategoryTheory Opposite CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack QRR

set_option backward.isDefEq.respectTransparency false

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses)

local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
set_option quotPrecheck false in
local notation "pf(" j "," β ")" =>
  IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β

local notation "B₀" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "ev(" Y "," n "," β "," i ")" =>
  ((evaluationProductMorphism Y n β).left ≫
    schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i) :
      (stableMapDMRealization Y n β).X.toSchPseudofunctor ⟶
      (schemeStack (SmoothProjectiveComplexVariety.over Y).left).toSchPseudofunctor)

/-- The value at the extra marking after base change to the source target maps to the left attaching value. -/
theorem qrrFlowGRRNodeEvaluation (F A : SmoothProjectiveComplexVariety)
    (j : F.over ⟶ A.over) [IsClosedImmersion j.left] (n : ℕ) (β : H₂(F))
    (I : Finset (Fin n)) (d₁ d₂ : H₂(A))
    (U : StackOver B₀)
    (left : StackOver.Hom U M(A,I.card+1,d₁))
    (W : StackOver B₀)
    (wideLeft : StackOver.Hom W M(A,I.card+2,d₁))
    (wideRight : StackOver.Hom W M(A,Iᶜ.card+2,d₂))
    (marks : OneNodeMarks (Fin.last (I.card+1)) (0 : Fin (Iᶜ.card+2)) ≃ Fin (n+2))
    (marks_extra : ∀ h, marks (.inl ⟨0, h⟩) = 0)
    (glue : StackOver.Hom W M(A,n+2,d₁+d₂))
    (gluing : OneNodeCutGluing A (Fin.last (I.card+1)) 0 marks wideLeft wideRight glue)
    (stableLeft : d₁ ≠ 0 ∨ 3 ≤ I.card + 1)
    (sec : ForgettingMarkedSection A (I.card+1) d₁ stableLeft (Fin.last I.card))
    (toWide : StackOver.Hom U W)
    (toWide_left : Nonempty ((toWide.left ≫ wideLeft.left :
    U.X.toSchPseudofunctor ⟶ M(A,I.card+2,d₁).X.toSchPseudofunctor) ≅ left.left ≫ sec.hom.left))
    (node : StackOver.Hom U M(A,n+2,d₁+d₂))
    (node_eq : Nonempty ((toWide.left ≫ glue.left :
    U.X.toSchPseudofunctor ⟶ M(A,n+2,d₁+d₂).X.toSchPseudofunctor) ≅ node.left))
    (post : StackOver.Hom M(F,n+2,β) M(A,n+2,d₁+d₂))
    (isPost : QrrFlowGRRPostcomp j post) :
    ∃ nodeValue : (StackOver.twoFibreProduct post node).X.toSchPseudofunctor ⟶
    (schemeStack F.scheme).toSchPseudofunctor,
    (Nonempty ((nodeValue ≫ schemeStackMap j.left :
    (StackOver.twoFibreProduct post node).X.toSchPseudofunctor ⟶
      (schemeStack A.scheme).toSchPseudofunctor) ≅
    (StackOver.twoFibreProductSnd post node).left ≫ left.left ≫
      ev(A,I.card+1,d₁,Fin.last I.card))) := by
  let P := StackOver.twoFibreProduct post node
  let x := StackOver.twoFibreProductFst post node
  let y := StackOver.twoFibreProductSnd post node
  refine ⟨x.left.vcomp ev(F,n+2,β,0), ⟨eqToIso ?_⟩⟩
  apply strongTrans_eq_of_pt
  intro T q
  let v := (x.left.app ⟨op T⟩).toFunctor.obj q
  let u := (y.left.app ⟨op T⟩).toFunctor.obj q
  let w := (toWide.left.app ⟨op T⟩).toFunctor.obj u
  obtain ⟨en⟩ := node_eq
  obtain ⟨el⟩ := toWide_left
  let evN := (ev(A,n+2,d₁+d₂,0).app ⟨op T⟩).toFunctor
  let evW := (ev(A,I.card+2,d₁,0).app ⟨op T⟩).toFunctor
  let c := ((twoFibreProductComm post.left node.left).hom.as.app ⟨op T⟩).toNatTrans.app q
  let c' := (en.inv.as.app ⟨op T⟩).toNatTrans.app u
  have E := congrArg (pt (yoneda.obj A.over.left)) (eq_of_hom_schemeFibre (evN.map (c ≫ c')))
  have L := congrArg (pt (yoneda.obj A.over.left))
    (eq_of_hom_schemeFibre (evW.map ((el.hom.as.app ⟨op T⟩).toNatTrans.app u)))
  have h0 : (0 : Fin (I.card+2)) ≠ Fin.last (I.card+1) := by simp
  have G := gluing.eval_left ⟨0,h0⟩ T w
  rw [marks_extra h0] at G
  have S := qrrFlowGRRSectionValues A _ d₁ stableLeft _ sec 0 (.inl rfl)
  refine (pt_schemeStackMap_apply j.left ((ev(F,n+2,β,0).app ⟨op T⟩).toFunctor.obj v)).trans
    ((qrrFlowGRRPostcomp_evaluation isPost 0 T v).trans (E.trans ?_))
  have G' := (pt_schemeStackMap_apply (WidePullback.π (fun _ : Fin (n+2) => A.over.hom) 0)
    (((evaluationProductMorphism A (n+2) (d₁+d₂)).left.app ⟨op T⟩).toFunctor.obj
      ((glue.left.app ⟨op T⟩).toFunctor.obj w))).trans G
  refine G'.trans ((pt_schemeStackMap_apply (WidePullback.π (fun _ : Fin (I.card+2) => A.over.hom) 0)
    (((evaluationProductMorphism A (I.card+2) d₁).left.app ⟨op T⟩).toFunctor.obj
      ((wideLeft.left.app ⟨op T⟩).toFunctor.obj w))).symm.trans (L.trans ?_))
  exact congrArg (fun f : M(A,I.card+1,d₁).X.toSchPseudofunctor ⟶
      (schemeStack A.over.left).toSchPseudofunctor =>
    pt (yoneda.obj A.over.left) ((f.app ⟨op T⟩).toFunctor.obj
      ((left.left.app ⟨op T⟩).toFunctor.obj u))) S

end HodgeAtoms
