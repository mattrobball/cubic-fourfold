module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack QRR

set_option backward.isDefEq.respectTransparency false

local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
set_option quotPrecheck false in
local notation "ev(" Y "," n "," β "," i ")" =>
  ((evaluationProductMorphism Y n β).left ≫
    schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i) :
      (stableMapDMRealization Y n β).X.toSchPseudofunctor ⟶
      (schemeStack (SmoothProjectiveComplexVariety.over Y).left).toSchPseudofunctor)

/-- The evaluation of stable maps at a marking is a map over the complex numbers. -/
theorem qrrFlowGRREvaluation_over (Y : SmoothProjectiveComplexVariety) (n : ℕ) (β : H₂(Y))
    (i : Fin n) : Nonempty ((ev(Y,n,β,i) ≫ schemeStackMap Y.over.hom :
      M(Y,n,β).X.toSchPseudofunctor ⟶ (schemeStack B₀).toSchPseudofunctor) ≅ M(Y,n,β).toBase) := by
  let a : M(Y,n,β).X.toSchPseudofunctor ⟶ (schemeStack (schemePower Y.over n).left).toSchPseudofunctor :=
    (evaluationProductMorphism Y n β).left
  let b : (schemeStack (schemePower Y.over n).left).toSchPseudofunctor ⟶
      (schemeStack Y.over.left).toSchPseudofunctor :=
    schemeStackMap (WidePullback.π (fun _ : Fin n => Y.over.hom) i)
  let c : (schemeStack Y.over.left).toSchPseudofunctor ⟶ (schemeStack B₀).toSchPseudofunctor :=
    schemeStackMap Y.over.hom
  have h : b ≫ c = schemeStackMap (schemePower Y.over n).hom := by
    show (schemeStackMap (WidePullback.π (fun _ : Fin n => Y.over.hom) i)).vcomp
      (schemeStackMap Y.over.hom) = _
    rw [← schemeStackMap_comp_eq, WidePullback.π_arrow]
    rfl
  have h' : a ≫ schemeStackMap (schemePower Y.over n).hom = M(Y,n,β).toBase :=
    Over.w (evaluationProductMorphism Y n β)
  exact ⟨α_ a b c ≪≫ eqToIso ((congrArg (a ≫ ·) h).trans h')⟩

/-- The value at the node of the stable maps to `F` is a map over the complex numbers. -/
theorem QrrFlowGRRNodeDatum.nodeValue_over {F A : SmoothProjectiveComplexVariety}
    {j : F.over ⟶ A.over} {n : ℕ} {β : H₂(F)} {stable : β ≠ 0 ∨ 3 ≤ n + 1} {I : Finset (Fin n)}
    {d₁ d₂ : H₂(A)} (D : QrrFlowGRRNodeDatum F A j n β stable I d₁ d₂) :
    Nonempty ((D.nodeValue ≫ schemeStackMap F.over.hom :
      (StackOver.twoFibreProduct D.post D.node).X.toSchPseudofunctor ⟶
        (schemeStack B₀).toSchPseudofunctor) ≅ (StackOver.twoFibreProduct D.post D.node).toBase) := by
  obtain ⟨v⟩ := D.nodeValue_eq
  obtain ⟨w⟩ := qrrFlowGRREvaluation_over A (I.card+1) d₁ (Fin.last I.card)
  let P := StackOver.twoFibreProduct D.post D.node
  let x : P.X.toSchPseudofunctor ⟶ (schemeStack F.over.left).toSchPseudofunctor := D.nodeValue
  let s : P.X.toSchPseudofunctor ⟶ D.U.X.toSchPseudofunctor := (StackOver.twoFibreProductSnd D.post D.node).left
  let t : D.U.X.toSchPseudofunctor ⟶ M(A,I.card+1,d₁).X.toSchPseudofunctor := D.left.left
  let e : M(A,I.card+1,d₁).X.toSchPseudofunctor ⟶ (schemeStack A.over.left).toSchPseudofunctor :=
    ev(A,I.card+1,d₁,Fin.last I.card)
  let k : (schemeStack F.over.left).toSchPseudofunctor ⟶ (schemeStack A.over.left).toSchPseudofunctor :=
    schemeStackMap j.left
  let c : (schemeStack A.over.left).toSchPseudofunctor ⟶ (schemeStack B₀).toSchPseudofunctor :=
    schemeStackMap A.over.hom
  let v' : x ≫ k ≅ s ≫ t ≫ e := v
  let w' : e ≫ c ≅ M(A,I.card+1,d₁).toBase := w
  have hk : (schemeStackMap F.over.hom : (schemeStack F.over.left).toSchPseudofunctor ⟶
      (schemeStack B₀).toSchPseudofunctor) = k ≫ c := by
    show schemeStackMap F.over.hom = (schemeStackMap j.left).vcomp (schemeStackMap A.over.hom)
    rw [← schemeStackMap_comp_eq, Over.w j]
  have ht : t ≫ M(A,I.card+1,d₁).toBase = D.U.toBase := Over.w D.left
  have hs : s ≫ D.U.toBase = P.toBase := Over.w (StackOver.twoFibreProductSnd D.post D.node)
  exact ⟨eqToIso (congrArg (x ≫ ·) hk) ≪≫ (α_ x k c).symm ≪≫ Bicategory.whiskerRightIso v' c ≪≫
    α_ s (t ≫ e) c ≪≫ Bicategory.whiskerLeftIso s (α_ t e c ≪≫ Bicategory.whiskerLeftIso t w') ≪≫
    eqToIso ((congrArg (s ≫ ·) ht).trans hs)⟩

end HodgeAtoms
