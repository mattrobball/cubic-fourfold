module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_divisor.section_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_divisor.scheme_power_dup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.quasi_inverse
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cut
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_cut_square
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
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

universe u

/-- Two presentations of the same fibre product admit a fibrewise equivalence preserving both projections. -/
theorem qrrMatchedEquiv 
    {A B C D : StackInGroupoids.{u}}
    {t : A.toSchPseudofunctor ⟶ B.toSchPseudofunctor} {l : A.toSchPseudofunctor ⟶ C.toSchPseudofunctor}
    {r : B.toSchPseudofunctor ⟶ D.toSchPseudofunctor} {b : C.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
    (hs : IsTwoCartesian t l r b) {V : StackInGroupoids.{u}}
    (x : V.toSchPseudofunctor ⟶ B.toSchPseudofunctor)
    (y : V.toSchPseudofunctor ⟶ C.toSchPseudofunctor)
    (hs' : IsTwoCartesian x y r b) :
    ∃ z : V.toSchPseudofunctor ⟶ A.toSchPseudofunctor, (∀ T, (z.app T).toFunctor.IsEquivalence) ∧ Nonempty (z ≫ t ≅ x) ∧
      Nonempty (z ≫ l ≅ y) := by
  obtain ⟨e, he⟩ := hs.exists_lift_isEquivalence
  let F : A.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} r b := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} r b t l e
  obtain ⟨c,hc⟩ := hs'.exists_lift_isEquivalence
  let G : V.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} r b := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} r b x y c
  have : ∀ a, (F.app a).toFunctor.IsEquivalence := fun a => he a.as
  obtain ⟨i, -, ⟨k⟩⟩ := existsStrongTransQuasiInverse_of_app_isEquivalence F
  let j : (G ≫ i) ≫ F ≅ G := (α_ G i F) ≪≫ Bicategory.whiskerLeftIso G k ≪≫ (ρ_ G)
  let π := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} r b
  let σ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} r b
  have heq : ∀ T, ((G ≫ i).app T).toFunctor.IsEquivalence := by
    intro T
    have hG : (G.app T).toFunctor.IsEquivalence := hc T.as
    have hGF : (((G ≫ i).app T).toFunctor ⋙ (F.app T).toFunctor).IsEquivalence :=
      Functor.isEquivalence_of_iso (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp j.symm T))
    exact Functor.isEquivalence_of_comp_right _ (F.app T).toFunctor
  exact ⟨G ≫ i, heq,
    ⟨Bicategory.whiskerLeftIso (G ≫ i) (TauCeti.Stack.twoFiberProduct.liftCompFst r b t l e).symm ≪≫
      (α_ (G ≫ i) F π).symm ≪≫ Bicategory.whiskerRightIso j π ≪≫
      TauCeti.Stack.twoFiberProduct.liftCompFst r b x y c⟩,
    ⟨Bicategory.whiskerLeftIso (G ≫ i) (TauCeti.Stack.twoFiberProduct.liftCompSnd r b t l e).symm ≪≫
      (α_ (G ≫ i) F σ).symm ≪≫ Bicategory.whiskerRightIso j σ ≪≫
      TauCeti.Stack.twoFiberProduct.liftCompSnd r b x y c⟩⟩

/-- The canonical cut for the two ambient classes is equivalent to the matched stack of the node datum over both branches. -/
theorem qrrAmbientCut {F A : SmoothProjectiveComplexVariety}
    {j : F.over ⟶ A.over} {n : ℕ} {β : H₂(F)}
    {stable : β ≠ 0 ∨ 3 ≤ n + 1} {I : Finset (Fin n)} {d₁ d₂ : H₂(A)}
    (D : QrrFlowGRRNodeDatum F A j n β stable I d₁ d₂)
    {e : OneNodeMarks (Fin.last I.card) (0 : Fin (Iᶜ.card+2)) ≃ Fin (n+1)}
    (C : OneNodeCut A d₁ d₂ (d₁+d₂) (Fin.last I.card) (0 : Fin (Iᶜ.card+2)) e) :
    ∃ u : StackOver.Hom C.stack D.U, u.left.IsFiberwiseEquiv ∧
      Nonempty ((u.left ≫ D.left.left : C.stack.X.toSchPseudofunctor ⟶
        M(A,I.card+1,d₁).X.toSchPseudofunctor) ≅ C.first.left) ∧
      Nonempty ((u.left ≫ D.right.left : C.stack.X.toSchPseudofunctor ⟶
        M(A,Iᶜ.card+2,d₂).X.toSchPseudofunctor) ≅ C.second.left) := by
  obtain ⟨u,he,⟨l⟩,r⟩ := qrrMatchedEquiv D.matched (V := C.stack.X) C.first.left C.second.left
    C.isTwoCartesian_value
  have hu : u.vcomp D.U.toBase = C.stack.toBase := by
    have hw : D.left.left.vcomp M(A,I.card+1,d₁).toBase = D.U.toBase := Over.w D.left
    have hx : C.first.left.vcomp M(A,I.card+1,d₁).toBase = C.stack.toBase := Over.w C.first
    rw [← hw, ← hx]
    exact hom_schemeStack_eq_of_iso ((Bicategory.associator (B := SchPseudofunctor.{0})
      u D.left.left M(A,I.card+1,d₁).toBase).symm ≪≫ Bicategory.whiskerRightIso l _)
  exact ⟨Over.homMk u hu, (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).2 (fun T => he ⟨Opposite.op T⟩), ⟨l⟩, r⟩

end HodgeAtoms
