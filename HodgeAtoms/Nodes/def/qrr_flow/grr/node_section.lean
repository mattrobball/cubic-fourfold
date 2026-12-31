module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_divisor.section_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_divisor.scheme_power_dup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.quasi_inverse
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

/-- A compatible pair of arrows from any stack lifts along a two-cartesian square. -/
theorem isTwoCartesian_lift_over_stack
    {A B C D : StackInGroupoids.{u}}
    {t : A.toSchPseudofunctor ⟶ B.toSchPseudofunctor} {l : A.toSchPseudofunctor ⟶ C.toSchPseudofunctor}
    {r : B.toSchPseudofunctor ⟶ D.toSchPseudofunctor} {b : C.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
    (hs : IsTwoCartesian t l r b) {V : StackInGroupoids.{u}}
    (x : V.toSchPseudofunctor ⟶ B.toSchPseudofunctor)
    (y : V.toSchPseudofunctor ⟶ C.toSchPseudofunctor)
    (c : x ≫ r ≅ y ≫ b) :
    ∃ z : V.toSchPseudofunctor ⟶ A.toSchPseudofunctor, Nonempty (z ≫ t ≅ x) ∧
      Nonempty (z ≫ l ≅ y) := by
  obtain ⟨e, he⟩ := hs.exists_lift_isEquivalence
  let F : A.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} r b := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} r b t l e
  let G : V.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} r b := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} r b x y c
  have : ∀ a, (F.app a).toFunctor.IsEquivalence := fun a => he a.as
  obtain ⟨i, -, ⟨k⟩⟩ := existsStrongTransQuasiInverse_of_app_isEquivalence F
  let j : (G ≫ i) ≫ F ≅ G := (α_ G i F) ≪≫ Bicategory.whiskerLeftIso G k ≪≫ (ρ_ G)
  let π := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} r b
  let σ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} r b
  exact ⟨G ≫ i,
    ⟨Bicategory.whiskerLeftIso (G ≫ i) (TauCeti.Stack.twoFiberProduct.liftCompFst r b t l e).symm ≪≫
      (α_ (G ≫ i) F π).symm ≪≫ Bicategory.whiskerRightIso j π ≪≫
      TauCeti.Stack.twoFiberProduct.liftCompFst r b x y c⟩,
    ⟨Bicategory.whiskerLeftIso (G ≫ i) (TauCeti.Stack.twoFiberProduct.liftCompSnd r b t l e).symm ≪≫
      (α_ (G ≫ i) F σ).symm ≪≫ Bicategory.whiskerRightIso j σ ≪≫
      TauCeti.Stack.twoFiberProduct.liftCompSnd r b x y c⟩⟩

/-- Both the new marking and the shifted attaching marking evaluate at the attaching point. -/
theorem qrrFlowGRRSectionValues (A : SmoothProjectiveComplexVariety) (n : ℕ) (d : H₂(A))
    (stable : d ≠ 0 ∨ 3 ≤ n) (i : Fin n) (s : ForgettingMarkedSection A n d stable i)
    (k : Fin (n+1)) (hk : k = 0 ∨ k = i.succ) :
    s.hom.left.vcomp ev(A,n+1,d,k) = ev(A,n,d,i) := by
  obtain ⟨dup, hd, he⟩ := forgettingMarkedSection_evaluationProduct A n d stable i s
  have h : s.hom.left.vcomp (evaluationProductMorphism A (n+1) d).left =
      (evaluationProductMorphism A n d).left.vcomp dup.left := congrArg Over.Hom.left he
  rw [hd] at h
  have hπ : (schemePowerDup A.over n i).left ≫
      WidePullback.π (fun _ : Fin (n+1) => A.over.hom) k =
      WidePullback.π (fun _ : Fin n => A.over.hom) i := by
    rcases hk with rfl | rfl
    · exact congrArg Over.Hom.left (schemePowerDup_proj_zero A.over n i)
    · exact congrArg Over.Hom.left (schemePowerDup_proj_succ A.over n i i)
  have hk' := (schemeStackMap_comp_eq (schemePowerDup A.over n i).left
    (WidePullback.π (fun _ : Fin (n+1) => A.over.hom) k)).symm.trans (congrArg schemeStackMap hπ)
  let l := schemeStackMap (WidePullback.π (fun _ : Fin (n+1) => A.over.hom) k)
  apply hom_schemeStack_eq_of_iso
  exact (Bicategory.associator (B := SchPseudofunctor.{0}) s.hom.left
    (evaluationProductMorphism A (n+1) d).left l).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (eqToIso h) l ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{0}) _ _ l) ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) _ (eqToIso hk')

/-- Inserting the extra marking at the left node lifts to the matched pairs and preserves the right projection. -/
theorem qrrFlowGRRNodeSection (A : SmoothProjectiveComplexVariety)
    (n : ℕ) (I : Finset (Fin n)) (d₁ d₂ : H₂(A))
    (U : StackOver B₀)
    (left : StackOver.Hom U M(A,I.card+1,d₁))
    (right : StackOver.Hom U M(A,Iᶜ.card+2,d₂))
    (matched : IsTwoCartesian left.left right.left ev(A,I.card+1,d₁,Fin.last I.card)
    ev(A,Iᶜ.card+2,d₂,0))
    (W : StackOver B₀)
    (wideLeft : StackOver.Hom W M(A,I.card+2,d₁))
    (wideRight : StackOver.Hom W M(A,Iᶜ.card+2,d₂))
    (wideMatched : IsTwoCartesian wideLeft.left wideRight.left
    ev(A,I.card+2,d₁,Fin.last (I.card+1)) ev(A,Iᶜ.card+2,d₂,0))
    (stableLeft : d₁ ≠ 0 ∨ 3 ≤ I.card + 1)
    (sec : ForgettingMarkedSection A (I.card+1) d₁ stableLeft (Fin.last I.card)) :
    ∃ toWide : StackOver.Hom U W,
    (Nonempty ((toWide.left ≫ wideLeft.left :
    U.X.toSchPseudofunctor ⟶ M(A,I.card+2,d₁).X.toSchPseudofunctor) ≅ left.left ≫ sec.hom.left)) ∧
    (Nonempty ((toWide.left ≫ wideRight.left :
    U.X.toSchPseudofunctor ⟶ M(A,Iᶜ.card+2,d₂).X.toSchPseudofunctor) ≅ right.left)) := by
  let x : StackOver.Hom U M(A,I.card+2,d₁) :=
    show U.toOver ⟶ M(A,I.card+2,d₁).toOver from left ≫ sec.hom
  have hs := qrrFlowGRRSectionValues A _ d₁ stableLeft _ sec (Fin.last (I.card+1)) (.inr rfl)
  obtain ⟨e⟩ := matched.twoCell
  have c : (x.left ≫ ev(A,I.card+2,d₁,Fin.last (I.card+1)) :
      U.X.toSchPseudofunctor ⟶ (schemeStack A.over.left).toSchPseudofunctor) ≅
      right.left ≫ ev(A,Iᶜ.card+2,d₂,0) :=
    (α_ _ _ _) ≪≫ Bicategory.whiskerLeftIso _ (eqToIso hs) ≪≫ e
  obtain ⟨z,⟨ez⟩,ey⟩ := isTwoCartesian_lift_over_stack (V := U.X) wideMatched x.left right.left c
  have hz : z.vcomp W.toBase = U.toBase := by
    have hw : wideLeft.left.vcomp M(A,I.card+2,d₁).toBase = W.toBase := Over.w wideLeft
    have hx : x.left.vcomp M(A,I.card+2,d₁).toBase = U.toBase := Over.w x
    rw [← hw, ← hx]
    exact hom_schemeStack_eq_of_iso ((Bicategory.associator (B := SchPseudofunctor.{0})
      z wideLeft.left M(A,I.card+2,d₁).toBase).symm ≪≫ Bicategory.whiskerRightIso ez _)
  exact ⟨Over.homMk z hz, ⟨ez⟩, ey⟩

end HodgeAtoms
