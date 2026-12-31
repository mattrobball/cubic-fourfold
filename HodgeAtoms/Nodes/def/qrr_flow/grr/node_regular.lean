module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum
import HodgeAtoms.Nodes.«def».qrr_flow.grr.expected_dimension
import HodgeAtoms.Nodes.«def».qrr_flow.grr.projective_ambient_smooth
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_dimensions
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_section_full
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_glue_full
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_scheme_regular
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_stack_regular
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_mono
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_proper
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

/-- For projective space the gluing of a matched pair with an extra mark at the node is a regular closed immersion of codimension two. -/
theorem qrrFlowGRRNodeRegular (A : SmoothProjectiveComplexVariety)
    (n : ℕ) (I : Finset (Fin n)) (d₁ d₂ : H₂(A))
    (m : ℕ) (hA : Nonempty (A.over ≅
      Over.mk (ProjectiveSpace.toBase (Fin (m+1)) (Spec (CommRingCat.of ℂ)))))
    (h₂ : d₂ ≠ 0 ∨ 3 ≤ Iᶜ.card + 2)
    (U : StackOver B₀)
    (hU : IsSeparatedDMFiniteType U)
    (left : StackOver.Hom U M(A,I.card+1,d₁))
    (right : StackOver.Hom U M(A,Iᶜ.card+2,d₂))
    (matched : IsTwoCartesian left.left right.left ev(A,I.card+1,d₁,Fin.last I.card)
    ev(A,Iᶜ.card+2,d₂,0))
    (W : StackOver B₀)
    (wideLeft : StackOver.Hom W M(A,I.card+2,d₁))
    (wideRight : StackOver.Hom W M(A,Iᶜ.card+2,d₂))
    (wideMatched : IsTwoCartesian wideLeft.left wideRight.left
    ev(A,I.card+2,d₁,Fin.last (I.card+1)) ev(A,Iᶜ.card+2,d₂,0))
    (marks : OneNodeMarks (Fin.last (I.card+1)) (0 : Fin (Iᶜ.card+2)) ≃ Fin (n+2))
    (marks_extra : ∀ h, marks (.inl ⟨0, h⟩) = 0)
    (marks_left : ∀ (t : Fin I.card) h,
    marks (.inl ⟨t.succ.castSucc, h⟩) = (I.orderEmbOfFin rfl t).castSucc.succ)
    (marks_right : ∀ (t : Fin (Iᶜ.card+1)) h, marks (.inr ⟨t.succ, h⟩) =
    (Fin.snoc (α := fun _ => Fin (n+1)) (fun t => (Iᶜ.orderEmbOfFin rfl t).castSucc)
      (Fin.last n) t).succ)
    (glue : StackOver.Hom W M(A,n+2,d₁+d₂))
    (gluing : OneNodeCutGluing A (Fin.last (I.card+1)) 0 marks wideLeft wideRight glue)
    (stableLeft : d₁ ≠ 0 ∨ 3 ≤ I.card + 1)
    (sec : ForgettingMarkedSection A (I.card+1) d₁ stableLeft (Fin.last I.card))
    (toWide : StackOver.Hom U W)
    (toWide_left : Nonempty ((toWide.left ≫ wideLeft.left :
    U.X.toSchPseudofunctor ⟶ M(A,I.card+2,d₁).X.toSchPseudofunctor) ≅ left.left ≫ sec.hom.left))
    (toWide_right : Nonempty ((toWide.left ≫ wideRight.left :
    U.X.toSchPseudofunctor ⟶ M(A,Iᶜ.card+2,d₂).X.toSchPseudofunctor) ≅ right.left)) :
    IsStackRegularClosedImmersionOfCodimension 2
      (toWide.left ≫ glue.left : U.X.toSchPseudofunctor ⟶ M(A,n+2,d₁+d₂).X.toSchPseudofunctor) := by
  let i : StackOver.Hom U M(A,n+2,d₁+d₂) :=
    show U.toOver ⟶ M(A,n+2,d₁+d₂).toOver from toWide ≫ glue
  have hf (T : Scheme.{0}) : (i.left.app ⟨op T⟩).toFunctor.Full ∧
      (i.left.app ⟨op T⟩).toFunctor.Faithful := by
    obtain ⟨h₁,h₂⟩ := qrrFlowGRRSectionFull A n I d₁ d₂ U hU left right matched W
      wideLeft wideRight wideMatched stableLeft sec toWide toWide_left toWide_right T
    obtain ⟨h₃,h₄⟩ := qrrGluedVertical A (Fin.last (I.card+1)) 0 marks (by omega)
      (by omega) d₁ d₂ (d₁+d₂) rfl W wideLeft wideRight wideMatched glue gluing T
    change ((toWide.left.app ⟨op T⟩).toFunctor ⋙ (glue.left.app ⟨op T⟩).toFunctor).Full ∧
      ((toWide.left.app ⟨op T⟩).toFunctor ⋙ (glue.left.app ⟨op T⟩).toFunctor).Faithful
    exact ⟨inferInstance, inferInstance⟩
  have hp := (qrrFlowGRRMatchingProper A (Fin.last I.card) 0 d₁ d₂ (d₁+d₂)
    U hU left right matched i).2
  have hX := stableMapDMRealization_dm A (n+2) (d₁+d₂)
  have hc := isClosedImmersion_of_proper_fullyFaithful hX hU i hp
    (fun T => (hf T).1) (fun T => (hf T).2)
  have hu := qrrNodeMatchSmooth A n I d₁ d₂ m hA U hU left right matched
  refine isStackRegularClosedImmersionOfCodimension_two_of_smooth _ hX hU ?_ hu i hc
    (fun k j _ f _ _ => isLocallyRegular_two_of_smooth k j f)
  rw [sub_add_cancel]
  have hs := qrrFlowGRRProjectiveAmbient_smooth A m hA (n+2) (d₁+d₂)
  exact ⟨hX.1.isAlgebraicStack, hs, qrrExpectedDimension A m hA (n+2) (d₁+d₂) hs⟩

end HodgeAtoms
