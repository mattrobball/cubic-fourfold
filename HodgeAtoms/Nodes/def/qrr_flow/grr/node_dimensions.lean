module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_dimensions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation.api.dimension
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

/-- The evaluation match into projective space is smooth of dimension two less than the virtual dimension with two extra marks. -/
theorem qrrNodeMatchSmooth (A : SmoothProjectiveComplexVariety)
    (n : ℕ) (I : Finset (Fin n)) (d₁ d₂ : H₂(A))
    (m : ℕ) (hA : Nonempty (A.over ≅
      Over.mk (ProjectiveSpace.toBase (Fin (m+1)) (Spec (CommRingCat.of ℂ)))))
    (U : StackOver B₀)
    (hU : IsSeparatedDMFiniteType U)
    (left : StackOver.Hom U M(A,I.card+1,d₁))
    (right : StackOver.Hom U M(A,Iᶜ.card+2,d₂))
    (matched : IsTwoCartesian left.left right.left ev(A,I.card+1,d₁,Fin.last I.card)
    ev(A,Iᶜ.card+2,d₂,0))
    : SmoothAlgebraicStackOfDimension U (gwVirtualDimension A (n+2) (d₁+d₂) - 2) := by
  have h := qrrProjectiveMatchDimension A m hA (Fin.last I.card)
    (0 : Fin (Iᶜ.card+2)) d₁ d₂ U hU left right matched
  let N := TopologicalSpace.dim A.over.left
  have he : gwVirtualDimension A (I.card+1) d₁ +
      gwVirtualDimension A (Iᶜ.card+2) d₂ - N = gwVirtualDimension A (n+2) (d₁+d₂) - 2 := by
    rw [gwVirtualDimension_eq A N, gwVirtualDimension_eq A N, gwVirtualDimension_eq A N,
      map_add]
    have hc := Finset.card_add_card_compl I
    rw [Fintype.card_fin] at hc
    omega
  rw [← he]
  exact h

end HodgeAtoms
