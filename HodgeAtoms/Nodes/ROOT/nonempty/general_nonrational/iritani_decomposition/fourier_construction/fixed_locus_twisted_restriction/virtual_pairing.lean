module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.image_pairing
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_smooth_expected_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.smooth_over_fiberwise_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.scheme_stack_smooth_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_virtual_class_smooth_moduli_dimension.smooth_scheme_stack_has_dimension_at
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_virtual_class_smooth_moduli_dimension.fiberwise_equiv_preserves_dimension_at

public section
open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms
open QRR
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Base(" F ")" => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Laur" => LaurentPolynomial ℂ

/-- If the fixed obstruction theory has the image dimension, its virtual
lift pairs with every polynomial by integration on the image. -/
theorem bigJFixed_virtual_pairing (F : SmoothProjectiveComplexVariety)
    [MulAction ℂˣ (ComplexPoint F.over)] [ContinuousSMul ℂˣ (ComplexPoint F.over)]
    (tf : ∀ (t : ℂˣ) (v : ComplexPoint F.over), t • v = v)
    {Y : Over S} (i : F.over ⟶ Y) [IsClosedImmersion i.left]
    (G : FppfSliceStack S) (hG : IsSeparatedDMFiniteType (Base(G)))
    (proper : dmFiniteTypeProperStacks.IsProperStack (Base(G)))
    {M : Over (AlgSpace.ofScheme.obj S)} (π : StackOver.Hom (Base(G)) (StackOver.ofAlgSpace M))
    (hc : coarseModuliSpaceDMStack (Base(G)) hG.1 hG.2.1 hG.2.2 M.left π.left)
    (coeff : Localization (equivariantChowDenominators.{0} 1) →+* Laur)
    (f : StackOver.Hom (Base(G)) (StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj Y)))
    (hf : HodgeAtoms.Stack.IsClosedImmersion f.left)
    (him : ∀ (Z : Scheme.{0}) (j : Z ⟶ Y.left),
        (∃ v, ((f.left.app ⟨op Z⟩).toFunctor.obj v).down.as = j) ↔
          ∃ k : Z ⟶ F.scheme, k ≫ i.left = j)
    {desc : _} (hd : IsTorsorQuotientCoconeEvaluation (𝟙 T) G G
      (trivialCoherentAction (yonedaGrp.obj T) G.val) (𝟙 _) desc) :
    let n := TopologicalSpace.dim F.over.left
    let A := complexAlgebraicSpaceRealization.obj M
    let b := (complexAlgebraicSpaceSchemeMap Y (𝟙 _)).hom
    let cmp := IsHomeomorph.homeomorph b (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Y)
    let ev := cmp.symm.toContinuousMap.comp
      (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hG π hc f).val).hom
    ∀ [MulAction ℂˣ A] [ContinuousSMul ℂˣ A] (ta : ∀ (t : ℂˣ) (v : A), t • v = v)
      (r : C(A,ComplexPoint F.over)) (hr : ∀ (t : ℂˣ) (v : A), r (t • v) = t • r v),
      ev = (Point.continuousMap i).comp r →
    ∀ {B : StackOver S} {m : ℤ} {r₁ r₀ : ℕ} (hB : SmoothAlgebraicStackOfDimension B m)
      (p : StackOver.Hom (Base(G)) B) (E : RelativePerfectObstructionTheory p.left hG.1 hB.1)
      (H : BehrendFantechiConeWitness hG hB p E r₁ r₀), m + (r₀ : ℤ) - r₁ = (n : ℤ) →
    ∀ (q : Polynomial (CohomologyRing F)) (k : ℤ),
      (bigJFixed_componentScalar A
        (localizedTrivialActionBettiCycleClass 1 G hG proper π hc coeff
          (localizedHomogeneousChowClass (trivialEquivariantDMStack G hG 1) _
            (trivialEquivariantChowLift 1 G hG hd _ (behrendFantechiVirtualClass hG hB p E H))))
        ((borelTrivialActionPolynomialEquiv A ta).symm
          (borelCohomologyRingPullback (R := ℂ) r hr
            (borelTrivialActionPolynomialEquiv (ComplexPoint F.over) tf q)))).coeff k =
        cohomologyForm F (q.toLaurent.coeff k) := by
  intro n A b cmp ev _ _ ta r hr hev B m r₁ r₀ hB p E H hdim
  obtain ⟨c,hc',_⟩ := bigJFixed_image_equiv (G := Base(G)) i f hf him
  have sm : SmoothAlgebraicStackOfDimension (Base(G)) (m + (r₀ : ℤ) - r₁) := by
    rw [hdim]
    exact ⟨hG.1.isAlgebraicStack,
      IsSmoothOver.ofFiberwiseEquiv c hc' (schemeStack_smoothOver F.structureMap inferInstance),
      hasDimensionAt_of_isFiberwiseEquiv c hc'
        (smoothSchemeStack_hasDimensionAt F.structureMap (inferInstance : SmoothOfRelativeDimension n _))⟩
  have hfund := behrendFantechiVirtualClass_smoothExpectedDimension hG hB p E H sm
  generalize behrendFantechiVirtualClass hG hB p E H = a at hfund ⊢
  generalize m + (r₀ : ℤ) - r₁ = v at hdim a hfund ⊢
  subst v
  exact bigJFixed_image_pairing F tf i G hG proper π hc coeff f hf him hd ta r hr hev a hfund

end HodgeAtoms
