module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.virtual_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.virtual_retract.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.uncorrected
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_correction
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_correction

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

attribute [local instance] smallEtaleHasDerivedCategory

/-- Keep the descent of the coherent action while recovering the ordinary
trace of the uncorrected fixed cycle. -/
theorem bigJFixed_coherent_pairing (F : SmoothProjectiveComplexVariety)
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
    (D : SmoothProjectiveComplexVariety) (X : FppfSliceStack S)
    (hX : IsSeparatedDMFiniteType (Base(X)))
    (v : StackOver.Hom (Base(X)) ⟨schemeStack D.scheme, schemeStackMap D.structureMap⟩)
    (hv : v.left.IsFiberwiseEquiv)
    (hS : IsAlgebraicStack (schemeStack S))
    (E : RelativePerfectObstructionTheory (Base(X)).toBase hX.1 hS) {r₁ r₀ : ℕ}
    (he : E.HasRanks r₁ r₀)
    (hdim : (r₀ : ℤ) - r₁ = (TopologicalSpace.dim D.over.left : ℤ))
    (B : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (strict : StrictSliceGroupAction T X.val)
    (act : DmStackGroupAction (G := (T).X) (Base(X)).X (Base(X)).toBase)
    (hTX : IsDeligneMumford (groupSchemeActionProduct (T).X (Base(X))).X)
    (α : (trivialCoherentAction (yonedaGrp.obj T) G.val).action ⟶ B.action)
    (δ : _) (x : LocalizedEquivariantChow (trivialEquivariantDMStack G hG 1))
    (hx : CoherentFixedComponentContribution 1 G hG X rfl hX.1 hS B strict act hTX α
      E.presentation E.morphism δ (trivialEquivariantDMStack G hG 1) x) :
    let A := complexAlgebraicSpaceRealization.obj M
    let b := (complexAlgebraicSpaceSchemeMap Y (𝟙 _)).hom
    let cmp := IsHomeomorph.homeomorph b (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Y)
    let ev := cmp.symm.toContinuousMap.comp
      (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hG π hc f).val).hom
    ∀ [MulAction ℂˣ A] [ContinuousSMul ℂˣ A] (ta : ∀ (t : ℂˣ) (v : A), t • v = v)
      (r : C(A,ComplexPoint F.over)) (hr : ∀ (t : ℂˣ) (v : A), r (t • v) = t • r v),
      ev = (Point.continuousMap i).comp r →
    let Fc := trivialEquivariantDMStack G hG 1
    ∃ y : LocalizedEquivariantChow Fc,
      bigJFixedMovingCorrection 1 G hG X hX.1 B strict act hTX α
        (K := DerivedCategory.Q.obj E.resolution) δ y x ∧
    ∀ (q : Polynomial (CohomologyRing F)) (k : ℤ),
      (bigJFixed_componentScalar A
        (localizedTrivialActionBettiCycleClass 1 G hG proper π hc coeff y)
        ((borelTrivialActionPolynomialEquiv A ta).symm
          (borelCohomologyRingPullback (R := ℂ) r hr
            (borelTrivialActionPolynomialEquiv (ComplexPoint F.over) tf q)))).coeff k =
        cohomologyForm F (q.toLaurent.coeff k) := by
  intro A b cmp ev _ _ ta r hr hev Fc
  let inc := coherentActionUnderlyingMap T G (trivialCoherentAction (yonedaGrp.obj T) G.val) X B α
  obtain ⟨θ,hθ,desc,hdesc,ht⟩ := (CoherentFixedComponentContribution_def 1 G hG X hX.1 hS
    B strict act hTX α E.presentation E.morphism Fc x).mp hx
  obtain ⟨y,d,hd,hm,hy⟩ := bigJFixed_uncorrected F tf i G hG proper π hc coeff f hf him D
    hX v hv inc hS E he hdim desc x ht ta r hr hev
  exact ⟨y,⟨θ,hθ,desc,hdesc,d,hd,hm⟩,hy⟩

end HodgeAtoms
