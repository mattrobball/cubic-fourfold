module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.virtual_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.virtual_retract.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.retract_rank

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

/-- Before the moving Euler correction, all polynomial tests give ordinary
integration when both stacks are smooth schemes and the ambient rank is expected. -/
theorem bigJFixed_uncorrected (F : SmoothProjectiveComplexVariety)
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
    (D : SmoothProjectiveComplexVariety) {X : StackOver S} (hX : IsSeparatedDMFiniteType X)
    (v : StackOver.Hom X ⟨schemeStack D.scheme, schemeStackMap D.structureMap⟩)
    (hv : v.left.IsFiberwiseEquiv)
    (inc : StackOver.Hom (Base(G)) X) (hS : IsAlgebraicStack (schemeStack S))
    (E : RelativePerfectObstructionTheory X.toBase hX.1 hS) {r₁ r₀ : ℕ}
    (he : E.HasRanks r₁ r₀)
    (hdim : (r₀ : ℤ) - r₁ = (TopologicalSpace.dim D.over.left : ℤ))
    (desc : _) (x : LocalizedEquivariantChow (trivialEquivariantDMStack G hG 1))
    (ht : AbsoluteRestrictedVirtualLocalizationTerm 1 G hG hX.1 hS inc E.presentation
      E.morphism desc (trivialEquivariantDMStack G hG 1) x) :
    let A := complexAlgebraicSpaceRealization.obj M
    let b := (complexAlgebraicSpaceSchemeMap Y (𝟙 _)).hom
    let cmp := IsHomeomorph.homeomorph b (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Y)
    let ev := cmp.symm.toContinuousMap.comp
      (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hG π hc f).val).hom
    ∀ [MulAction ℂˣ A] [ContinuousSMul ℂˣ A] (ta : ∀ (t : ℂˣ) (v : A), t • v = v)
      (r : C(A,ComplexPoint F.over)) (hr : ∀ (t : ℂˣ) (v : A), r (t • v) = t • r v),
      ev = (Point.continuousMap i).comp r →
    let Fc := trivialEquivariantDMStack G hG 1
    ∃ (y : LocalizedEquivariantChow Fc) (d' : _) (hd' : IsTorsorQuotientCoconeEvaluation
        (𝟙 T) G G (trivialCoherentAction (yonedaGrp.obj T) G.val) (𝟙 _) d'),
      RestrictedMovingEulerCorrection 1 G hG
        ((dmStackDerivedPullback inc.left hX.1 hG.1).obj (DerivedCategory.Q.obj E.resolution))
        desc Fc (trivialActionQuotientProjection T G d' hd').left y x ∧
    ∀ (q : Polynomial (CohomologyRing F)) (k : ℤ),
      (bigJFixed_componentScalar A
        (localizedTrivialActionBettiCycleClass 1 G hG proper π hc coeff y)
        ((borelTrivialActionPolynomialEquiv A ta).symm
          (borelCohomologyRingPullback (R := ℂ) r hr
            (borelTrivialActionPolynomialEquiv (ComplexPoint F.over) tf q)))).coeff k =
        cohomologyForm F (q.toLaurent.coeff k) := by
  intro A b cmp ev _ _ ta r hr hev Fc
  obtain ⟨w,hw,_⟩ := bigJFixed_image_equiv (G := Base(G)) i f hf him
  obtain ⟨hB,E₀,a₁,a₀,H,hret,d,hd,d',hd',hm⟩ :=
    bigJFixed_virtual_retract 1 G hG hX.1 hS inc E.presentation E.morphism desc x ht
  let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
  let q : StackOver.Hom (Base(G)) base := StackOver.Hom.mk' (Base(G)).toBase (fun _ _ => rfl)
  have heq := bigJFixed_retract_rank D F hX hG v hv w hw inc hS E E₀
    he H.presentation.obstructionRanks hdim hret
  refine ⟨_,d',hd',hm,?_⟩
  exact bigJFixed_virtual_pairing F tf i G hG proper π hc coeff f hf him hd ta r hr hev hB q E₀ H
    (by rw [zero_add]; exact heq)

end HodgeAtoms
