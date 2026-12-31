module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.image_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coarse_section.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fundamental_lift.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.betti_lift
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_cycle_class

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

/-- On the fixed component presented by a closed image, the equivariant lift
of the fundamental class integrates every test by the ordinary trace. -/
theorem bigJFixed_image_pairing (F : SmoothProjectiveComplexVariety)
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
    ∀ (a : rationalChowGroup (Base(G)).X (n : ℤ)), IsFundamentalRationalClass (Base(G)) hG n a →
    ∀ (q : Polynomial (CohomologyRing F)) (k : ℤ),
      (bigJFixed_componentScalar A
        (localizedTrivialActionBettiCycleClass 1 G hG proper π hc coeff
          (localizedHomogeneousChowClass (trivialEquivariantDMStack G hG 1) n
            (trivialEquivariantChowLift 1 G hG hd n a)))
        ((borelTrivialActionPolynomialEquiv A ta).symm
          (borelCohomologyRingPullback (R := ℂ) r hr
            (borelTrivialActionPolynomialEquiv (ComplexPoint F.over) tf q)))).coeff k =
        cohomologyForm F (q.toLaurent.coeff k) := by
  intro n A b cmp ev _ _ ta r hr hev a ha q k
  obtain ⟨p,hp,hfip⟩ := bigJFixed_image_equiv (G := Base(G)) i f hf him
  let : IsLocallyNoetherian F.over.left := LocallyOfFiniteType.isLocallyNoetherian F.over.hom
  let : LocallyOfFiniteType (F.over.left ↘ S) := inferInstanceAs (LocallyOfFiniteType F.over.hom)
  obtain ⟨g,hg,hz⟩ := bigJFixed_fundamental_lift F n hG proper π hc a ha p hp
  have hs := bigJFixed_coarse_section hG π hc i f r hev p hfip g hg
  rw [localizedTrivialActionBettiCycleClass_lift]
  refine bigJFixed_betti_lift F tf A ta r hr _ ?_ q k
  rw [hz, ← LinearMap.comp_apply, ← homologyMap_comp, hs, homologyMap_id]
  rfl

end HodgeAtoms
