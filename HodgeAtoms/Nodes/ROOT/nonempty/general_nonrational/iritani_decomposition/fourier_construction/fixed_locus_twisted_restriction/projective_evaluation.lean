module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projective_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projective_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.ordinary_pullback_comp
import TauCeti.Algebra.Polynomial.Laurent.Coeff

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces AlgebraicTopology.Singular
open scoped TensorProduct Pseudofunctor.StrongTrans

namespace HodgeAtoms
open Stack

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Rep(" U ")" => (StackOver.mk (schemeStack (Over.left U)) (schemeStackMap (Over.hom U)) : StackOver S)
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "Base(" F ")" => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Laur" => LaurentPolynomial ℂ
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
open scoped Bicategory MonObj

/-- The coarse pullback of an entire projective polynomial test can be
evaluated directly against the projective pushforward of the cycle. -/
theorem bigJFixed_projective_evaluation (G : FppfSliceStack S) (hG : IsSeparatedDMFiniteType (Base(G)))
    (hproper : dmFiniteTypeProperStacks.IsProperStack (Base(G)))
    {M : Over (AlgSpace.ofScheme.obj S)} (π : StackOver.Hom (Base(G)) (StackOver.ofAlgSpace M))
    (hc : coarseModuliSpaceDMStack (Base(G)) hG.1 hG.2.1 hG.2.2 M.left π.left)
    (coeff : Localization (equivariantChowDenominators.{0} 1) →+* Laur)
    {d : _} (hd : IsTorsorQuotientCoconeEvaluation (𝟙 T') G G
      (trivialCoherentAction (yonedaGrp.obj T') G.val) (𝟙 _) d)
    {Q : StackOver S} (hQ : IsSeparatedDMFiniteType Q) (hp : dmFiniteTypeProperStacks.IsProperStack Q)
    (ρ : StackOver.Hom Q (Base(G))) (hρ : IsProperMorphismDMStacks hQ hG ρ)
    (P : Over S) [AlgebraicGeometry.IsIntegral P.left] [IsLocallyNoetherian P.left]
    [IsProjective P.hom] [LocallyOfFiniteType (P.left ↘ S)]
    (hP : IsSeparatedDMFiniteType Rep(P))
    (ev : StackOver.Hom Q Rep(P)) (hev : IsProperMorphismDMStacks hQ hP ev)
    (w : Polynomial (OrdinaryCohomologyRing (ComplexPoint P) ℂ))
    (fev : StackOver.Hom (Base(G)) (StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj P)))
    (he : ∀ x, (ev.left.app ⟨op S⟩).toFunctor.obj x =
      (fev.left.app ⟨op S⟩).toFunctor.obj ((ρ.left.app ⟨op S⟩).toFunctor.obj x))
    (i : ℤ) (y : rationalChowGroup Q.X i) :
    let cmp := IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap P (𝟙 _)).hom
      (isHomeomorph_complexAlgebraicSpaceSchemeMap_id P)
    let f := cmp.symm.toContinuousMap.comp
      (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hG π hc fev).val).hom
    let v := w.map (ordinaryCohomologyPullback ℂ f).toRingHom
    let X := trivialEquivariantDMStack G hG 1
    bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj M)
      (localizedTrivialActionBettiCycleClass 1 G hG hproper π hc coeff
        (localizedHomogeneousChowClass X i (trivialEquivariantChowLift 1 G hG hd i
          (chowProperPushforward ℂ i hQ hG ρ hρ y)))) v =
    bigJFixed_componentScalar (TopCat.of (ComplexPoint P))
      (DirectSum.lmap (fun m : ℕ => TensorProduct.mk ℚ Laur
        (Homology ℚ (TopCat.of (ComplexPoint P)) m : Type) 1)
        (projectiveCycleClassTotal P i ((chowGroupSchemeStackHom ℂ P.left i).toIntLinearMap.baseChange ℚ
          (chowProperPushforward ℂ i hQ hP ev hev y)))) w := by
  intro cmp f v X
  refine bigJFixed_projective_lift G hG hproper π hc coeff hd hQ hp ρ hρ P hP ev hev w v ?_ i y
  intro l Z u c g h₁ h₂
  have hchart : (complexAnalytification.map c).hom =
      f.comp (complexAlgebraicSpaceSchemeMap Z g).hom :=
    bigJFixed_projective_chart hG π hc ρ P fev ev he Z u c g h₁ h₂
  rw [hchart, ordinaryCohomologyPullback_comp]
  apply congrArg (ordinaryCohomologyPullback ℂ (complexAlgebraicSpaceSchemeMap Z g).hom)
  by_cases hl : l < 0
  · have hnot : l ∉ Set.range (Nat.castEmbedding (R := ℤ)) := by
      rintro ⟨n, rfl⟩
      exact (not_lt_of_ge (Int.natCast_nonneg n)) hl
    rw [LaurentPolynomial.coeff_toLaurent, LaurentPolynomial.coeff_toLaurent,
      Finsupp.mapDomain_of_notMem_range _ _ hnot, Finsupp.mapDomain_of_notMem_range _ _ hnot,
      map_zero]
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hl)
    unfold v
    rw [LaurentPolynomial.coeff_toLaurent_natCast, LaurentPolynomial.coeff_toLaurent_natCast,
      Polynomial.coeff_map]
    rfl

end HodgeAtoms
