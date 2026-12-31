module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projective_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_chern_polynomial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.localized_cap_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part3_c_proper_pushforward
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
set_option quotPrecheck false
local notation "Base(" F ")" => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Laur" => LaurentPolynomial ℂ
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
open scoped Bicategory MonObj

/-- Transport a projective Chern adjunction through a proper pushforward and a trivial lift. -/
theorem bigJFixed_central_chern_lift (G : FppfSliceStack S) (hG : IsSeparatedDMFiniteType (Base(G)))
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
    (B : StackFiniteLocallyFreeModule (Base(G)).X)
    (E : StackFiniteLocallyFreeModule (schemeStack P.left)) (r : ℕ)
    (hB : ∀ x t, (B.pullback x).rank t = r) (hr : ∀ x t, (E.pullback x).rank t = r)
    (iso : stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback ρ.left B) ≅
      stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback ev.left E))
    (k : ℕ) (c : OrdinaryCohomologyRing (ComplexPoint P) ℂ)
    (i : ℤ) (y : rationalChowGroup Q.X i)
    (hadj :
      let pair := fun (a : OrdinaryCohomologyRing (ComplexPoint P) ℂ) (m : ℤ)
          (z : rationalChowGroup (schemeStack P.left) m) =>
        totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint P)) a
          (projectiveCycleClassTotal P m
            (LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ P.left m).toIntLinearMap z))
      ∀ a z, pair a (i - k) (chernOperationsDMStacks Rep(P) hP E r hr k i z) =
        pair (a * c) i z) :
    let cmp := IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap P (𝟙 _)).hom
      (isHomeomorph_complexAlgebraicSpaceSchemeMap_id P)
    let f := cmp.symm.toContinuousMap.comp
      (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hG π hc fev).val).hom
    let g := (ordinaryCohomologyPullback ℂ f).toRingHom
    let X := trivialEquivariantDMStack G hG 1
    let L := localizedHomogeneousChowClass X i (trivialEquivariantChowLift 1 G hG hd i
      (chowProperPushforward ℂ i hQ hG ρ hρ y))
    let test := fun z => bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj M)
      (localizedTrivialActionBettiCycleClass 1 G hG hproper π hc coeff z)
    test (localizedEquivariantChernCap X (stackFiniteLocallyFree_pullback
      (trivialActionQuotientProjection T' G d hd).left B) k L) (w.map g) =
      test L ((w * Polynomial.C c).map g) := by
  intro cmp f g X L test
  have h := bigJFixed_localized_cap_lift G hG hd hQ ρ hρ B
    (stackFiniteLocallyFree_pullback ev.left E) r hB
    (stackFiniteLocallyFree_pullback_rank ev.left E r hr) iso k rfl y _ rfl
  dsimp only at h
  unfold test L X
  rw [h, bigJFixed_projective_evaluation G hG hproper π hc coeff hd hQ hp ρ hρ P hP ev hev w fev he,
    bigJFixed_projective_evaluation G hG hproper π hc coeff hd hQ hp ρ hρ P hP ev hev
      (w * Polynomial.C c) fev he]
  erw [chernOperationsPart3CProperPushforward (K := ℂ)
        _ hP E r hr i k Q hQ ev hev y]
  exact bigJFixed_central_chern_polynomial (TopCat.of (ComplexPoint P)) c _ _
    (fun a => hadj a (chowProperPushforward ℂ i hQ hP ev hev y)) w

end HodgeAtoms
