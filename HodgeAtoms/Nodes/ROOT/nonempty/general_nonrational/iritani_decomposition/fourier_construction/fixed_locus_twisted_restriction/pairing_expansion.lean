module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cycle_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces AlgebraicTopology.Singular
open scoped TensorProduct

namespace HodgeAtoms
open Stack

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Rep(" U ")" => (StackOver.mk (schemeStack (Over.left U)) (schemeStackMap (Over.hom U)) : StackOver S)

local notation "Alg(" U ")" => (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (Over.hom U))))

/-- Pair a Chern monomial on a projective test by capping its pushforward. -/
theorem bigJFixed_generator_cap
    {G : StackOver S} (hG : IsSeparatedDMFiniteType G)
    (hproper : dmFiniteTypeProperStacks.IsProperStack G)
    {A : Over (AlgSpace.ofScheme.obj S)} (π : StackOver.Hom G (StackOver.ofAlgSpace A))
    (hcoarse : coarseModuliSpaceDMStack G hG.1 hG.2.1 hG.2.2 A.left π.left)
    {M : StackOver S} (hM : IsSeparatedDMFiniteType M)
    (ρ : StackOver.Hom M G) (hρ : IsProperMorphismDMStacks hM hG ρ)
    (N : SheafOfModules.{1} (structureSheaf M.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf M.X.toSchPseudofunctor) N]
    (t j k : ℕ) (hk : (t : ℤ) - j = k)
    (β : OrdinaryCohomologyRing (complexAlgebraicSpaceRealization.obj A) ℂ)
    (Z : Over S) [AlgebraicGeometry.IsIntegral Z.left] [IsLocallyNoetherian Z.left]
    [IsProjective Z.hom] [SmoothOfRelativeDimension t Z.hom]
    [T2Space (ComplexPoint Z)] [SecondCountableTopology (ComplexPoint Z)]
    (u : StackOver.Hom Rep(Z) M) (hu : IsProperMorphismDMStacks (schemeStackOver_dm_ft Z) hM u)
    (x : rationalChowGroup Rep(Z).X (t : ℤ))
    (g : (Over.post AlgSpace.ofScheme).obj Z ⟶ A)
    (hg : Nonempty (Pseudofunctor.StrongTrans.Modification ((u.left.vcomp ρ.left).vcomp π.left)
      (HodgeAtoms.Stack.ofPresheafHom g.left.hom)))
    (B : StackFiniteLocallyFreeModule Alg(Z).X) (L : InvertibleSheaf Z.left)
    (hB : ∀ (z : Alg(Z).X.toSchPseudofunctor.CoGrothendieck) (a : z.base), (B.pullback z).rank a = 1)
    [hi : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Alg(Z).X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale B)]
    (hb : stackFiniteLocallyFree_toEtale B ≅
      rationalSectionPullbackTarget u.left (schemeStackOver_dm_ft Z).1 hM.1 N)
    (he : (B.pullback ⟨Z.left, ⟨⟨𝟙 Z.left⟩⟩⟩).obj ≅ L.obj) :
    letI : Z.left.Over S := ⟨Z.hom⟩
    letI : LocallyOfFiniteType (Z.left ↘ S) := inferInstanceAs (LocallyOfFiniteType Z.hom)
    let cZ := (exists_addEquiv_chowGroup_schemeStack ℂ Z.left (t : ℤ)).choose.toIntLinearEquiv.toLinearMap.baseChange ℚ
    let X := TopCat.of (ComplexPoint Z)
    let a : OrdinaryCohomologyRing (ComplexPoint Z) ℂ :=
          DirectSum.of (fun n => (X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type))
            2 (complexIntegralClass X 2 (algebraicLineBundleFirstChernClass Z t L))
    mixedKroneckerPairing ℂ X (2*t)
      ((a ^ j * ordinaryCohomologyPullback ℂ (complexAlgebraicSpaceSchemeMap Z g).hom β) (2*t))
      (projectiveCycleClass Z (t : ℤ) (cZ x)) =
    mixedKroneckerPairing ℂ (complexAlgebraicSpaceRealization.obj A) (2*k) (β (2*k))
      (properDMStackBettiCycleClass hG hproper π hcoarse k
        (chowProperPushforward ℂ k hM hG ρ hρ
          (rationalChowReindex hk (firstChernChowOperationIter M hM N j t
            (chowProperPushforward ℂ t (schemeStackOver_dm_ft Z) hM u hu x))))) := by
  intro cZ X a
  let hZ : IsSeparatedDMFiniteType Alg(Z) := schemeStackOver_dm_ft Z
  let f := @CategoryStruct.comp (Over (schemeStack S)) _ Rep(Z).toOver M.toOver G.toOver u ρ
  have hcap := bigJFixed_coarse_pairing_cap hG hproper π hcoarse Z t t hZ B hB L he
    x j k hk f g hg β
  refine Eq.trans hcap ?_
  have eq := @bigJFixed_cap_push Rep(Z) M (schemeStackOver_dm_ft Z) hM u hu (stackFiniteLocallyFree_toEtale B) N hi _ hb t k j hk x
  have ec := LinearMap.congr_fun (chowProperPushforward_comp ℂ (k : ℤ) (schemeStackOver_dm_ft Z) hM hG u ρ hu hρ).2
    (rationalChowReindex hk (firstChernChowOperationIter Alg(Z) hZ (stackFiniteLocallyFree_toEtale B) j t x))
  exact congrArg (fun z => mixedKroneckerPairing ℂ (complexAlgebraicSpaceRealization.obj A)
    (2*k) (β (2*k)) (properDMStackBettiCycleClass hG hproper π hcoarse k z))
    (ec.trans (congrArg (chowProperPushforward ℂ k hM hG ρ hρ) eq))

/-- Expand an insertion on projective tests, then evaluate each term on the coarse
space after the corresponding Chern cap on the original stack. -/
theorem bigJFixed_pairing_expansion
    {G : StackOver S} (hG : IsSeparatedDMFiniteType G)
    (hproper : dmFiniteTypeProperStacks.IsProperStack G)
    {A : Over (AlgSpace.ofScheme.obj S)} (π : StackOver.Hom G (StackOver.ofAlgSpace A))
    (hcoarse : coarseModuliSpaceDMStack G hG.1 hG.2.1 hG.2.2 A.left π.left)
    {M : StackOver S} (hM : IsSeparatedDMFiniteType M)
    (hp : dmFiniteTypeProperStacks.IsProperStack M)
    (ρ : StackOver.Hom M G) (hρ : IsProperMorphismDMStacks hM hG ρ)
    (N : SheafOfModules.{1} (structureSheaf M.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf M.X.toSchPseudofunctor) N]
    (P : Over S)
    [AlgebraicGeometry.IsIntegral P.left] [IsLocallyNoetherian P.left] [IsProjective P.hom]
    [LocallyOfFiniteType (P.left ↘ S)]
    (hP : IsSeparatedDMFiniteType Rep(P))
    (ev : StackOver.Hom M Rep(P)) (hev : IsProperMorphismDMStacks hM hP ev)
    (w : OrdinaryCohomologyRing (ComplexPoint P) ℂ)
    (t : ℕ) {ι : Type} [Fintype ι] (j k : ι → ℕ) (hk : ∀ i, (t : ℤ) - j i = k i)
    (β : ι → OrdinaryCohomologyRing (complexAlgebraicSpaceRealization.obj A) ℂ)
    (test : ∀ (Z : Over S) [AlgebraicGeometry.IsIntegral Z.left] [IsLocallyNoetherian Z.left]
      [IsProjective Z.hom] [SmoothOfRelativeDimension t Z.hom]
      [T2Space (ComplexPoint Z)] [SecondCountableTopology (ComplexPoint Z)]
      (u : StackOver.Hom Rep(Z) M),
      ∃ (c : Z ⟶ P) (g : (Over.post AlgSpace.ofScheme).obj Z ⟶ A)
        (B : StackFiniteLocallyFreeModule Alg(Z).X) (L : InvertibleSheaf Z.left),
        (∀ (U : Scheme.{0}) (x : Rep(Z).X.toSchPseudofunctor.obj ⟨op U⟩),
          ((schemeStackMap c.left).app ⟨op U⟩).toFunctor.obj x =
            (ev.left.app ⟨op U⟩).toFunctor.obj ((u.left.app ⟨op U⟩).toFunctor.obj x)) ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification ((u.left.vcomp ρ.left).vcomp π.left)
          (HodgeAtoms.Stack.ofPresheafHom g.left.hom)) ∧
        (∀ (x : Alg(Z).X.toSchPseudofunctor.CoGrothendieck) (a : x.base), (B.pullback x).rank a = 1) ∧
        TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Alg(Z).X.toSchPseudofunctor)
          (stackFiniteLocallyFree_toEtale B) ∧
        Nonempty (stackFiniteLocallyFree_toEtale B ≅
          rationalSectionPullbackTarget u.left (schemeStackOver_dm_ft Z).1 hM.1 N) ∧
        Nonempty ((B.pullback ⟨Z.left, ⟨⟨𝟙 Z.left⟩⟩⟩).obj ≅ L.obj) ∧
        let X := TopCat.of (ComplexPoint Z)
        let a : OrdinaryCohomologyRing (ComplexPoint Z) ℂ :=
          DirectSum.of (fun n => (X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type))
            2 (complexIntegralClass X 2 (algebraicLineBundleFirstChernClass Z t L))
        ordinaryCohomologyPullback ℂ (complexAnalytification.map c).hom w =
          ∑ i, a ^ j i * ordinaryCohomologyPullback ℂ (complexAlgebraicSpaceSchemeMap Z g).hom (β i))
    (y : rationalChowGroup M.X (t : ℤ)) :
    let cP := (exists_addEquiv_chowGroup_schemeStack ℂ P.left (t : ℤ)).choose.toIntLinearEquiv.toLinearMap.baseChange ℚ
    mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint P)) (2*t) (w (2*t))
      (projectiveCycleClass P (t : ℤ) (cP (chowProperPushforward ℂ t hM hP ev hev y))) =
    ∑ i, mixedKroneckerPairing ℂ (complexAlgebraicSpaceRealization.obj A) (2*k i) (β i (2*k i))
      (properDMStackBettiCycleClass hG hproper π hcoarse (k i)
        (chowProperPushforward ℂ (k i) hM hG ρ hρ
          (rationalChowReindex (hk i) (firstChernChowOperationIter M hM N (j i) t y)))) := by
  intro cP
  let v := (mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint P)) (2*t) (w (2*t))).comp
    ((projectiveCycleClass P (t : ℤ)).comp (cP.comp (chowProperPushforward ℂ t hM hP ev hev)))
  let b (i : ι) := (mixedKroneckerPairing ℂ (complexAlgebraicSpaceRealization.obj A)
    (2*k i) (β i (2*k i))).comp ((properDMStackBettiCycleClass hG hproper π hcoarse (k i)).comp
      ((chowProperPushforward ℂ (k i) hM hG ρ hρ).comp
        ((rationalChowReindex (hk i)).comp (firstChernChowOperationIter M hM N (j i) t))))
  change v y = ∑ i, b i y
  rw [← LinearMap.sum_apply]
  refine LinearMap.congr_fun (bigJFixed_cycle_ext hM hp t v (∑ i, b i) ?_) y
  intro Z hI hNo hPr hSm u hu x
  let : Smooth Z.hom := SmoothOfRelativeDimension.smooth (n := t) (f := Z.hom)
  let : Z.left.Over S := ⟨Z.hom⟩
  let : LocallyOfFiniteType (Z.left ↘ S) := inferInstanceAs (LocallyOfFiniteType Z.hom)
  let := ComplexPoint.secondCountableTopology Z
  obtain ⟨c, g, B, L, hc, hg, hB, hi, ⟨hb⟩, ⟨he⟩, hw⟩ := test Z u
  let hZ := schemeStackOver_dm_ft Z
  refine (bigJFixed_generator_push Z P M hM hZ hP u hu ev hev c hc t x w).trans ?_
  dsimp only at hw
  have hs (q : ι → OrdinaryCohomologyRing (ComplexPoint Z) ℂ) :
      (∑ i, q i) (2*t) = ∑ i, q i (2*t) := by
    exact DirectSum.sum_apply (β := fun n => (TopCat.singularCohomology (ModuleCat.of ℂ ℂ)
      ℂ (ModuleCat.of ℂ ℂ) (TopCat.of (ComplexPoint Z)) n : Type)) Finset.univ q (2*t)
  rw [hw]
  erw [hs, map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact bigJFixed_generator_cap hG hproper π hcoarse hM ρ hρ N t (j i) (k i) (hk i)
    (β i) Z u hu x g hg B L hB hb he

end HodgeAtoms
