module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cover_cap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pairing_expansion
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.base_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pairing_power
import HodgeAtoms.Nodes.def.chow.trivial_action_mixed_stage_projection
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.base_cycle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.base_degree

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces AlgebraicTopology.Singular
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Rep(" U ")" => (StackOver.mk (schemeStack (Over.left U)) (schemeStackMap (Over.hom U)) : StackOver S)
open scoped TensorProduct
local notation "Alg(" U ")" => (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (Over.hom U))))
/-- A hyperplane whose top cap on the flat lift has degree one normalizes the
mixed pairing on the finite Borel stage. -/
theorem bigJFixed_gamma_unit (Z : Over S) [AlgebraicGeometry.IsIntegral Z.left]
    [IsLocallyNoetherian Z.left] [IsProjective Z.hom]
    (s : ℕ) [SmoothOfRelativeDimension s Z.hom]
    [T2Space (ComplexPoint Z)] [SecondCountableTopology (ComplexPoint Z)]
    (hp : IsProperMorphismDMStacks (schemeStackOver_dm_ft Z) (baseStackL_dm ℂ) (toBaseHomL Rep(Z)))
    (B : StackFiniteLocallyFreeModule Alg(Z).X)
    (hB : ∀ (x : Alg(Z).X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (B.pullback x).rank t = 1)
    [hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Alg(Z).X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale B)]
    (L : InvertibleSheaf Z.left) (e : (B.pullback ⟨Z.left, ⟨⟨𝟙 Z.left⟩⟩⟩).obj ≅ L.obj)
    (b : C(ComplexPoint Z, borelApproximation PUnit.{1} s))
    (l : OrdinaryCohomologyRing (borelApproximation PUnit.{1} s) ℂ)
    (hl : ordinaryCohomologyPullback ℂ b l =
      DirectSum.of (fun n => ((TopCat.of (ComplexPoint Z)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type))
        2 (complexIntegralClass (TopCat.of (ComplexPoint Z)) 2 (algebraicLineBundleFirstChernClass Z s L)))
    (hcap : ∀ (hf : IsFlatMorphismDMStacks (toBaseHomL Rep(Z)).left)
        (hd : IsPureRelativeDimensionDMStacks (toBaseHomL Rep(Z)).left s)
        (a : rationalChowGroup (schemeStack S) 0),
      let y := rationalChowFlatPullback (schemeStackOver_dm_ft Z) (baseStackL_dm ℂ)
        (toBaseHomL Rep(Z)) hf s hd 0 a
      chowProperPushforward ℂ 0 (schemeStackOver_dm_ft Z) (baseStackL_dm ℂ) (toBaseHomL Rep(Z)) hp
        (rationalChowReindex (sub_self (s : ℤ))
          (firstChernChowOperationIter Alg(Z) (schemeStackOver_dm_ft Z)
            (stackFiniteLocallyFree_toEtale B) s s (rationalChowReindex (zero_add (s : ℤ)) y))) = a) :
    mixedKroneckerPairing ℂ (borelApproximation PUnit.{1} s) (2*s) ((l ^ s) (2*s))
      (homologyMap ℚ (2*s) (TopCat.ofHom b) (rationalFundamentalClass s Z)) = 1 := by
  let : Smooth Z.hom := SmoothOfRelativeDimension.smooth s Z.hom
  let : PureRelativeDimension s Z.hom :=
    ((smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension Z.hom).mp
      (inferInstance : SmoothOfRelativeDimension s Z.hom)).2
  let : Z.left.Over S := ⟨Z.hom⟩
  let : LocallyOfFiniteType (Z.left ↘ S) := inferInstanceAs (LocallyOfFiniteType Z.hom)
  let E : HodgeAtoms.Stack.ChowGroup (schemeStack S) 0 ≃ₗ[ℤ] TauCeti.AlgebraicGeometry.Chow.ChowGroup S 0 := (exists_addEquiv_chowGroup_schemeStack ℂ S 0).choose.toIntLinearEquiv
  obtain ⟨a, ha⟩ := (E.baseChange ℤ ℚ _ _).surjective ((1 : ℚ) ⊗ₜ[ℤ]
    TauCeti.AlgebraicGeometry.Chow.cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 S) 0))
  have hf := dmStack_toSpec_flatL Rep(Z) (schemeStackOver_dm_ft Z).1
  have hd : IsPureRelativeDimensionDMStacks (toBaseHomL Rep(Z)).left s :=
    by rw [toBaseHomL_left]; exact schemeStackMap_isPureRelativeDimensionDMStacks (φ := Z.hom) (n := s)
  let y := rationalChowReindex (zero_add (s : ℤ)) (rationalChowFlatPullback (schemeStackOver_dm_ft Z)
    (baseStackL_dm ℂ) (toBaseHomL Rep(Z)) hf s hd 0 a)
  have hcl := bigJFixed_base_cycle Z s a ha hf hd
  have h := bigJFixed_pairing_power Z s s (schemeStackOver_dm_ft Z) B hB L e y s 0
    (by omega) 1
  dsimp only [LinearMap.comp_apply] at h
  dsimp only at hcl
  rw [mul_one] at h
  rw [← mixedKroneckerPairing_naturality, ← ordinaryCohomologyPullback_apply]
  change mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint Z)) (2*s)
    ((ordinaryCohomologyPullback ℂ b (l ^ s)) (2*s)) _ = 1
  rw [map_pow, hl, ← hcl]
  refine h.trans (bigJFixed_base_degree Z hp _ ?_)
  erw [hcap hf hd a]
  exact ha
end HodgeAtoms
