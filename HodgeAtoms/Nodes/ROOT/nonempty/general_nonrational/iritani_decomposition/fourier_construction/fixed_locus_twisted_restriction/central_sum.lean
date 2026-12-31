module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_rank
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_push.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition.api
public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces AlgebraicTopology.Singular
open scoped TensorProduct Pseudofunctor.StrongTrans

namespace HodgeAtoms
open Stack QRR
set_option quotPrecheck false
local notation "Λ" => Localization (equivariantChowDenominators.{0} 1)

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Rep(" U ")" => (StackOver.mk (schemeStack (Over.left U)) (schemeStackMap (Over.hom U)) : StackOver S)
set_option quotPrecheck false
local notation "Base(" F ")" => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Laur" => LaurentPolynomial ℂ
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
open scoped Bicategory MonObj

/-- Compare the weighted sum of coefficients of the twisted evaluation cycle with its
ordinary lift on the trivial-action stack, for an arbitrary polynomial test. -/
theorem bigJFixed_central_sum
    (F : SmoothProjectiveComplexVariety) (W : Finset ℤ) (hW : 0 ∉ W)
    (V : W → FiniteLocallyFreeSheaf F.scheme) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
    (b : Fin n → ℕ)
    (G : FppfSliceStack S) (hG : IsSeparatedDMFiniteType (Base(G)))
    (hproper : dmFiniteTypeProperStacks.IsProperStack (Base(G)))
    {U : Over (AlgSpace.ofScheme.obj S)} (π : StackOver.Hom (Base(G)) (StackOver.ofAlgSpace U))
    (hc : coarseModuliSpaceDMStack (Base(G)) hG.1 hG.2.1 hG.2.2 U.left π.left)
    (coeff : Localization (equivariantChowDenominators.{0} 1) →+* Laur)
    (z : Λˣ) (hz : coeff z = LaurentPolynomial.T 1)
    (r : Λ) (hr : coeff r = ∏ α : W, equivariantEulerFactor α.val
      (-(stableMapIndexVirtualRank F n β (V α))))
    {d : _} (hd : IsTorsorQuotientCoconeEvaluation (𝟙 T') G G
      (trivialCoherentAction (yonedaGrp.obj T') G.val) (𝟙 _) d) :
    let D : ℤ := Stack.gwVirtualDimension F n β
    let M := stableMapDMRealization F n β
    let Fn := schemePower F.over n
    have hFnProps := schemePower_projective_integral F n
    letI : IsLocallyNoetherian Fn.left := hFnProps.2.1
    letI : IsSeparated Fn.hom := hFnProps.2.2.2.2.1
    letI : LocallyOfFiniteType Fn.hom := hFnProps.2.2.2.1
    letI : QuasiCompact Fn.hom := hFnProps.2.2.2.2.2
    letI : Fn.left.Over (Spec (.of ℂ)) := ⟨Fn.hom⟩
    letI : LocallyOfFiniteType (Fn.left ↘ Spec (.of ℂ)) := hFnProps.2.2.2.1
    letI : AlgebraicGeometry.IsIntegral Fn.left := hFnProps.1
    letI : IsProjective Fn.hom := hFnProps.2.2.1
    let FnStack : StackOver (Spec (.of ℂ)) := ⟨schemeStack Fn.left, schemeStackMap Fn.hom⟩
    let hM := stableMapDMRealization_dm F n β
    let hMprop := (stableMapDMRealization_properties.{0} F n β).2.2.2.2.2
    let hFn : IsDeligneMumford FnStack.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack FnStack ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack FnStack := schemeStackOver_dm_ft Fn
    let ev : StackOver.Hom M FnStack := evaluationProductMorphism F n β
    let _hEvProper : IsProperMorphismDMStacks hM hFn ev :=
      properDMStack_hom_isProper hM hFn hMprop ev
    ∀ (ρ : StackOver.Hom M (Base(G))) (hρ : IsProperMorphismDMStacks hM hG ρ)
    (w : Polynomial (OrdinaryCohomologyRing (ComplexPoint Fn) ℂ))
    (fev : StackOver.Hom (Base(G)) (StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj Fn)))
    (_he : ∀ x, (ev.left.app ⟨op S⟩).toFunctor.obj x =
      (fev.left.app ⟨op S⟩).toFunctor.obj ((ρ.left.app ⟨op S⟩).toFunctor.obj x)),
    let cmp := IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap Fn (𝟙 _)).hom
      (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Fn)
    let f := cmp.symm.toContinuousMap.comp
      (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hG π hc fev).val).hom
    let v := w.map (ordinaryCohomologyPullback ℂ f).toRingHom
    let X := trivialEquivariantDMStack G hG 1
    let m := D - ∑ i, (b i : ℤ)
    let descendant : rationalChowGroup M.X m :=
      DirectSum.component ℚ ℤ (fun d => rationalChowGroup M.X d) m
        (((List.finRange n).map fun i => stableMapPsiPowerTotal F n β i (b i)).prod
          (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup M.X d) D (virtualFundamentalClass F n β D)))
    let L := fun i (y : rationalChowGroup M.X i) =>
      localizedHomogeneousChowClass X i (trivialEquivariantChowLift 1 G hG hd i
        (chowProperPushforward ℂ i hM hG ρ hρ y))
    let Y := TopCat.of (ComplexPoint Fn)
    let lift := DirectSum.lmap (fun i : ℕ => TensorProduct.mk ℚ Laur (Homology ℚ Y i : Type) 1)
    let rank := ∏ α : W, equivariantEulerFactor α.val (-(stableMapIndexVirtualRank F n β (V α)))
    bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj U)
      (localizedTrivialActionBettiCycleClass 1 G hG hproper π hc coeff
        (r • ∑ j ∈ Finset.range (m.toNat+1), (↑z⁻¹ : Λ)^j •
          L (m-j) (qrrTwistingOperation n β W hW V j m descendant))) v =
    bigJFixed_componentScalar Y (rank • ∑ j ∈ Finset.range (m.toNat+1),
      (LaurentPolynomial.T (-(j : ℤ)) : Laur) •
        lift (projectiveCycleClassTotal Fn (m-j) (qrrTwistedEvaluationCycle F W hW V n β b j))) w := by
  intro D M Fn hFnProps FnStack hM hp hFn ev hev ρ hρ w fev he cmp f v X m desc L Y lift rank
  obtain ⟨A,hA⟩ := bigJFixed_component_linear (complexAlgebraicSpaceRealization.obj U) v
  obtain ⟨B,hB⟩ := bigJFixed_component_linear Y w
  have hi : coeff (↑z⁻¹ : Λ) = LaurentPolynomial.T (-1) := by
    apply (z.isUnit.map coeff).mul_left_cancel
    rw [← map_mul, Units.mul_inv, map_one, hz, ← LaurentPolynomial.T_add]
    simp
  rw [← hA, ← hB, localizedTrivialActionBettiCycleClass_smul, hr, map_smul, map_smul,
    map_sum, map_sum, map_sum]
  refine congrArg (fun a : Laur => rank • a) (Finset.sum_congr rfl fun j _ => ?_)
  rw [localizedTrivialActionBettiCycleClass_smul, map_pow, hi, LaurentPolynomial.T_pow,
    mul_neg_one, map_smul, map_smul, hA, hB]
  exact congrArg (fun a : Laur => (LaurentPolynomial.T (-(j : ℤ)) : Laur) • a)
    (bigJFixed_central_push F W hW V n β b G hG hproper π hc coeff hd ρ hρ w fev he j)
end HodgeAtoms
