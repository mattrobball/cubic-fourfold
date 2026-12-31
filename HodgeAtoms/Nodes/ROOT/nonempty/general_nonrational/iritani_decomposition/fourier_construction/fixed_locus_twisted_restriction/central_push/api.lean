module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projective_evaluation
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle
import all HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_psi_power_total
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.qrr_twisting_operation
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
public import HodgeAtoms.Nodes.«def».qrr_twisted_correlator.projective_cycle_class_total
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

/-- Compare each coefficient of the twisted evaluation cycle with its
ordinary lift on the trivial-action stack, for an arbitrary polynomial test. -/
theorem bigJFixed_central_push
    (F : SmoothProjectiveComplexVariety) (W : Finset ℤ) (hW : 0 ∉ W)
    (V : W → FiniteLocallyFreeSheaf F.scheme) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
    (b : Fin n → ℕ)
    (G : FppfSliceStack S) (hG : IsSeparatedDMFiniteType (Base(G)))
    (hproper : dmFiniteTypeProperStacks.IsProperStack (Base(G)))
    {U : Over (AlgSpace.ofScheme.obj S)} (π : StackOver.Hom (Base(G)) (StackOver.ofAlgSpace U))
    (hc : coarseModuliSpaceDMStack (Base(G)) hG.1 hG.2.1 hG.2.2 U.left π.left)
    (coeff : Localization (equivariantChowDenominators.{0} 1) →+* Laur)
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
    ∀ j : ℕ,
    let i := m - (j : ℤ)
    let y := qrrTwistingOperation n β W hW V j m descendant
    bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj U)
      (localizedTrivialActionBettiCycleClass 1 G hG hproper π hc coeff
        (localizedHomogeneousChowClass X i (trivialEquivariantChowLift 1 G hG hd i
          (chowProperPushforward ℂ i hM hG ρ hρ y)))) v =
    bigJFixed_componentScalar (TopCat.of (ComplexPoint Fn))
      (DirectSum.lmap (fun m : ℕ => TensorProduct.mk ℚ Laur
        (Homology ℚ (TopCat.of (ComplexPoint Fn)) m : Type) 1)
        (projectiveCycleClassTotal Fn i (qrrTwistedEvaluationCycle F W hW V n β b j))) w := by
  intro D M Fn hFnProps FnStack hM hp hFn ev hev ρ hρ w fev he cmp f v X m desc j i y
  let : AlgebraicGeometry.IsIntegral Fn.left := hFnProps.1
  let : IsLocallyNoetherian Fn.left := hFnProps.2.1
  let : IsProjective Fn.hom := hFnProps.2.2.1
  let : Fn.left.Over (Spec (.of ℂ)) := ⟨Fn.hom⟩
  let : LocallyOfFiniteType (Fn.left ↘ Spec (CommRingCat.of ℂ)) := hFnProps.2.2.2.1
  exact bigJFixed_projective_evaluation G hG hproper π hc coeff hd hM hp ρ hρ Fn hFn ev hev
    w fev he i y

end HodgeAtoms
