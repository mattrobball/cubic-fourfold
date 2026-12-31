module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_descendant
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_sum
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_factor_word
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_euler_cap_independent.commute_cap
public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms
open Stack SchemeEtaleZariski

local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false
local notation "Base(" G ")" => StackOver.ofSlice (G).val (G).property.1 (G).property.2
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Λ" => Localization (equivariantChowDenominators.{0} 1)

open QRR Opposite AlgebraicTopology.Singular
open scoped TensorProduct
local notation "Laur" => LaurentPolynomial ℂ
/-- A corrected central descendant lies in the span of ordinary lifts and
has the moments of the twisted evaluation cycle on every polynomial. -/
theorem bigJFixed_central_realization (F : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
    {W : Finset ℤ} (hw : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    (U : StableMapUniversalCurve F n β)
    (R : ∀ α, StableMapIndexResolution U (stableMapDMRealization_dm F n β).1
      ((normalChartEtaleModule F.scheme).obj (V α).obj))
    (x : (stableMapDMRealization F n β).X.toSchPseudofunctor.CoGrothendieck)
    (t : x.base)
    (H : FppfSliceStack S) (hH : IsSeparatedDMFiniteType (Base(H)))
    {desc : _} (hd : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) H H
      (trivialCoherentAction (yonedaGrp.obj Tgrp) H.val) (𝟙 _) desc)
    (p : StackOver.Hom (stableMapDMRealization F n β) (Base(H)))
    (hp : IsProperMorphismDMStacks (stableMapDMRealization_dm F n β) hH p)
    (E G : W → StackFiniteLocallyFreeModule (Base(H)).X)
    (hE : ∀ α z w, ((E α).pullback z).rank w = (R α).rankA)
    (hG : ∀ α z w, ((G α).pullback z).rank w = (R α).rankB)
    (ea : ∀ α, stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left (E α)) ≅
      stackFiniteLocallyFree_toEtale (R α).EA)
    (eb : ∀ α, stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left (G α)) ≅
      stackFiniteLocallyFree_toEtale (R α).EB)
    (B : Fin n → StackFiniteLocallyFreeModule (Base(H)).X)
    (hB : ∀ i z t, ((B i).pullback z).rank t = 1)
    (e : ∀ i, stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left (B i)) ≅
      stableMapPsiPowerCotangentModule F n β (stableMapDMRealization_dm F n β).1
        (chosenStableMapMarkedCotangentPresentation F n β (stableMapDMRealization_dm F n β).1) i)
    (b : Fin n → ℕ)
    (χ : ULift.{0} (Fin 1) →₀ ℤ) (z : Λˣ)
    (hz : (z : Λ) = algebraMap _ Λ (equivariantChowCharacterGenerator χ))
    (f : Λ →+* LaurentPolynomial ℂ) (hf : f z = LaurentPolynomial.T 1) :
    let M := stableMapDMRealization F n β
    let hM := stableMapDMRealization_dm F n β
    let X := trivialEquivariantDMStack H hH 1
    let π := (trivialActionQuotientProjection Tgrp H desc hd).left
    let L := fun d (y : rationalChowGroup M.X d) =>
      localizedHomogeneousChowClass X d (trivialEquivariantChowLift 1 H hH hd d
        (chowProperPushforward ℂ d hM hH p hp y))
    ∀ (l : List W), l.Nodup → l.toFinset = Finset.univ →
    let A := localizedEquivariantChowCap X (l.map fun α => characterWeightEulerFactor X
      (stackFiniteLocallyFree_pullback π (E α)) (R α).rankA (α.val • χ)).prod
    let C := localizedEquivariantChowCap X (l.map fun α => characterWeightEulerFactor X
      (stackFiniteLocallyFree_pullback π (G α)) (R α).rankB (α.val • χ)).prod
    let D := gwVirtualDimension F n β
    let m := D - ∑ i, (b i : ℤ)
    let ψ := (List.ofFn fun i =>
      localizedEquivariantChernCap X (stackFiniteLocallyFree_pullback π (B i)) 1 ^ b i).prod
    ∀ q : LocalizedEquivariantChow X, Function.Injective A →
      A q = C (L D (virtualFundamentalClass F n β D)) →
    ψ q ∈ Submodule.span Λ {x | ∃ i y, L i y = x} ∧
    ∀ (hproper : dmFiniteTypeProperStacks.IsProperStack (Base(H)))
      {Z : Over (AlgSpace.ofScheme.obj S)} (π₀ : StackOver.Hom (Base(H)) (StackOver.ofAlgSpace Z))
      (hc : coarseModuliSpaceDMStack (Base(H)) hH.1 hH.2.1 hH.2.2 Z.left π₀.left),
    let Fn := schemePower F.over n
    have hFnProps := schemePower_projective_integral F n
    letI : IsLocallyNoetherian Fn.left := hFnProps.2.1
    letI : Fn.left.Over (Spec (.of ℂ)) := ⟨Fn.hom⟩
    letI : LocallyOfFiniteType (Fn.left ↘ Spec (.of ℂ)) := hFnProps.2.2.2.1
    letI : AlgebraicGeometry.IsIntegral Fn.left := hFnProps.1
    letI : IsProjective Fn.hom := hFnProps.2.2.1
    let ev := evaluationProductMorphism F n β
    ∀ (fev : StackOver.Hom (Base(H)) (StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj Fn))),
    (∀ o, (ev.left.app ⟨op S⟩).toFunctor.obj o =
      (fev.left.app ⟨op S⟩).toFunctor.obj ((p.left.app ⟨op S⟩).toFunctor.obj o)) →
    let cmp := IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap Fn (𝟙 _)).hom
      (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Fn)
    let g := cmp.symm.toContinuousMap.comp
      (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hH π₀ hc fev).val).hom
    let Y := TopCat.of (ComplexPoint Fn)
    let lift := DirectSum.lmap (fun i : ℕ => TensorProduct.mk ℚ Laur (Homology ℚ Y i : Type) 1)
    let rank := ∏ α : W, equivariantEulerFactor α.val (-(stableMapIndexVirtualRank F n β (V α)))
    ∀ w : Polynomial (OrdinaryCohomologyRing Y ℂ),
    bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj Z)
      (localizedTrivialActionBettiCycleClass 1 H hH hproper π₀ hc f (ψ q))
      (w.map (ordinaryCohomologyPullback ℂ g).toRingHom) =
    bigJFixed_componentScalar Y (rank • ∑ j ∈ Finset.range (m.toNat+1),
      (LaurentPolynomial.T (-(j : ℤ)) : Laur) •
        lift (projectiveCycleClassTotal Fn (m-j) (qrrTwistedEvaluationCycle F W hw V n β b j))) w := by
  refine fun l hl hall q inj eq => ?_
  have h := bigJFixed_central_descendant F n β hw V U R x t H hH hd p hp E G hE hG ea eb
    B hB e b χ z hz f hf l hl hall q inj eq
  rw [h.choose_spec.2]
  constructor
  · apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨_,_,rfl⟩
  · refine fun hproper Z π₀ hc fev he w => ?_
    exact bigJFixed_central_sum F W hw V n β b H hH hproper π₀ hc f z hf h.choose
      h.choose_spec.1 hd p hp w fev he
end HodgeAtoms
