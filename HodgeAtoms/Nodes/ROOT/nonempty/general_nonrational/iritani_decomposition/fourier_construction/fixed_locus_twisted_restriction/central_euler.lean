module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_rank
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_factor_word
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

open QRR
/-- The lifted sum of twisted cycles solves the actual moving Euler equation.
The same scalar restores the rank monomial in the Betti test. -/
theorem bigJFixed_central_euler (F : SmoothProjectiveComplexVariety) (n : ℕ)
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
    ∃ r : Λ, f r = (∏ α : W, equivariantEulerFactor α.val (-(stableMapIndexVirtualRank F n β (V α)))) ∧
      ∀ (m : ℤ) (y : rationalChowGroup M.X m),
      A (r • ∑ j ∈ Finset.range (m.toNat+1), (↑z⁻¹ : Λ)^j •
        L (m-j) (qrrTwistingOperation n β W hw V j m y)) = C (L m y) := by
  intro M hM X π L l hl hall A C
  obtain ⟨r,hr,fr⟩ := bigJFixed_central_rank f z hf hw
    (fun α => (R α).rankA) (fun α => (R α).rankB) l hl hall
  refine ⟨r,fr.trans (Finset.prod_congr rfl fun α _ => ?_),?_⟩
  · have g := (bigJFixed_moving_index F n β V U R x t α).1
    rw [(R α).rank_A x t, (R α).rank_B x t] at g
    rw [← g, neg_sub]
  intro m y
  have h := bigJFixed_central_lift F n β hw V U R x t H hH hd p hp E G hE hG ea eb
    (↑z⁻¹ : Λ) l hl hall m y
  have h₁ := bigJFixed_central_factor_word X χ z hz hw
    (fun α => stackFiniteLocallyFree_pullback π (E α)) (fun α => (R α).rankA) l
  have h₂ := bigJFixed_central_factor_word X χ z hz hw
    (fun α => stackFiniteLocallyFree_pullback π (G α)) (fun α => (R α).rankB) l
  unfold A C
  dsimp only at h₁ h₂ hr
  rw [h₁, h₂, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, smul_smul, hr]
  exact congrArg (_ • ·) h
end HodgeAtoms
