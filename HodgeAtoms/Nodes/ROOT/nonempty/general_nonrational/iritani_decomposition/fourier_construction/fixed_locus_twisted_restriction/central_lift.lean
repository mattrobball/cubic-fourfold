module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_corrected
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.localized_cap_lift
import HodgeAtoms.Nodes.Concepts.localized_homogeneous_chow_class.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring.api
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

/-- Clear the normalized Euler denominators on the actual pushed and localized
ordinary lift using étale identifications of both resolution terms. -/
theorem bigJFixed_central_lift (F : SmoothProjectiveComplexVariety) (n : ℕ)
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
      stackFiniteLocallyFree_toEtale (R α).EB) (u : Λ) :
    let M := stableMapDMRealization F n β
    let hM := stableMapDMRealization_dm F n β
    let X := trivialEquivariantDMStack H hH 1
    let π := (trivialActionQuotientProjection Tgrp H desc hd).left
    let A := fun α => localizedEquivariantChernCap X (stackFiniteLocallyFree_pullback π (E α))
    let C := fun α => localizedEquivariantChernCap X (stackFiniteLocallyFree_pullback π (G α))
    let L := fun d (y : rationalChowGroup M.X d) =>
      localizedHomogeneousChowClass X d (trivialEquivariantChowLift 1 H hH hd d
        (chowProperPushforward ℂ d hM hH p hp y))
    ∀ (l : List W), l.Nodup → l.toFinset = Finset.univ →
    ∀ (m : ℤ) (y : rationalChowGroup M.X m),
    let v := fun α : W => algebraMap ℚ Λ (α.val : ℚ)⁻¹ * u
    (l.map fun α => ∑ i ∈ Finset.range ((R α).rankA + 1), v α ^ i • A α i).prod
      (∑ j ∈ Finset.range (m.toNat+1), u^j • L (m-j) (qrrTwistingOperation n β W hw V j m y)) =
    (l.map fun α => ∑ i ∈ Finset.range ((R α).rankB + 1), v α ^ i • C α i).prod (L m y) := by
  intro M hM X π A C L l hl hall m y v
  let : Module ℚ (LocalizedEquivariantChow X) := Module.compHom _ (algebraMap ℚ Λ)
  have : IsScalarTower ℚ Λ (LocalizedEquivariantChow X) :=
    IsScalarTower.of_compHom ℚ Λ _
  have add (d : ℤ) (a b : EquivariantChowGroup X d) :
      localizedHomogeneousChowClass X d (a+b) = localizedHomogeneousChowClass X d a +
        localizedHomogeneousChowClass X d b := by
    rw [localizedHomogeneousChowClass_eq, localizedHomogeneousChowClass_eq,
      localizedHomogeneousChowClass_eq, map_add]
    exact LocalizedEquivariantChow.tmul_add X _ _ _
  let J : ∀ d, rationalChowGroup M.X d →ₗ[ℚ] LocalizedEquivariantChow X :=
    fun d => (AddMonoidHom.mk' (L d) (by
      intro a b
      simp only [L, map_add]
      exact add d _ _)).toRatLinearMap
  refine bigJFixed_central_corrected F n β hw V U R x t u J A C ?_ ?_ l hl hall m y
  · intro α i _ d z
    exact bigJFixed_localized_cap_lift H hH hd hM p hp (E α) (R α).EA _ (hE α)
      (R α).rank_A (ea α) i rfl z _ rfl
  · intro α i _ d z
    exact bigJFixed_localized_cap_lift H hH hd hM p hp (G α) (R α).EB _ (hG α)
      (R α).rank_B (eb α) i rfl z _ rfl
end HodgeAtoms
