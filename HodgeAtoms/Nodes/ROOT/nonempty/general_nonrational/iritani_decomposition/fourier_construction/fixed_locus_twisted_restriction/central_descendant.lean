module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_euler
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_psi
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

open QRR
/-- Ordered powers of first Chern caps commute with an Euler cap word. -/
theorem bigJFixed_central_psi_commute {n : ℕ} {W : Finset ℤ} (hw : 0 ∉ W)
    (H : FppfSliceStack S) (hH : IsSeparatedDMFiniteType (Base(H)))
    {desc : _} (hd : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) H H
      (trivialCoherentAction (yonedaGrp.obj Tgrp) H.val) (𝟙 _) desc)
    (B : Fin n → StackFiniteLocallyFreeModule (Base(H)).X)
    (hB : ∀ i z t, ((B i).pullback z).rank t = 1)
    (b : Fin n → ℕ)
    (χ : ULift.{0} (Fin 1) →₀ ℤ) (z : Λˣ)
    (hz : (z : Λ) = algebraMap _ Λ (equivariantChowCharacterGenerator χ))
    (l : List W)
    (J : W → StackFiniteLocallyFreeModule (Base(H)).X)
      (d : W → ℕ) (hj : ∀ α y u, ((J α).pullback y).rank u = d α) :
      let X := trivialEquivariantDMStack H hH 1
      let π := (trivialActionQuotientProjection Tgrp H desc hd).left
      let ψ := (List.ofFn fun i =>
        localizedEquivariantChernCap X (stackFiniteLocallyFree_pullback π (B i)) 1 ^ b i).prod
      Commute ψ (localizedEquivariantChowCap X (l.map fun α => characterWeightEulerFactor X
        (stackFiniteLocallyFree_pullback π (J α)) (d α) (α.val • χ)).prod) := by
    intro X π ψ
    unfold ψ
    rw [bigJFixed_central_factor_word X χ z hz hw (fun α => stackFiniteLocallyFree_pullback π (J α)) d l]
    apply Commute.smul_right
    apply Commute.list_prod_left
    intro y hy
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
    apply Commute.pow_left
    apply Commute.list_prod_right
    intro w hw'
    obtain ⟨α,_,rfl⟩ := List.mem_map.mp hw'
    apply Commute.sum_right
    intro k _
    exact (commute_localizedEquivariantChernCap X _ _
      (stackFiniteLocallyFree_pullback_rank π (B i) 1 (hB i))
      (stackFiniteLocallyFree_pullback_rank π (J α) (d α) (hj α)) 1 k).smul_right _

/-- Descendants of the inverse Euler correction are the finite lifted twisted series. -/
theorem bigJFixed_central_descendant (F : SmoothProjectiveComplexVariety) (n : ℕ)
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
    let descendant : rationalChowGroup M.X m :=
      DirectSum.component ℚ ℤ (fun d => rationalChowGroup M.X d) m
        (((List.finRange n).map fun i => stableMapPsiPowerTotal F n β i (b i)).prod
          (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup M.X d) D (virtualFundamentalClass F n β D)))
    let ψ := (List.ofFn fun i =>
      localizedEquivariantChernCap X (stackFiniteLocallyFree_pullback π (B i)) 1 ^ b i).prod
    ∀ q : LocalizedEquivariantChow X, Function.Injective A →
      A q = C (L D (virtualFundamentalClass F n β D)) →
    ∃ r : Λ, f r = (∏ α : W, equivariantEulerFactor α.val (-(stableMapIndexVirtualRank F n β (V α)))) ∧
      ψ q = r • ∑ j ∈ Finset.range (m.toNat+1), (↑z⁻¹ : Λ)^j •
        L (m-j) (qrrTwistingOperation n β W hw V j m descendant) := by
  refine fun l hl hall q inj eq => ?_
  let X := trivialEquivariantDMStack H hH 1
  have aux
      (a c g : Module.End Λ (LocalizedEquivariantChow X)) (u v w y : LocalizedEquivariantChow X) (ha : Commute g a) (hc : Commute g c)
      (hu : Function.Injective a) (hv : a u = c v) (hw : g v = w) (hy : a y = c w) :
      g u = y := by
    apply hu
    rw [← mul_apply_eq_comp, ← ha.eq, mul_apply_eq_comp, hv,
      ← mul_apply_eq_comp, hc.eq, mul_apply_eq_comp, hw, hy]
  have result := bigJFixed_central_euler F n β hw V U R x t H hH hd p hp E G hE hG ea eb
    χ z hz f hf l hl hall
  refine ⟨result.choose,result.choose_spec.1,?_⟩
  refine aux _ _ _ q _ _ _ ?_ ?_ inj eq ?_ (result.choose_spec.2 _ _)
  · exact bigJFixed_central_psi_commute hw H hH hd B hB b χ z hz l E (fun α => (R α).rankA) hE
  · exact bigJFixed_central_psi_commute hw H hH hd B hB b χ z hz l G (fun α => (R α).rankB) hG
  · exact bigJFixed_central_psi F n β H hH hd p hp B hB e b
end HodgeAtoms
