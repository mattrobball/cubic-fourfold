module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_diagonal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_suffix
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_empty
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition.api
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

open QRR Opposite AlgebraicTopology.Singular
open scoped TensorProduct
local notation "Laur" => LaurentPolynomial ℂ
local notation "Idx" => (Fin 1 →₀ ℤ)
open CategoryTheory.Limits
set_option cleanup.letToHave false in
/-- The central diagonal formula holds for every marking count, even
when the numerical degree is represented only at another count. -/
theorem bigJFixed_central_unconditional (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hw : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    (e : Polynomial (CohomologyRing F)) (he : e.toLaurent = gradedBundleEquivariantEulerClass F W V)
    {ν : Type} [Fintype ν] [DecidableEq ν] (φ : Module.Basis ν ℂ (CohomologyRing F))
    {Γ : Type} [AddCommMonoid Γ] {N m s n : ℕ}
    (δ : Fin N → ℕ) (src : Fin N → Polynomial (CohomologyRing F)) (dual : Fin N → ν → Laur)
    (D : ∀ m : ℕ, Γ → (Fin (m+1) → Fin N) → (Fin m → ℕ) → ℤ → Laur)
    (w : Fin m → Fin N) (k : Fin m → ℕ) (σ : Fin m → Fin s) (d : Fin s → Γ)
    (u : Fin n ↪ Fin s) (k₀ : Fin s → ℕ) (j : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint F.over))
    (out : Polynomial (CohomologyRing F))
    (src₀ : Fin (s+1) → Polynomial (CohomologyRing F))
    (curve : StableMapUniversalCurve F (s+1) β)
    (R : ∀ α, StableMapIndexResolution curve (stableMapDMRealization_dm F (s+1) β).1
      ((normalChartEtaleModule F.scheme).obj (V α).obj))
    (H : FppfSliceStack S) (hH : IsSeparatedDMFiniteType (Base(H)))
    {desc : _} (hd : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) H H
      (trivialCoherentAction (yonedaGrp.obj Tgrp) H.val) (𝟙 _) desc)
    (p : StackOver.Hom (stableMapDMRealization F (s+1) β) (Base(H)))
    (hp : IsProperMorphismDMStacks (stableMapDMRealization_dm F (s+1) β) hH p)
    (E G : W → StackFiniteLocallyFreeModule (Base(H)).X)
    (hE : ∀ α z w, ((E α).pullback z).rank w = (R α).rankA)
    (hG : ∀ α z w, ((G α).pullback z).rank w = (R α).rankB)
    (ea : ∀ α, stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left (E α)) ≅
      stackFiniteLocallyFree_toEtale (R α).EA)
    (eb : ∀ α, stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left (G α)) ≅
      stackFiniteLocallyFree_toEtale (R α).EB)
    (B : Fin (s+1) → StackFiniteLocallyFreeModule (Base(H)).X)
    (hB : ∀ i z t₀, ((B i).pullback z).rank t₀ = 1)
    (eψ : ∀ i, stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left (B i)) ≅
      stableMapPsiPowerCotangentModule F (s+1) β (stableMapDMRealization_dm F (s+1) β).1
        (chosenStableMapMarkedCotangentPresentation F (s+1) β (stableMapDMRealization_dm F (s+1) β).1) i)
    (χ : ULift.{0} (Fin 1) →₀ ℤ) (hχ : χ ≠ 0) (z : Λˣ)
    (hz : (z : Λ) = algebraMap _ Λ (equivariantChowCharacterGenerator χ))
    (coeff : Λ →+* LaurentPolynomial ℂ) (hcoeff : coeff z = LaurentPolynomial.T 1) :
    let M := stableMapDMRealization F (s+1) β
    let hM := stableMapDMRealization_dm F (s+1) β
    let X := trivialEquivariantDMStack H hH 1
    let π := (trivialActionQuotientProjection Tgrp H desc hd).left
    let lift := fun d (y : rationalChowGroup M.X d) =>
      localizedHomogeneousChowClass X d (trivialEquivariantChowLift 1 H hH hd d
        (chowProperPushforward ℂ d hM hH p hp y))
    ∀ (l : List W), l.Nodup → l.toFinset = Finset.univ →
    let rankA := fun α => (R α).rankA
    let rankB := fun α => (R α).rankB
    let κ := fun α : W => Finsupp.embDomain
      (Equiv.ulift.toEmbedding : ULift.{0} (Fin 1) ↪ Fin 1) (-(α.val • χ))
    let C₀ := Function.extend κ E (fun _ => stackFiniteLocallyFree_zero _)
    let C₁ := Function.extend κ G (fun _ => stackFiniteLocallyFree_zero _)
    let s₀ := Function.extend κ rankA (fun _ => 0)
    let s₁ := Function.extend κ rankB (fun _ => 0)
    let eu := fun (list : List Idx) (B : Idx → StackFiniteLocallyFreeModule (Base(H)).X) (r : Idx → ℕ) =>
      (list.map fun i => localizedEquivariantChowCap X (characterWeightEulerFactor X
        (stackFiniteLocallyFree_pullback π (B i)) (r i)
        (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i)))).prod
    let dim := gwVirtualDimension F (s+1) β
    0 ∉ l.map κ ∧
    (∀ i x t, ((C₁ i).pullback x).rank t = s₁ i) ∧ (∀ i x t, ((C₀ i).pullback x).rank t = s₀ i) ∧
    (∀ i ∉ l.map κ, s₁ i = 0) ∧ (∀ i ∉ l.map κ, s₀ i = 0) ∧
    ∀ (list : List Idx), list.Nodup → 0 ∉ list → l.map κ ⊆ list →
    ∃ q : LocalizedEquivariantChow X,
    eu list C₀ s₀ q = eu list C₁ s₁ (lift dim (virtualFundamentalClass F (s+1) β dim)) ∧
    ∀ (hproper : dmFiniteTypeProperStacks.IsProperStack (Base(H)))
      {Z : Over (AlgSpace.ofScheme.obj S)} (π₀ : StackOver.Hom (Base(H)) (StackOver.ofAlgSpace Z))
      (hc : coarseModuliSpaceDMStack (Base(H)) hH.1 hH.2.1 hH.2.2 Z.left π₀.left),
    let Fn := schemePower F.over (s+1)
    let ev := evaluationProductMorphism F (s+1) β
    ∀ (fev : StackOver.Hom (Base(H)) (StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj Fn))),
    (∀ o, (ev.left.app ⟨op S⟩).toFunctor.obj o =
      (fev.left.app ⟨op S⟩).toFunctor.obj ((p.left.app ⟨op S⟩).toFunctor.obj o)) →
    let cmp := IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap Fn (𝟙 _)).hom
      (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Fn)
    let g := cmp.symm.toContinuousMap.comp
      (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hH π₀ hc fev).val).hom
    let Y := complexAlgebraicSpaceRealization.obj Z
    let _c := fun i => (schemePowerProjTop F.over (s+1) i).hom.comp g
    ∀ (N₁ : Fin n → W → StackFiniteLocallyFreeModule (Base(H)).X)
      (E₀ : W → StackFiniteLocallyFreeModule (schemeStack F.scheme)),
    (∀ i j x t, ((N₁ i j).pullback x).rank t = (V j).rank (genericPoint F.scheme)) →
    (∀ j x t, ((E₀ j).pullback x).rank t = (V j).rank (genericPoint F.scheme)) →
    (∀ j, (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
      (stackFiniteLocallyFree_toEtale (E₀ j)) ≅ (normalChartEtaleModule F.scheme).obj (V j).obj) →
    (∀ i j, stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left (N₁ i j)) ≅
      stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback ev.left (stackFiniteLocallyFree_pullback
        (schemeStackMap (Limits.WidePullback.π (fun _ : Fin (s+1) => F.over.hom) (u i).castSucc)) (E₀ j)))) →
    let cap := fun i => localizedEquivariantChowCap X
      (((Finset.univ : Finset W).sort (· ≤ ·)).map fun a => characterWeightEulerFactor X
        (stackFiniteLocallyFree_pullback π (N₁ i a)) ((V a).rank (genericPoint F.scheme)) (a.val • χ)).prod
    let test := fun y => bigJFixed_componentScalar Y
      (localizedTrivialActionBettiCycleClass 1 H hH hproper π₀ hc coeff y)
    let L := fun i => Finset.univ.filter fun a => σ a = i
    let f := fun i => (L i).orderEmbOfFin rfl
    let free := (Finset.univ.map u)ᶜ
    let coord := fun (a : Polynomial (CohomologyRing F)) j =>
      TensorProduct.rid ℂ Laur ((φ.coord j).lTensor Laur (TauCeti.toLaurentTensor ℂ _ a))
    let E := fun l j => TensorProduct.rid ℂ Laur ((φ.coord j).lTensor Laur
      (equivariantEulerClass F hw V * (1 ⊗ₜ[ℂ] dualVectors F φ l)))
    (∀ i, i ∉ Set.range u ↔ (L i).card = 1 ∧ d i = 0) →
    (∀ a, σ a ∈ free → k₀ (σ a) = k a) →
    (∀ a, σ a ∈ free → src₀ (σ a).castSucc = src (w a)) →
    src₀ (Fin.last s) = out →
    let U : Fin n ↪ Fin (s+1) := u.trans Fin.castSuccEmb
    ∀ (b₀ : Fn ⟶ schemePower F.over n),
    (∀ i, b₀.left ≫ WidePullback.π (fun _ : Fin n => F.over.hom) i =
      WidePullback.π (fun _ : Fin (s+1) => F.over.hom) (U i)) →
    let pr := fun i => (Over.homMk (WidePullback.π (fun _ : Fin n => F.over.hom) i)
      (WidePullback.π_arrow _ _) : schemePower F.over n ⟶ F.over)
    let freePoly := fun i => (src₀ i).map
      (ordinaryCohomologyPullback ℂ (schemePowerProjTop F.over (s+1) i).hom).toRingHom
    let map := Polynomial.mapRingHom (ordinaryCohomologyPullback ℂ g).toRingHom
    let ins := fun i j => map (Polynomial.C (ordinaryCohomologyPullback ℂ
      (complexAnalytification.map b₀).hom (ordinaryCohomologyPullback ℂ
        (complexAnalytification.map (pr i)).hom (dualVectors F φ j))))
    ∀ (t : Fin s → ℕ) (r : Fin n → ν),
    let b := Fin.snoc (α := fun _ => ℕ) t j
    let ψ := (List.ofFn fun i =>
      localizedEquivariantChernCap X (stackFiniteLocallyFree_pullback π (B i)) 1 ^ b i).prod
    let word := Function.extend U (fun i => ins i (r i)) (fun j => map (freePoly j))
    (∏ i ∈ free, if t i = k₀ i then (1 : Laur) else 0) *
      test ((List.ofFn cap).prod (ψ q)) (List.ofFn word).prod =
    ∑ v : Fin (s+1) → ν, (∏ l, E (r l) (v (u l).castSucc)) *
      (∏ i ∈ free, bigJFixed_leg δ (fun a => coord (src a)) dual D (L i).card (d i)
        (fun a => k (f i a)) (t i) (fun a => w (f i a)) (v i.castSucc)) *
      coord out (v (Fin.last s)) *
      eulerTwistedCorrelatorFixedClass F hw V (s+1) β (fun i => φ (v i)) b := by
  rcases bigJFixed_central_empty F hw V (s+1) β with ⟨x,⟨t₀⟩⟩ | ⟨empty,zero⟩
  · exact bigJFixed_central_diagonal F hw V e he φ δ src dual D w k σ d u k₀ j β out src₀ curve R
      x t₀ H hH hd p hp E G hE hG ea eb B hB eψ χ hχ z hz coeff hcoeff
  intro M hM X π lift l hl hall rankA rankB κ C₀ C₁ s₀ s₁ eu dim
  have facts := bigJFixed_central_suffix hw χ hχ H hH hd E G rankA rankB hE hG l hl hall
  refine ⟨facts.1,facts.2.1,facts.2.2.1,facts.2.2.2.1,facts.2.2.2.2.1,?_⟩
  intro list hn nz sub
  refine ⟨0,?_,?_⟩
  · unfold lift
    have hz₀ : localizedHomogeneousChowClass X dim 0 = 0 := by
      exact (localizedHomogeneousChowClass_eq X dim 0).trans
        ((congrArg (LocalizedEquivariantChow.tmul X 1) (map_zero
          (DirectSum.lof ℚ ℤ (fun i => EquivariantChowGroup X i) dim))).trans
          (LocalizedEquivariantChow.tmul_zero X 1))
    rw [empty dim (virtualFundamentalClass F (s+1) β dim)]
    exact (map_zero _).trans ((congrArg (eu list C₁ s₁)
      ((congrArg (localizedHomogeneousChowClass X dim)
        ((congrArg (trivialEquivariantChowLift 1 H hH hd dim)
          (map_zero (chowProperPushforward ℂ dim hM hH p hp))).trans (map_zero _))).trans hz₀)).trans
        (map_zero _)).symm
  intro hproper Z π₀ hc Fn ev fev heval cmp g Y c N₁ E₀ hN hr cmp₀ iso cap test L f free coord metric
    h hk hfree hout U b₀ hb pr freePoly map ins t r b ψ word
  obtain ⟨lin,hlin⟩ := bigJFixed_component_linear Y (List.ofFn word).prod
  unfold test
  simp only [zero, mul_zero, Finset.sum_const_zero, map_zero]
  rw [← hlin, map_zero, mul_zero]
end HodgeAtoms
