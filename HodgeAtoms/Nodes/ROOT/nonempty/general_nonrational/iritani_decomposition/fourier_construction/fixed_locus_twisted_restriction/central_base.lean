module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_endpoint
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_slot_adjoint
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
/-- Evaluate the base of the matching tower on the corrected virtual class,
with cotangent powers and the normal Euler factors at occupied flags. -/
theorem bigJFixed_central_base (F : SmoothProjectiveComplexVariety)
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
    (t : Fin s → ℕ)
    (curve : StableMapUniversalCurve F (s+1) β)
    (R : ∀ α, StableMapIndexResolution curve (stableMapDMRealization_dm F (s+1) β).1
      ((normalChartEtaleModule F.scheme).obj (V α).obj))
    (x : (stableMapDMRealization F (s+1) β).X.toSchPseudofunctor.CoGrothendieck)
    (t₀ : x.base)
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
    (χ : ULift.{0} (Fin 1) →₀ ℤ) (z : Λˣ)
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
    let A := localizedEquivariantChowCap X (l.map fun α => characterWeightEulerFactor X
      (stackFiniteLocallyFree_pullback π (E α)) (R α).rankA (α.val • χ)).prod
    let num := localizedEquivariantChowCap X (l.map fun α => characterWeightEulerFactor X
      (stackFiniteLocallyFree_pullback π (G α)) (R α).rankB (α.val • χ)).prod
    let dim := gwVirtualDimension F (s+1) β
    let b := Fin.snoc (α := fun _ => ℕ) t j
    let ψ := (List.ofFn fun i =>
      localizedEquivariantChernCap X (stackFiniteLocallyFree_pullback π (B i)) 1 ^ b i).prod
    ∀ q : LocalizedEquivariantChow X, Function.Injective A →
      A q = num (lift dim (virtualFundamentalClass F (s+1) β dim)) →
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
    ∀ (c : Fin (s+1) → C(Y,ComplexPoint F.over)),
    (∀ i, c i = (schemePowerProjTop F.over (s+1) i).hom.comp g) →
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
    ∀ (xH : Fin n → Polynomial (OrdinaryCohomologyRing Y ℂ)),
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
    ∀ r : Fin n → ν,
    let word := Function.extend U
      (fun j : Fin n => Option.elim (getElem? (List.ofFn r) j.val) (xH j) (fun i =>
        Polynomial.C (ordinaryCohomologyPullback ℂ (c (U j)) (dualVectors F φ i))))
      (fun i => (src₀ i).map (ordinaryCohomologyPullback ℂ (c i)).toRingHom)
    (∏ i ∈ free, if t i = k₀ i then (1 : Laur) else 0) *
      test ((List.ofFn cap).prod (ψ q)) (List.ofFn word).prod =
    ∑ v : Fin (s+1) → ν, (∏ l, E (r l) (v (u l).castSucc)) *
      (∏ i ∈ free, bigJFixed_leg δ (fun a => coord (src a)) dual D (L i).card (d i)
        (fun a => k (f i a)) (t i) (fun a => w (f i a)) (v i.castSucc)) *
      coord out (v (Fin.last s)) *
      eulerTwistedCorrelatorFixedClass F hw V (s+1) β (fun i => φ (v i)) b := by
  refine fun l hl hall q inj eq hproper Z π₀ hc fev heval c hcomp N₁ E₀ hN hr cmp₀ iso xH
    h hk hfree hout => ?_
  have H₁ := bigJFixed_central_realization F (s+1) β hw V curve R x t₀ H hH hd p hp E G
    hE hG ea eb B hB eψ (Fin.snoc (α := fun _ => ℕ) t j) χ z hz coeff hcoeff l hl hall q inj eq
  refine bigJFixed_central_endpoint F hw V e he φ δ src dual D w k σ d u k₀ j β out src₀
    (K := Λ) (complexAlgebraicSpaceRealization.obj Z)
    (fun y => bigJFixed_componentScalar _ (localizedTrivialActionBettiCycleClass 1 H hH hproper π₀ hc coeff y))
    _ _ _ H₁.1 xH h hk hfree hout t _ c hcomp ?_ (H₁.2 hproper π₀ hc fev heval)
  intro i
  have hM := stableMapDMRealization_dm F (s+1) β
  have prop := (stableMapDMRealization_properties.{0} F (s+1) β).2.2.2.2.2
  let Fn := schemePower F.over (s+1)
  let : IsLocallyNoetherian Fn.left := (schemePower_projective_integral F (s+1)).2.1
  let : IsSeparated Fn.hom := (schemePower_projective_integral F (s+1)).2.2.2.2.1
  let : LocallyOfFiniteType Fn.hom := (schemePower_projective_integral F (s+1)).2.2.2.1
  let : QuasiCompact Fn.hom := (schemePower_projective_integral F (s+1)).2.2.2.2.2
  have hP := schemeStackOver_dm_ft Fn
  exact bigJFixed_central_slot_adjoint H hH hproper π₀ hc coeff hd hM prop p hp F (u i).castSucc
    hP (evaluationProductMorphism F (s+1) β) (properDMStack_hom_isProper hM hP prop _) fev heval
    hw V e he χ z hz hcoeff (N₁ i) E₀ (hN i) hr cmp₀ (iso i)
end HodgeAtoms
