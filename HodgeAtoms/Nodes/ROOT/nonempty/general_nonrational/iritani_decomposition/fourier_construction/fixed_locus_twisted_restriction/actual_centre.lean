module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_unconditional
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.euler_polynomial
import HodgeAtoms.Nodes.Concepts.localized_homogeneous_chow_class.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring.api
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.cap_algebra.api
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

attribute [local instance] degreeStableMapProperty_isClosed
open QRR Opposite AlgebraicTopology.Singular
open scoped TensorProduct
local notation "Laur" => LaurentPolynomial ℂ
local notation "Idx" => (Fin 1 →₀ ℤ)
open CategoryTheory.Limits
set_option cleanup.letToHave false in
/-- The central slice and its marked bundles realize the diagonal expansion
for every extension of the finite list of moving characters. -/
theorem bigJFixed_actual_centre (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hw : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    {ν : Type} [Fintype ν] [DecidableEq ν] (φ : Module.Basis ν ℂ (CohomologyRing F))
    {Γ : Type} [AddCommMonoid Γ] {N m s n : ℕ}
    (δ : Fin N → ℕ) (src : Fin N → Polynomial (CohomologyRing F)) (dual : Fin N → ν → Laur)
    (D : ∀ m : ℕ, Γ → (Fin (m+1) → Fin N) → (Fin m → ℕ) → ℤ → Laur)
    (w : Fin m → Fin N) (k : Fin m → ℕ) (σ : Fin m → Fin s) (d : Fin s → Γ)
    (u : Fin n ↪ Fin s) (k₀ : Fin s → ℕ) (j : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint F.over))
    (out : Polynomial (CohomologyRing F))
    (src₀ : Fin (s+1) → Polynomial (CohomologyRing F))
    (χ : ULift.{0} (Fin 1) →₀ ℤ) (hχ : χ ≠ 0)
    (coeff : Λ →+* LaurentPolynomial ℂ)
    (hcoeff : coeff (algebraMap _ Λ (equivariantChowCharacterGenerator χ)) = LaurentPolynomial.T 1) :
    let H : FppfSliceStack S := ⟨(degreeStableMapProperty F (s+1) β).fullsubcategory,
      HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} F (s+1) β,
      HilbertGraph.homologicalDegreeComponent_isStack.{0} F (s+1) β⟩
    let M := stableMapDMRealization F (s+1) β
    let Fn := schemePower F.over (s+1)
    let ev := evaluationProductMorphism F (s+1) β
    let mark := fun j => (sliceStackMapToScheme (X := H) (V := F.over)
      (stableMapSliceMarkedEvaluation F (s+1) β j)).val
    let hM := stableMapDMRealization_dm F (s+1) β
    ∃ (U : StableMapUniversalCurve F (s+1) β)
      (R : ∀ α, StableMapIndexResolution U hM.1 ((normalChartEtaleModule F.scheme).obj (V α).obj))
      (E₀ : W → StackFiniteLocallyFreeModule (schemeStack F.scheme))
      (hH : IsSeparatedDMFiniteType (Base(H))) (hproper : dmFiniteTypeProperStacks.IsProperStack (Base(H)))
      (p : StackOver.Hom M (Base(H))) (hp : IsProperMorphismDMStacks hM hH p)
      (Z : Over (AlgSpace.ofScheme.obj S)) (π₀ : StackOver.Hom (Base(H)) (StackOver.ofAlgSpace Z))
      (hc : coarseModuliSpaceDMStack (Base(H)) hH.1 hH.2.1 hH.2.2 Z.left π₀.left)
      (desc : _) (hd : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) H H
        (trivialCoherentAction (yonedaGrp.obj Tgrp) H.val) (𝟙 _) desc)
      (E G : W → StackFiniteLocallyFreeModule (Base(H)).X)
      (B : Fin (s+1) → StackFiniteLocallyFreeModule (Base(H)).X)
      (fev : StackOver.Hom (Base(H)) (schemeOverStack Fn)),
      (∃ e : M = Base(H), p = eqToHom (congrArg StackOver.toOver e)) ∧
      p.left.IsFiberwiseEquiv ∧
      (∀ α z w, ((E α).pullback z).rank w = (R α).rankA) ∧
      (∀ α z w, ((G α).pullback z).rank w = (R α).rankB) ∧
      (∀ α, Nonempty (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left (E α)) ≅
        stackFiniteLocallyFree_toEtale (R α).EA)) ∧
      (∀ α, Nonempty (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left (G α)) ≅
        stackFiniteLocallyFree_toEtale (R α).EB)) ∧
      (∀ i z t, ((B i).pullback z).rank t = 1) ∧
      (∀ i, Nonempty (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left (B i)) ≅
        stableMapPsiPowerCotangentModule F (s+1) β hM.1
          (chosenStableMapMarkedCotangentPresentation F (s+1) β hM.1) i)) ∧
    (∀ (T : LocallyDiscrete Scheme.{0}ᵒᵖ) z j,
      (((fev.left.app T).toFunctor.obj z).down.as ≫ WidePullback.π (fun _ : Fin (s+1) => F.over.hom) j) =
        (((mark j).left.app T).toFunctor.obj z).down.as) ∧
    (∀ o, (ev.left.app ⟨op S⟩).toFunctor.obj o =
      (fev.left.app ⟨op S⟩).toFunctor.obj ((p.left.app ⟨op S⟩).toFunctor.obj o)) ∧
    (∀ j x t, ((E₀ j).pullback x).rank t = (V j).rank (genericPoint F.scheme)) ∧
    (∀ j, Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
      (stackFiniteLocallyFree_toEtale (E₀ j)) ≅ (normalChartEtaleModule F.scheme).obj (V j).obj)) ∧
    let normals : Fin (s+1) → W → StackFiniteLocallyFreeModule (Base(H)).X := fun i j => stackFiniteLocallyFree_pullback fev.left (stackFiniteLocallyFree_pullback
      (schemeStackMap (WidePullback.π (fun _ : Fin (s+1) => F.over.hom) i)) (E₀ j))
    (∀ i j z t, ((normals i j).pullback z).rank t = (V j).rank (genericPoint F.scheme)) ∧
    (∀ i j, stackFiniteLocallyFree_pullback p.left (normals i j) =
      stackFiniteLocallyFree_pullback ev.left (stackFiniteLocallyFree_pullback
        (schemeStackMap (WidePullback.π (fun _ : Fin (s+1) => F.over.hom) i)) (E₀ j))) ∧
    let X := trivialEquivariantDMStack ⟨(degreeStableMapProperty F (s+1) β).fullsubcategory,
      HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} F (s+1) β,
      HilbertGraph.homologicalDegreeComponent_isStack.{0} F (s+1) β⟩ hH 1
    let π := (trivialActionQuotientProjection Tgrp H desc hd).left
    let lift := fun d (y : rationalChowGroup M.X d) =>
      localizedHomogeneousChowClass X d (trivialEquivariantChowLift 1 H hH hd d
        (chowProperPushforward ℂ d hM hH p hp y))
    let l := (Finset.univ : Finset W).sort (· ≤ ·)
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
    let cmp := IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap Fn (𝟙 _)).hom
      (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Fn)
    let g := cmp.symm.toContinuousMap.comp
      (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hH π₀ hc fev).val).hom
    let Y := complexAlgebraicSpaceRealization.obj Z
    let N₁ := fun i => normals (u i).castSucc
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
  intro H M Fn ev mark hM
  have present := bigJFixed_central_presentation F (s+1) β V
  obtain ⟨curve,R,E₀,hH,pr,p,hp,Z,π₀,hc,desc,hd,E,G,B,fev,eq,fib,hE,hG,ea,eb,hB,eψ,
    proj,heval,hr,cmp₀,hN,eqN⟩ := present
  obtain ⟨e,he⟩ := bigJFixed_euler_polynomial F W V
  obtain ⟨z,hz⟩ := isUnit_algebraMap_characterGenerator hχ
  have hc' : coeff z = LaurentPolynomial.T 1 := (congrArg coeff hz).trans hcoeff
  let l := (Finset.univ : Finset W).sort (· ≤ ·)
  have hl : l.Nodup := Finset.sort_nodup _ _
  have hall : l.toFinset = Finset.univ := by simp [l]
  have facts := bigJFixed_central_unconditional F hw V e he φ δ src dual D w k σ d u k₀ j β out src₀
    curve R H hH hd p hp E G hE hG (fun i => Classical.choice (ea i)) (fun i => Classical.choice (eb i))
    B hB (fun i => Classical.choice (eψ i)) χ hχ z hz coeff hc' l hl hall
  refine ⟨curve,R,E₀,hH,pr,p,hp,Z,π₀,hc,desc,hd,E,G,B,fev,eq,fib,hE,hG,ea,eb,hB,eψ,
    proj,heval,hr,cmp₀,hN,eqN,facts.1,facts.2.1,facts.2.2.1,facts.2.2.2.1,facts.2.2.2.2.1,?_⟩
  intro list hn nz sub
  obtain ⟨q,hq,eval⟩ := facts.2.2.2.2.2 list hn nz sub
  with_reducible_and_instances refine ⟨q,hq,?_⟩
  have final := eval pr π₀ hc fev heval (fun i j => stackFiniteLocallyFree_pullback fev.left
    (stackFiniteLocallyFree_pullback (schemeStackMap (WidePullback.π
      (fun _ : Fin (s+1) => F.over.hom) (u i).castSucc)) (E₀ j))) E₀ (fun i => hN (u i).castSucc) hr
    (fun i => Classical.choice (cmp₀ i))
    (fun i j => eqToIso (congrArg stackFiniteLocallyFree_toEtale (eqN (u i).castSucc j)))

  with_reducible_and_instances exact final

end HodgeAtoms
