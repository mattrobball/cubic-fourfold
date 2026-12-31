module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.zero_geometry
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.zero_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_zero.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.actual_centre
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_tuple.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.free_input
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.corrected_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition.api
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
set_option cleanup.letToHave false
theorem BigJAssembly.ZeroGeometry_iff (req : BigJAssembly.Request)
    (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (V : W → FiniteLocallyFreeSheaf F.scheme)
    (β : IntegralSingularHomology 2 (ComplexPoint F.over))
    (src₀ : Fin (req.s+1) → Polynomial (CohomologyRing F))
    (inv : ℕ) (χ : ULift.{0} (Fin 1) →₀ ℤ) (coeff : Λ →+* Laur)
    (target : StackOver S)
    (proj : StackOver.Hom target
      (let s := req.s;
        let H : FppfSliceStack S := ⟨(degreeStableMapProperty F (s+1) β).fullsubcategory,
          HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} F (s+1) β,
          HilbertGraph.homologicalDegreeComponent_isStack.{0} F (s+1) β⟩
        Base(H)))
    (result : BigJAssembly.Tower req) (arrow : StackOver.Hom (Base(result.X)) target) :
    BigJAssembly.ZeroGeometry req F V β src₀ inv χ coeff target proj result arrow ↔
    ∃ hfree : req.free = Finset.univ,
    let s := req.s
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
    let dim := gwVirtualDimension F (s+1) β
    let vc := chowProperPushforward ℂ dim hM hH p hp (virtualFundamentalClass F (s+1) β dim)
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
    let cmp := IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap Fn (𝟙 _)).hom
      (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Fn)
    let g := cmp.symm.toContinuousMap.comp
      (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hH π₀ hc fev).val).hom
    let Y := complexAlgebraicSpaceRealization.obj Z
    let c := fun i => (schemePowerProjTop F.over (s+1) i).hom.comp g
    let word := List.ofFn fun i => (src₀ i).map (ordinaryCohomologyPullback ℂ (c i)).toRingHom
    let psi := fun i => localizedEquivariantChernCap X (stackFiniteLocallyFree_pullback π (B i)) 1
    0 ∉ l.map κ ∧
    (∀ i x t, ((C₁ i).pullback x).rank t = s₁ i) ∧ (∀ i x t, ((C₀ i).pullback x).rank t = s₀ i) ∧
    (∀ i ∉ l.map κ, s₁ i = 0) ∧ (∀ i ∉ l.map κ, s₀ i = 0) ∧
    ∃ (z : rationalChowGroup (Base(H)).X dim →+ LocalizedEquivariantChow X)
      (scalar : LocalizedEquivariantChow X →+ Laur),
      (∀ list : List Idx, list.Nodup → 0 ∉ list → l.map κ ⊆ list → ∀ y,
        eu list C₀ s₀ (z y) = eu list C₁ s₁
          (localizedHomogeneousChowClass X dim (trivialEquivariantChowLift 1 H hH hd dim y))) ∧
      (∀ y, scalar y = ((-1 : ℂ)^inv) • bigJFixed_componentScalar Y
        (localizedTrivialActionBettiCycleClass 1 H hH hproper π₀ hc coeff y) word.prod) ∧
      let tower : BigJAssembly.Tower req :=
        ⟨H,hH,dim,vc,psi,fun _ => 1,fun _ => 1,
          fun i hi => False.elim (hi (hfree.symm ▸ Finset.mem_univ i)),z,scalar⟩
      result = tower ∧
      ∃ e₀ : StackOver.Hom (Base(H)) target, HEq arrow e₀ ∧ e₀ ≫ proj = 𝟙 (Base(H)).toOver := by
  unfold BigJAssembly.ZeroGeometry
  with_reducible_and_instances exact Iff.rfl
end HodgeAtoms
