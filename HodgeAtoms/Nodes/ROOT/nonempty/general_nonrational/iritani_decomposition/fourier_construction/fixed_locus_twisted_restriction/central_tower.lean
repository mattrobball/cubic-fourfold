module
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
set_option cleanup.letToHave false in
/-- With no arms, the virtual class on the degree slice and its corrected
lift realize the tuple, even when the degree slice has no geometric point. -/
theorem BigJAssembly.centralTower (req : BigJAssembly.Request) (tup : req.T)
    (hn : req.n = 0) (hfree : req.free = Finset.univ)
    (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hw : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    {ν : Type} [Fintype ν] [DecidableEq ν] (φ : Module.Basis ν ℂ (CohomologyRing F))
    {Γ : Type} [AddCommMonoid Γ] {N m : ℕ}
    (δ : Fin N → ℕ) (src : Fin N → Polynomial (CohomologyRing F)) (dual : Fin N → ν → Laur)
    (D : ∀ m : ℕ, Γ → (Fin (m+1) → Fin N) → (Fin m → ℕ) → ℤ → Laur)
    (w : Fin m → Fin N) (k : Fin m → ℕ) (σ : Fin m → Fin req.s) (d : Fin req.s → Γ)
    (u : Fin 0 ↪ Fin req.s) (inv : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint F.over))
    (out : Polynomial (CohomologyRing F))
    (χ : ULift.{0} (Fin 1) →₀ ℤ) (hχ : χ ≠ 0)
    (coeff : Λ →+* LaurentPolynomial ℂ)
    (hcoeff : coeff (algebraMap _ Λ (equivariantChowCharacterGenerator χ)) = LaurentPolynomial.T 1) :
    let s := req.s
    let slots := fun i => Finset.univ.filter fun a => σ a = i
    let ord := fun i => (slots i).orderEmbOfFin rfl
    let src₀ := Fin.snoc (α := fun _ => Polynomial (CohomologyRing F))
      (fun i => ∑ a ∈ slots i, src (w a)) out
    let coord := fun (a : Polynomial (CohomologyRing F)) j =>
      TensorProduct.rid ℂ Laur ((φ.coord j).lTensor Laur (TauCeti.toLaurentTensor ℂ _ a))
    (∀ i, i ∉ Set.range u ↔ (slots i).card = 1 ∧ d i = 0) →
    req.k₀ = (fun i => ∑ a ∈ slots i, k a) →
    (∀ t, req.ev tup t = ((-1 : ℂ)^inv) • ∑ v : Fin (s+1) → ν,
      (∏ i ∈ (Finset.univ.map u)ᶜ, bigJFixed_leg δ (fun a => coord (src a)) dual D (slots i).card
        (d i) (fun a => k (ord i a)) (t i) (fun a => w (ord i a)) (v i.castSucc)) *
      coord out (v (Fin.last s)) * eulerTwistedCorrelatorFixedClass F hw V (s+1) β
        (fun i => φ (v i)) (Fin.snoc (α := fun _ => ℕ) t req.j)) →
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
      BigJAssembly.TupleData tup tower := by
  intro s slots ord src₀ coord free hk raw H M Fn ev mark hM
  have present := bigJFixed_central_presentation F (s+1) β V
  obtain ⟨curve,R,E₀,hH,pr,p,hp,Z,π₀,hc,desc,hd,E,G,B,fev,eq,fib,hE,hG,ea,eb,hB,eψ,
    proj,heval,hr,cmp₀,hN,eqN⟩ := present
  refine ⟨curve,R,E₀,hH,pr,p,hp,Z,π₀,hc,desc,hd,E,G,B,fev,eq,fib,hE,hG,ea,eb,hB,eψ,
    proj,heval,hr,cmp₀,hN,eqN,?_⟩
  intro X π dim vc l rankA rankB κ C₀ C₁ s₀ s₁ eu cmp g Y c word psi
  have hl : l.Nodup := Finset.sort_nodup _ _
  have hall : l.toFinset = Finset.univ := by simp [l]
  have facts := bigJFixed_central_suffix hw χ hχ H hH hd E G rankA rankB hE hG l hl hall
  refine ⟨facts.1,facts.2.1,facts.2.2.1,facts.2.2.2.1,facts.2.2.2.2.1,?_⟩
  let tm : equivariantChowTotalModule X →+ LocalizedEquivariantChow X :=
    { toFun := LocalizedEquivariantChow.tmul X 1
      map_zero' := LocalizedEquivariantChow.tmul_zero X 1
      map_add' := LocalizedEquivariantChow.tmul_add X 1 }
  let lf := DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup X j) dim
  let lift := trivialEquivariantChowLift 1 H hH hd dim
  obtain ⟨z,hz,_⟩ := bigJFixed_corrected_lift H hH hd C₁ C₀ s₁ s₀ facts.2.1 facts.2.2.1
    (l.map κ) facts.1 facts.2.2.2.1 facts.2.2.2.2.1 (tm.comp (lf.toAddMonoidHom.comp lift.toAddMonoidHom))
  have hz' (L : List Idx) (hn : L.Nodup) (nz : 0 ∉ L) (sub : l.map κ ⊆ L) (y) :
      eu L C₀ s₀ (z y) = eu L C₁ s₁ (localizedHomogeneousChowClass X dim (lift y)) :=
    (hz L hn nz sub y).trans (congrArg (eu L C₁ s₁) (localizedHomogeneousChowClass_eq X dim (lift y)).symm)
  obtain ⟨lin,hlin⟩ := bigJFixed_component_linear Y word.prod
  let cycle := localizedTrivialActionBettiCycleClass 1 H hH pr π₀ hc coeff
  let scalar := ((-1 : ℂ)^inv) • (lin.toAddMonoidHom.comp cycle)
  have hs (y) := congrArg (((-1 : ℂ)^inv) • ·) (hlin (cycle y))
  refine ⟨z,scalar,hz',hs,?_⟩
  intro tower
  apply (BigJAssembly.tupleData_iff tup tower).mpr
  rw [ite_eq_left hn]
  refine (BigJAssembly.zeroInputs_iff _ _).mpr ⟨hfree,?_⟩
  apply (BigJAssembly.centralInputs_iff req.k₀ req.j H hH (z vc) psi scalar _).mpr
  intro n t Goal consume
  obtain ⟨e,he⟩ := bigJFixed_euler_polynomial F W V
  obtain ⟨unit,hunit⟩ := isUnit_algebraMap_characterGenerator hχ
  have hcoeff' : coeff unit = LaurentPolynomial.T 1 := (congrArg coeff hunit).trans hcoeff
  have input := bigJFixed_free_input σ d u k (fun a => src (w a)) out free
  let test := fun y => bigJFixed_componentScalar Y (cycle y)
  refine consume inv F hw V e he φ δ src dual D w k σ d u β out src₀ (raw t) ?_
    Y test (fun i => Fin.elim0 i) free (fun a ha => (congrFun hk _).trans (input.1 a ha))
    input.2.1 input.2.2 g c (fun _ => rfl) ?_ (fun i => Fin.elim0 i) ?_
  · intro emp
    have hv := emp (virtualFundamentalClass F (s+1) β dim)
    have hzvc : vc = 0 := (congrArg (chowProperPushforward ℂ dim hM hH p hp) hv).trans (map_zero _)
    exact (congrArg z hzvc).trans (map_zero _)
  · intro x t₀
    have nd := hl.map (bigJFixed_central_character hw χ hχ).1
    have aux := facts.2.2.2.2.2 _ nd facts.1 (fun _ h => h) _ _ (hz' _ nd facts.1 (fun _ h => h) vc)
    have real := bigJFixed_central_realization F (s+1) β hw V curve R x t₀ H hH hd p hp E G
      hE hG (fun i => Classical.choice (ea i)) (fun i => Classical.choice (eb i))
      B hB (fun i => Classical.choice (eψ i)) (Fin.snoc (α := fun _ => ℕ) t req.j)
      χ unit hunit coeff hcoeff' l hl hall (z vc) aux.1 aux.2
    exact real.2 pr π₀ hc fev heval
  · intro y
    refine (hs y).trans ?_
    congr 3
    refine congrArg List.ofFn ?_
    funext i
    symm; apply Function.extend_apply'; rintro ⟨a,_⟩; exact Fin.elim0 a

end HodgeAtoms
