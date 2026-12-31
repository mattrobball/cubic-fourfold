module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.positive_geometry.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.slice_tower
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.occupied_cut
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.free_input
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.actual_centre
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_tuple.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_bundles
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.divisor_cap_chow
public noncomputable section
open CategoryTheory
open scoped MonObj
open scoped Bicategory Pseudofunctor.StrongTrans
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry AlgebraicTopology
open HodgeAtoms.Stack Opposite TauCeti.AlgebraicGeometry.Spaces
open scoped TensorProduct
namespace HodgeAtoms
open QRR
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "Laur" => LaurentPolynomial ℂ
set_option quotPrecheck false
local notation "Base(" G ")" => StackOver.ofSlice (G).val (G).property.1 (G).property.2
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

local notation "Λ" => Localization (equivariantChowDenominators.{0} 1)
local notation "Cap(" X ")" => Module.End Λ (LocalizedEquivariantChow X)

local notation "Idx" => (Fin 1 →₀ ℤ)
local notation "Wts(" A ")" => Idx → StackFiniteLocallyFreeModule (Base(A)).X
local notation "PB(" π "," B ")" => stackFiniteLocallyFree_pullback π B

set_option cleanup.letToHave false

local notation "θ(" X ")" => (ordinaryCohomologyParity X).toRingEquiv.toRingHom
local notation "pt(" f "," V ")" => (Over.Hom.left f |>.app V).toFunctor

local notation "P(" X ")" => Polynomial (OrdinaryCohomologyRing (ComplexPoint X) ℂ)
local notation "pb(" p ")" => ((fun {X X' : Over (Spec (CommRingCat.of ℂ))} (f : X ⟶ X') =>
  show OrdinaryCohomologyRing (ComplexPoint X') ℂ →ₐ[ℂ] OrdinaryCohomologyRing (ComplexPoint X) ℂ from
    ordinaryCohomologyPullback ℂ (complexAnalytification.map f).hom) p)
local notation "pm(" f ")" => Polynomial.mapRingHom (pb(f)).toRingHom
local notation "Hom" => StackOver.Hom
local notation "cmp(" f "," g ")" => @CategoryStruct.comp (Over (schemeStack S₀)) inferInstance _ _ _ f g

attribute [local instance] smallEtaleHasDerivedCategory

local notation "pt₀" => (⟨schemeStack S₀, 𝟙 (schemeStack S₀).toSchPseudofunctor⟩ : StackOver S₀)
local notation "out(" F ")" => (StackOver.Hom.mk' (Base(F)).toBase (fun _ _ => rfl) :
  StackOver.Hom (Base(F)) pt₀)

open BigJAssembly AlgebraicTopology.Singular
open scoped Classical
attribute [local instance] degreeStableMapProperty_isClosed

/-- The actual arm cones and their signed integrals give a tower over
the ordered matching retaining the geometric data on the evaluation slice. The centre
uses the degree slice and the cut is taken along the occupied power. -/
theorem BigJAssembly.actualTupleGeometry (req : Request) (tup : req.T) {m h N : ℕ} (hm : req.n = m+1)
    (u : Fin (m+1) ↪ Fin req.s) (σ : Fin h → Fin req.s) (k : Fin h → ℕ)
    (F₀ : SmoothProjectiveComplexVariety) {W : Finset ℤ} (hw : 0 ∉ W)
    (V : W → FiniteLocallyFreeSheaf F₀.scheme)
    {ν : Type} [Fintype ν] [DecidableEq ν] (φ : Module.Basis ν ℂ (CohomologyRing F₀))
    (dg : ν → ℕ) (hdg : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart F₀) (dg i))
    {Γ : Type} [AddCommMonoid Γ]
    (δ : Fin N → ℕ) (src : Fin N → Polynomial (CohomologyRing F₀)) (dual : Fin N → ν → Laur)
    (D : ∀ m : ℕ, Γ → (Fin (m+1) → Fin N) → (Fin m → ℕ) → ℤ → Laur)
    (w : Fin h → Fin N) (d : Fin req.s → Γ)
    (β₀ : IntegralSingularHomology 2 (ComplexPoint F₀.over))
    (lastP : Polynomial (CohomologyRing F₀))
    (ζ : ULift.{0} (Fin 1) →₀ ℤ) (hnζ : ζ ≠ 0)
    (J : Fin (m+1) → FppfSliceStack S₀)
    (hJ : ∀ i, IsSeparatedDMFiniteType (Base(J i)))
    (prJ : ∀ i, dmFiniteTypeProperStacks.IsProperStack (Base(J i)))
    (coeff : Λ →+* Laur)
    (hcoeff : coeff (algebraMap _ Λ (equivariantChowCharacterGenerator ζ)) = LaurentPolynomial.T 1) :
    let F := F₀.over
    let s := req.s
    let slots := fun i => Finset.univ.filter fun a => σ a = i
    let ord := fun i => (slots i).orderEmbOfFin rfl
    let n := fun l => (slots (u l)).card
    let pow := fun l a => k (ord (u l) a)
    (∀ i, i ∉ Set.range u ↔ (slots i).card = 1 ∧ d i = 0) →
    req.free = (Finset.univ.map u)ᶜ →
    req.k₀ = (fun i => ∑ a ∈ slots i, k a) →
    ∀ (parts : ∀ i, BigJAssembly.Arm (J i) (hJ i) (n i))
    (M₁ : Fin (m+1) → Over (AlgSpace.ofScheme.obj S₀))
    (π₁ : ∀ i, Hom (Base(J i)) (StackOver.ofAlgSpace (M₁ i)))
    (hc₁ : ∀ i, coarseModuliSpaceDMStack (Base(J i)) (hJ i).1 (hJ i).2.1 (hJ i).2.2 (M₁ i).left (π₁ i).left)
    (L₀ : Fin (m+1) → SmoothProjectiveComplexVariety)
    (dim : Fin (m+1) → ℕ) (_sm₀ : ∀ i, SmoothOfRelativeDimension (dim i) (L₀ i).over.hom)
    (g : ∀ i, Hom (Base(J i)) (schemeOverStack (L₀ i).over))
    (a : ∀ i, (L₀ i).over ⟶ F)
    (_sm : ∀ i, ∃ l, SmoothOfRelativeDimension l (a i).left)
    (A : ∀ i, P((L₀ i).over)) (deg : Fin (m+1) → ℕ)
    (_hA₀ : ∀ i, (A i).map θ(ComplexPoint (L₀ i).over) = (-1 : ℂ)^deg i • A i)
    (tbl : Fin (m+1) → ℕ → ν → Laur)
    (endpoint : ∀ j, Hom (Base(J j)) (schemeOverStack F)),
    (∀ i V z, (pt(g i,V).obj z).down.as ≫ (a i).left = (pt(endpoint i,V).obj z).down.as) →
    let _hA := fun i => (parts i).hA
    let _arr := fun i => out(J i)
    let _O := fun i => (parts i).O
    let _U := fun i => (parts i).H
    let _s₁ := fun i => (parts i).r₁
    let _s₀ := fun i => (parts i).r₀
    let _K := fun i => (L₀ i).over
    (∀ i,
      let p := parts i
      let B₁ := J i
      let X := Base(B₁)
      let hX := hJ i
      let L := L₀ i
      let a := a i
      let P := A i
      let h := g i
      let proper := prJ i
      let M₁ := M₁ i
      let π := π₁ i
      let hπ := hc₁ i
      let k := pow i
      let m := n i
      let table := tbl i
    let ev := (IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap L.over (𝟙 _)).hom
      (isHomeomorph_complexAlgebraicSpaceSchemeMap_id L.over)).symm.toContinuousMap.comp
      (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hX π hπ h).val).hom
    let pol := fun j => (P * Polynomial.C (ordinaryCohomologyPullback ℂ
      (Point.continuousMap a) (φ j))).map (ordinaryCohomologyPullback ℂ ev).toRingHom
    let scalar := bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj M₁)
    let z := localizedTrivialActionBettiCycleClass 1 B₁ hX proper π hπ
    let d := k
    let Z := trivialEquivariantDMStack B₁ hX 1
    let k := 0 + (p.r₀ : ℤ) - p.r₁
    let ξ := behrendFantechiVirtualClass hX p.hA out(B₁) p.O p.H
    let lift := localizedHomogeneousChowClass Z k (trivialEquivariantChowLift 1 B₁ hX p.hd k ξ)
    let B := p.B
    let ρ := p.rank
    let support := p.support
    let s := p.s
    let R := p.line
    let b := p.weight
    let pull := stackFiniteLocallyFree_pullback (trivialActionQuotientProjection Tgrp B₁ p.d p.hd).left
    let eu := fun B d w => localizedEquivariantChowCap Z (characterWeightEulerFactor Z (pull B) d w)
    let wt := fun i : Idx => Finsupp.embDomain
      (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i)
    let prod := fun (L : List Idx) (B : Idx → StackFiniteLocallyFreeModule X.X) (r : Idx → ℕ) =>
      (L.map fun i => eu (B i) (r i) (wt i)).prod
    let B₀ := B 0
    let W₁ := B (-1)
    let t₀ := ρ 0
    let t₁ := ρ (-1)
    let C₀ := Function.extend s B₀ (fun _ => stackFiniteLocallyFree_zero _)
    let C₁ := Function.extend s W₁ (fun _ => stackFiniteLocallyFree_zero _)
    let d₀ := Function.extend s t₀ (fun _ => 0)
    let d₁ := Function.extend s t₁ (fun _ => 0)
    0 ∉ support.map s ∧ (∀ i ∉ support.map s, d₀ i = 0 ∧ d₁ i = 0) ∧
    ∀ (U : List Idx), U.Nodup → 0 ∉ U → support.map s ⊆ U →
    (∀ i x t, ((C₀ i).pullback x).rank t = d₀ i) ∧
    (∀ i x t, ((C₁ i).pullback x).rank t = d₁ i) ∧
    ∃ y' : LocalizedEquivariantChow Z, prod U C₀ d₀ y' = prod U C₁ d₁ lift ∧
    let f := fun j => eu (stackFiniteLocallyFree_pullback (𝟙 X.X.toSchPseudofunctor)
      (R j)) 1 (b j)
    ∀ (ψ' : Cap(Z)ˣ), ↑ψ' = f (Fin.last m) →
    ∀ (t : ℕ) (j : ν),
    let op' := (-1 : Cap(Z))^(t+1) * (↑(ψ' ^ (-(t : ℤ) - 1)) : Cap(Z)) *
      (List.ofFn fun i : Fin m => f i.castSucc ^ d i).reverse.prod
    scalar (z coeff (op' y')) (pol j) = (-1 : Laur)^(t+1) * table t j) →
    let D' : FppfSliceStack S₀ := ⟨(degreeStableMapProperty F₀ (s+1) β₀).fullsubcategory,
      HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} F₀ (s+1) β₀,
      HilbertGraph.homologicalDegreeComponent_isStack.{0} F₀ (s+1) β₀⟩
    let mark := fun l => (sliceStackMapToScheme (X := D') (V := F₀.over)
      (stableMapSliceMarkedEvaluation F₀ (s+1) β₀ (u l).castSucc)).val
    let BB := fun l => Base(J l)
    let M := bigJFixedOrderedMatching BB mark endpoint
    let coord := fun (a : Polynomial (CohomologyRing F₀)) j =>
      TensorProduct.rid ℂ Laur ((φ.coord j).lTensor Laur (TauCeti.toLaurentTensor ℂ _ a))
    let metric := fun l j => TensorProduct.rid ℂ Laur ((φ.coord j).lTensor Laur
      (equivariantEulerClass F₀ hw V * (1 ⊗ₜ[ℂ] dualVectors F₀ φ l)))
    let leg := fun i t j => bigJFixed_leg δ (fun a => coord (src a)) dual D (slots i).card (d i)
      (fun a => k (ord i a)) t (fun a => w (ord i a)) j
    let corr := fun (t : Fin s → ℕ) (v : Fin (s+1) → ν) =>
      eulerTwistedCorrelatorFixedClass F₀ hw V (s+1) β₀ (fun i => φ (v i))
        (Fin.snoc (α := fun _ => ℕ) t req.j)
    ∀ (inv : ℕ) (occ : Fin (m+1) → ℕ → ν → Laur),
    (∀ l t j, occ l t j = (-1 : Laur)^(t+1) * ∑ i, (-1 : Laur)^dg i * metric i j * tbl l t i) →
    (∀ t, req.ev tup t = ((-1 : ℂ)^inv) • ∑ v : Fin (s+1) → ν,
      (∏ l, occ l (t (u l)) (v (u l).castSucc)) *
      (∏ i ∈ (Finset.univ.map u)ᶜ, leg i (t i) (v i.castSucc)) *
      coord lastP (v (Fin.last s)) * corr t v) →
    let src₀ := Fin.snoc (α := fun _ => Polynomial (CohomologyRing F₀))
      (fun i => ∑ a ∈ slots i, src (w a)) lastP
    ∃ (tower : Tower req) (map₀ : Hom (Base(tower.X)) M.1), map₀.left.IsFiberwiseEquiv ∧ TupleInputs tower (req.ev tup) ∧
      PositiveGeometry req u σ k F₀ V β₀ ζ J hJ coeff parts L₀ g a A endpoint src₀ inv tower map₀ := by
  intro F s slots ord n pow free hfree hk parts M₁ π₁ hc₁ L₀ dim sm₀ g a sm A deg hA₀ tbl endpoint hg
    hA arr O U s₁ s₀ K hsigned D' mark BB M coord metric leg corr inv occ hocc hev src₀
  have product := bigJFixed_ordered_bundles m J hJ prJ n parts M₁ π₁ hc₁ coeff L₀ dim sm₀ g F
    a sm A deg hA₀ (fun j => φ j) pow tbl hsigned
  -- Keep each existential elimination small while retaining the dependent projections.
  refine product.elim fun listA rem0 => ?_
  refine rem0.elim fun ndA rem1 => ?_
  refine rem1.elim fun nzA rem2 => ?_
  refine rem2.elim fun subs rem3 => ?_
  refine rem3.elim fun suppA rem4 => ?_
  refine rem4.elim fun H₁ rem5 => ?_
  refine rem5.elim fun r₁ rem6 => ?_
  refine rem6.elim fun f₁ rem7 => ?_
  refine rem7.elim fun dm rem8 => ?_
  refine rem8.elim fun prM rem9 => ?_
  refine rem9.elim fun hg₁ rem10 => ?_
  refine rem10.elim fun pg rem11 => ?_
  refine rem11.elim fun hρ rem12 => ?_
  refine rem12.elim fun p₁ rem13 => ?_
  refine rem13.elim fun q₁ rem14 => ?_
  refine rem14.elim fun sq rem15 => ?_
  refine rem15.elim fun cy rem16 => ?_
  refine rem16.elim fun th rem17 => ?_
  refine rem17.elim fun seed rem18 => ?_
  refine rem18.elim fun step rem19 => ?_
  refine rem19.elim fun cycle rem20 => ?_
  refine rem20.elim fun sum rem21 => ?_
  refine rem21.elim fun eqv rem22 => ?_
  refine rem22.elim fun sch rem23 => ?_
  refine rem23.elim fun cancel rem24 => ?_
  refine rem24.elim fun Pp rem25 => ?_
  refine rem25.elim fun Pz rem26 => ?_
  refine rem26.elim fun W₁ rem27 => ?_
  refine rem27.elim fun W₀ rem28 => ?_
  refine rem28.elim fun d₁ rem29 => ?_
  refine rem29.elim fun d₂ rem30 => ?_
  refine rem30.elim fun z initial => ?_
  refine initial.elim fun seedData rem31 => ?_
  refine rem31.elim fun h₁ rem32 => ?_
  refine rem32.elim fun h₀ rem33 => ?_
  refine rem33.elim fun h₁' rem34 => ?_
  refine rem34.elim fun h₀' rem35 => ?_
  refine rem35.elim fun eqs rem36 => ?_
  refine rem36.elim fun add rem37 => ?_
  refine rem37.elim fun top rem38 => ?_
  refine rem38.elim fun R₁ rem39 => ?_
  refine rem39.elim fun smA₀ rem40 => ?_
  obtain ⟨ell,smA⟩ := smA₀
  refine rem40.elim fun hr rem41 => ?_
  refine rem41.elim fun heval rem42 => ?_
  refine rem42.elim fun y rem43 => ?_
  refine rem43.elim fun hy rem44 => ?_
  refine rem44.elim fun par' factors => ?_
  have input := bigJFixed_free_input σ d u k (fun a => src (w a)) lastP free
  have centralData := bigJFixed_actual_centre F₀ hw V φ δ src dual D w k σ d u req.k₀ req.j
    β₀ lastP src₀ ζ hnζ coeff hcoeff
  refine centralData.elim fun curve rem0 => ?_
  refine rem0.elim fun resol rem1 => ?_
  refine rem1.elim fun E₀ rem2 => ?_
  refine rem2.elim fun hD rem3 => ?_
  refine rem3.elim fun prD rem4 => ?_
  refine rem4.elim fun pD rem5 => ?_
  refine rem5.elim fun hpD rem6 => ?_
  refine rem6.elim fun ZD rem7 => ?_
  refine rem7.elim fun πD rem8 => ?_
  refine rem8.elim fun hcD rem9 => ?_
  refine rem9.elim fun desc rem10 => ?_
  refine rem10.elim fun hdD rem11 => ?_
  refine rem11.elim fun E₁ rem12 => ?_
  refine rem12.elim fun G₁ rem13 => ?_
  refine rem13.elim fun lines rem14 => ?_
  refine rem14.elim fun fev rem15 => ?_
  refine rem15.elim fun eqD rem16 => ?_
  refine rem16.elim fun fib rem17 => ?_
  refine rem17.elim fun hE rem18 => ?_
  refine rem18.elim fun hG rem19 => ?_
  refine rem19.elim fun ea rem20 => ?_
  refine rem20.elim fun eb rem21 => ?_
  refine rem21.elim fun hB' rem22 => ?_
  refine rem22.elim fun eψ rem23 => ?_
  refine rem23.elim fun proj rem24 => ?_
  refine rem24.elim fun hevalD rem25 => ?_
  refine rem25.elim fun hrD rem26 => ?_
  refine rem26.elim fun cmp₀ rem27 => ?_
  refine rem27.elim fun hN rem28 => ?_
  refine rem28.elim fun eqN rem29 => ?_
  refine rem29.elim fun nzD rem30 => ?_
  refine rem30.elim fun rk₁ rem31 => ?_
  refine rem31.elim fun rk₀ rem32 => ?_
  refine rem32.elim fun supp₁ rem33 => ?_
  refine rem33.elim fun supp₀ centre => ?_
  let embed : Fin (m+1) ↪ Fin (s+1) := u.trans Fin.castSuccEmb
  let endpoint' := schemePowerLift F (m+1) (fun i => R₁ i ≫ a i)
  let := top.2.2.2.2.1
  let := smA
  -- Compare the joint evaluation on the degree slice with all the endpoints.
  have cut := bigJFixed_occupied_cut F₀ BB hJ prJ hD prD mark endpoint embed fev
    (fun V z i => proj V z (u i).castSucc) top.1 top.2.1 ell endpoint' top.2.2.1
    (fun β hβ => heval endpoint β hg hβ)
  refine cut.elim fun b₀ rem0 => ?_
  refine rem0.elim fun s₀ rem1 => ?_
  refine rem1.elim fun pb rem2 => ?_
  refine rem2.elim fun smU rem3 => ?_
  refine rem3.elim fun smb rem4 => ?_
  refine rem4.elim fun hb₀ rem5 => ?_
  refine rem5.elim fun hM rem6 => ?_
  refine rem6.elim fun prM' rem7 => ?_
  refine rem7.elim fun hX rem8 => ?_
  refine rem8.elim fun prX rem9 => ?_
  refine rem9.elim fun prP rem10 => ?_
  refine rem10.elim fun xy rem11 => ?_
  refine rem11.elim fun smooth rem12 => ?_
  refine rem12.elim fun hP rem13 => ?_
  refine rem13.elim fun hY rem14 => ?_
  refine rem14.elim fun hB₀ rem15 => ?_
  refine rem15.elim fun diag rem16 => ?_
  refine rem16.elim fun hdiag rem17 => ?_
  refine rem17.elim fun reg rem18 => ?_
  refine rem18.elim fun cm rem19 => ?_
  refine rem19.elim fun am rem20 => ?_
  refine rem20.elim fun t rem21 => ?_
  refine rem21.elim fun hcm rem22 => ?_
  refine rem22.elim fun ham rem23 => ?_
  refine rem23.elim fun hx rem24 => ?_
  refine rem24.elim fun hy' rem25 => ?_
  refine rem25.elim fun prZ rem26 => ?_
  refine rem26.elim fun link rem27 => ?_
  refine rem27.elim fun hlink rem28 => ?_
  refine rem28.elim fun elink rem29 => ?_
  refine rem29.elim fun pts rem30 => ?_
  refine rem30.elim fun cc rem31 => ?_
  refine rem31.elim fun bc rem32 => ?_
  refine rem32.elim fun ha' rem33 => ?_
  refine rem33.elim fun hb' rem34 => ?_
  refine rem34.elim fun pull rem35 => ?_
  refine rem35.elim fun irr rem36 => ?_
  refine rem36.elim fun projW rem37 => ?_
  refine rem37.elim fun smW rem38 => ?_
  refine rem38.elim fun hL rem39 => ?_
  refine rem39.elim fun hR rem40 => ?_
  refine rem40.elim fun hT' rem41 => ?_
  refine rem41.elim fun hW rem42 => ?_
  refine rem42.elim fun px rem43 => ?_
  refine rem43.elim fun py rem44 => ?_
  refine rem44.elim fun inc' rem45 => ?_
  refine rem45.elim fun inclW rem46 => ?_
  refine rem46.elim fun test rem47 => ?_
  refine rem47.elim fun hpx rem48 => ?_
  refine rem48.elim fun hpy rem49 => ?_
  refine rem49.elim fun cart rem50 => ?_
  refine rem50.elim fun hl' rem51 => ?_
  refine rem51.elim fun hr' rem52 => ?_
  refine rem52.elim fun hι rem53 => ?_
  refine rem53.elim fun hi rem54 => ?_
  refine rem54.elim fun pf rem55 => ?_
  refine rem55.elim fun pg' rem56 => ?_
  refine rem56.elim fun ptest rem57 => ?_
  refine rem57.elim fun ep rem58 => ?_
  refine rem58.elim fun eq rem59 => ?_
  refine rem59.elim fun prQ rem60 => ?_
  refine rem60.elim fun pQ rem61 => ?_
  refine rem61.elim fun eQ rem62 => ?_
  refine rem62.elim fun ee rem63 => ?_
  refine rem63.elim fun comm rem64 => ?_
  refine rem64.elim fun he rem65 => ?_
  refine rem65.elim fun cycle' rem66 => ?_
  refine rem66.elim fun H₂ rem67 => ?_
  refine rem67.elim fun hH rem68 => ?_
  refine rem68.elim fun prH rem69 => ?_
  refine rem69.elim fun back rem70 => ?_
  refine rem70.elim fun eback rem71 => ?_
  refine rem71.elim fun ρH rem72 => ?_
  refine rem72.elim fun hρH rem73 => ?_
  refine rem73.elim fun eρ rem74 => ?_
  refine rem74.elim fun schH rem75 => ?_
  refine rem75.elim fun canH rem76 => ?_
  refine rem76.elim fun ef rem77 => ?_
  refine rem77.elim fun hp' rem78 => ?_
  refine rem78.elim fun hf' rem79 => ?_
  refine rem79.elim fun hd' rem80 => ?_
  refine rem80.elim fun rev rem81 => ?_
  refine rem81.elim fun hrev rem82 => ?_
  refine rem82.elim fun erev rem83 => ?_
  refine rem83.elim fun rinv cl => ?_
  let Pow : ℕ → SmoothProjectiveComplexVariety := fun k =>
      @SmoothProjectiveComplexVariety.mk (schemePower F₀.over k).left
        (schemePower_projective_integral F₀ k).1 (schemePower F₀.over k).hom
        (by
          have := schemePower_smoothOfRelativeDimension F₀.over (TopologicalSpace.dim F₀.over.left) k
          exact SmoothOfRelativeDimension.smooth (k * TopologicalSpace.dim F₀.over.left) _)
        (schemePower_projective_integral F₀ k).2.2.1
  let ii := fun k (e : Fin k → Fin m) =>
    (Sum.inl ⟨k,e⟩ : (Σ k, Fin k → Fin m) ⊕ Fin (m+1))
  let mm := ii m id
  let X₀ := bigJFixedOrderedMatching (C := BB (Fin.last m)) (F := baseStackL S₀)
    (fun j : Fin m => BB j.castSucc) (fun _ => toBaseHomL (BB (Fin.last m)))
    (fun j => toBaseHomL (BB j.castSucc))
  let x := StackOver.twoFibreProductFst (toBaseHomL X₀.1) (toBaseHomL (Base(D')))
  let yy := StackOver.twoFibreProductSnd (toBaseHomL X₀.1) (toBaseHomL (Base(D')))
  let Pack := fun k (e : Fin k → Fin m) =>
    let Z := H₁ k e
    let hZ := hg₁ (ii k e)
    Σ Y : Over (AlgSpace.ofScheme.obj S₀),
    Σ π : Hom (Base(Z)) (StackOver.ofAlgSpace Y),
    Σ δ : (stackActionQuotientSlicePresentation Tgrp Z
        ((trivialCoherentAction (yonedaGrp.obj Tgrp) Z.val).restrictGroup
          (yonedaGrp.map (𝟙 Tgrp)))).1 ⟶ Z.val,
      PLift (coarseModuliSpaceDMStack (Base(Z)) hZ.1 hZ.2.1 hZ.2.2 Y.left π.left ∧
        IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) Z Z
          (trivialCoherentAction (yonedaGrp.obj Tgrp) Z.val) (𝟙 _) δ)
  let pk : Pack m id := Nat.casesOn (motive := fun k => ∀ e, Pack k e)
    m Pz (fun k e => Pp (k+1) e) id
  let m₀ := (s+1-(m+1)) * TopologicalSpace.dim F.left
  let vW := Over.mk (pullback.fst endpoint'.left b₀.left ≫ (endpoint'.left ≫ (Pow (m+1)).over.hom))
  let : SmoothOfRelativeDimension m₀ (Pow (s+1-(m+1))).over.hom := smU
  let : AlgebraicGeometry.IsIntegral vW.left := irr
  let : IsProjective vW.hom := projW
  let : SmoothOfRelativeDimension (top.2.1 + m₀) vW.hom := smW
  let : LocallyOfFiniteType vW.hom := inferInstance
  let : IsLocallyNoetherian vW.left := LocallyOfFiniteType.isLocallyNoetherian vW.hom
  let : LocallyOfFiniteType (vW.left ↘ S₀) := inferInstanceAs (LocallyOfFiniteType vW.hom)
  have presentation := sliceTower (ιB := ↥W) req tup hm u σ dg F₀ φ hdg top.1
    (Pow (s+1-(m+1))) (Pow (s+1)) top.2.1 m₀ endpoint' b₀ s₀ pb
    inc' hl' hr' hL hR hT' hW px hpx py hpy cart inclW hι hi
    D' hD prD hX hP x yy xy top.2.2.1 pf fev pg' test ptest (Classical.choice ep)
    (Classical.choice eq) pQ coeff prQ H₂ hH prH ρH hρH back schH canH prX
    (H₁ m id) (hg₁ mm) (pg mm) pk.2.1 pk.2.2.2.down.1 pk.2.2.2.down.2 (r₁ m id)
    (hρ mm) top.2.2.2.1 top.2.2.2.2.2 πD hcD hdD
  refine presentation.elim fun MH rp => ?_
  refine rp.elim fun πH rp => ?_
  refine rp.elim fun hcH rp => ?_
  refine rp.elim fun δH rp => ?_
  refine rp.elim fun hdH build => ?_
  -- The two Euler equations must use the same list of nonzero weights.
  let chars := (Finset.univ : Finset W).sort (· ≤ ·)
  let κ := fun α : W => Finsupp.embDomain
    (Equiv.ulift.toEmbedding : ULift.{0} (Fin 1) ↪ Fin 1) (-(α.val • ζ))
  let lst := (listA ++ chars.map κ).dedup
  have nd := List.nodup_dedup (listA ++ chars.map κ)
  have nz : 0 ∉ lst := fun h => (List.mem_append.mp (List.mem_dedup.mp h)).elim nzA nzD
  have subA : listA ⊆ lst := fun _ h => List.mem_dedup.mpr (List.mem_append.mpr (.inl h))
  have subD : chars.map κ ⊆ lst := fun _ h => List.mem_dedup.mpr (List.mem_append.mpr (.inr h))
  refine (centre lst nd nz subD).elim fun cen cc' => ?_
  have right := cc'.2 free (fun a ha => (congrFun hk _).trans (input.1 a ha)) input.2.1 input.2.2 b₀ hb₀
  let C₀ := Function.extend κ E₁ (fun _ => stackFiniteLocallyFree_zero _)
  let C₁ := Function.extend κ G₁ (fun _ => stackFiniteLocallyFree_zero _)
  let t₀ := Function.extend κ (fun a => (resol a).rankA) (fun _ => 0)
  let t₁ := Function.extend κ (fun a => (resol a).rankB) (fun _ => 0)
  let dimD := gwVirtualDimension F₀ (s+1) β₀
  let vc := chowProperPushforward ℂ dimD (stableMapDMRealization_dm F₀ (s+1) β₀) hD pD hpD
    (virtualFundamentalClass F₀ (s+1) β₀ dimD)
  let cw := cy m id
  let raw := z m id cw.1 (chowProperPushforward ℂ cw.1 (dm mm) (hg₁ mm) (r₁ m id) (hρ mm) cw.2)
  let B := fun i => pm(R₁ i) (A i)
  let freePoly := fun i => (src₀ i).map
    (ordinaryCohomologyPullback ℂ (schemePowerProjTop F₀.over (s+1) i).hom).toRingHom
  have combined := build (W₁ m id) (W₀ m id) C₁ C₀ (d₁ m id) (d₂ m id) t₁ t₀
    (h₁ m id) (h₀ m id) rk₁ rk₀ lst nz nd (fun i h => h₁' m id i (h ∘ @subA i))
    (fun i h => h₀' m id i (h ∘ @subA i)) (fun i h => supp₁ i (h ∘ @subD i))
    (fun i h => supp₀ i (h ∘ @subD i)) cw ⟨dimD,vc⟩ raw cen (eqs m id lst nd nz subA) cc'.1
    deg (fun i => TopCat.of (ComplexPoint (K i))) (fun i => Point.continuousMap (a i))
    A B freePoly hA₀ par'
  refine combined.elim fun scalar hu => ?_
  let projA : ∀ j, StackInGroupoids.Hom (Base(H₁ m id)).X (BB j).X :=
    Fin.lastCases (motive := fun j => StackInGroupoids.Hom (Base(H₁ m id)).X (BB j).X)
      ((f₁ m id).left.vcomp X₀.2.1.left)
      (fun j => (f₁ m id).left.vcomp (X₀.2.2 j).left)
  let armLines := fun j i => stackFiniteLocallyFree_pullback (projA j) ((parts j).line i)
  let normals : Fin (s+1) → W → StackFiniteLocallyFreeModule (Base(D')).X := fun i j => stackFiniteLocallyFree_pullback fev.left
    (stackFiniteLocallyFree_pullback
      (schemeStackMap (WidePullback.π (fun _ : Fin (s+1) => F.hom) i)) (E₀ j))
  let bundles := fun i => normals (u i).castSucc
  have oper := hu.2 armLines (fun j => (parts j).weight) (fun j => (parts j).last)
    (fun j i => stackFiniteLocallyFree_pullback_rank _ _ _ ((parts j).one i))
    bundles (fun j => (V j).rank (genericPoint F₀.scheme)) (fun i => hN (u i).castSucc)
    lines hB' chars (fun j => j.val • ζ) hfree
  refine oper.2.2.elim fun nil rest => ?_
  refine rest.elim fun units rest => ?_
  refine rest.elim fun marked rest => ?_
  refine (rest.2.2.2 y hy).elim fun liftZ restZ => ?_
  let Z := trivialEquivariantDMStack D' hD 1
  let πD' :=
    (trivialActionQuotientProjection Tgrp D' desc hdD).left
  let cap := fun i => localizedEquivariantChowCap Z
    (chars.map fun a => characterWeightEulerFactor Z
      (stackFiniteLocallyFree_pullback πD' (bundles i a)) ((V a).rank (genericPoint F₀.scheme)) (a.val • ζ)).prod
  let πexplicit : StackInGroupoids.Hom (stackActionQuotient Tgrp Z.stack Z.action).X (Base(D')).X :=
    (trivialActionQuotientProjection Tgrp D' desc hdD).left
  let cap' := fun i => localizedEquivariantChowCap Z
    (chars.map fun j => characterWeightEulerFactor Z
      (stackFiniteLocallyFree_pullback πexplicit (bundles i j)) ((V j).rank (genericPoint F₀.scheme)) (j.val • ζ)).prod
  let cot' := fun i => localizedEquivariantChernCap Z (stackFiniteLocallyFree_pullback πexplicit (lines i)) 1
  let cot := fun i => localizedEquivariantChernCap Z (stackFiniteLocallyFree_pullback πD' (lines i)) 1
  have hcap : cap' = cap := by
    funext i
    apply congrArg (localizedEquivariantChowCap Z)
    apply congrArg List.prod
    refine congrArg (fun f => chars.map f) ?_
    funext j
    rfl
  have hcot : cot' = cot := by
    funext i
    rfl
  let Fn := schemePower F (s+1)
  let cmpD := IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap Fn (𝟙 _)).hom
    (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Fn)
  let gg := cmpD.symm.toContinuousMap.comp
    (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hD πD hcD fev).val).hom
  let pr := fun i => (Over.homMk (WidePullback.π (fun _ : Fin (m+1) => F.hom) i)
    (WidePullback.π_arrow _ _) : schemePower F (m+1) ⟶ F)
  let map := Polynomial.mapRingHom (ordinaryCohomologyPullback ℂ gg).toRingHom
  let ins := fun i j => map (Polynomial.C (ordinaryCohomologyPullback ℂ
    (complexAnalytification.map b₀).hom (ordinaryCohomologyPullback ℂ
      (complexAnalytification.map (pr i)).hom (dualVectors F₀ φ j))))
  let value := fun (t : Fin s → ℕ) (r : Fin (m+1) → ν) =>
    let b := Fin.snoc (α := fun _ => ℕ) t req.j
    let ψ := (List.ofFn fun i =>
      localizedEquivariantChernCap Z (stackFiniteLocallyFree_pullback πD' (lines i)) 1 ^ b i).prod
    let word := Function.extend embed (fun i => ins i (r i)) (fun j => map (freePoly j))
    bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj ZD)
      (localizedTrivialActionBettiCycleClass 1 D' hD prD πD hcD coeff
        ((List.ofFn cap).prod (ψ cen))) (List.ofFn word).prod
  -- Insert the signed factors and the central expansion into the very same tower.
  have finish₀ := restZ.2 k inv metric (fun t l => tbl l (t (u l))) (fun t l => occ l (t (u l)))
    leg (coord lastP) corr (fun t l => hocc l (t (u l))) value
  have finish := finish₀ (by with_reducible_and_instances exact right) (by with_reducible_and_instances exact hev)
  have ans := finish (fun t => by
    refine (factors (fun i => t (u i))).elim fun func spec => ?_
    refine ⟨func,spec.1,spec.2.1,spec.2.2.1,spec.2.2.2,?_⟩
    intro e
    have opEq : ((List.ofFn cap').prod * (List.ofFn fun i =>
        cot' i ^ (Fin.snoc (α := fun _ => ℕ) t req.j i)).prod) cen =
        (List.ofFn cap).prod ((List.ofFn fun i =>
        cot i ^ (Fin.snoc (α := fun _ => ℕ) t req.j i)).prod cen) := by
      rw [hcap,hcot,mul_apply_eq_comp]
    with_reducible_and_instances refine congrArg₂ (fun y w => bigJFixed_componentScalar
      (complexAlgebraicSpaceRealization.obj ZD)
      (localizedTrivialActionBettiCycleClass 1 D' hD prD πD hcD coeff y) w) opEq ?_
    apply congrArg List.prod
    apply congrArg List.ofFn
    refine congrArg₂ (Function.extend embed) ?_ ?_
    · funext i
      rfl
    · funext i
      rfl)
  refine ⟨⟨H₂,hH,_,_,_,_,_,_,_,_⟩,_,ef,ans,?_⟩
  refine (PositiveGeometry_iff req u σ k F₀ V β₀ ζ J hJ coeff parts L₀ g a A endpoint src₀ inv _ _).mpr ?_
  -- The product projections, the centre and the diagonal are the original choices.
  refine ⟨listA,ndA,nzA,subs,suppA,H₁,r₁,f₁,dm,prM,hg₁,pg,hρ,p₁,q₁,sq,cy,th,seed,step,
    cycle,sum,eqv,sch,cancel,?_⟩
  refine ⟨W₁,W₀,d₁,d₂,seedData,h₁,h₀,h₁',h₀',add,top,R₁,⟨ell,smA⟩,hr,?_⟩
  refine ⟨curve,resol,E₀,hD,prD,pD,hpD,ZD,πD,hcD,desc,hdD,E₁,G₁,lines,fev,eqD,fib,hE,hG,
    ea,eb,hB',eψ,proj,hevalD,hrD,cmp₀,hN,eqN,?_⟩
  refine ⟨b₀,s₀,pb,smU,smb,hb₀,hM,prM',hX,prX,prP,xy,smooth,hP,hY,hB₀,diag,hdiag,reg,
    cm,am,t,hcm,ham,hx,hy',prZ,link,hlink,elink,pts,cc,bc,ha',hb',?_⟩
  refine ⟨pull,irr,projW,smW,hL,hR,hT',hW,px,py,inc',inclW,test,hpx,hpy,cart,hl',hr',
    hι,hi,pf,pg',ptest,ep,eq,prQ,pQ,eQ,ee,comm,he,cycle',?_⟩
  refine ⟨H₂,hH,prH,back,eback,ρH,hρH,eρ,schH,canH,ef,hp',hf',hd',rev,hrev,erev,rinv,cl,?_⟩
  refine ⟨MH,πH,hcH,δH,hdH,scalar,hu.1,nd,nz,oper.1,oper.2.1,nil,units,marked,
    rest.1,rest.2.1,rest.2.2.1,liftZ,restZ.1,rfl,HEq.rfl⟩
end HodgeAtoms
