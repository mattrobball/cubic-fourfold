module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.positive_geometry.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_two
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_matching_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_pullback_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.divisor_cap_chow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_product_cell
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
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
local notation "Arr" => StackInGroupoids.Hom
local notation "Cell(" f "," g ")" => @Iso _ Pseudofunctor.StrongTrans.homCategory f g
open TauCeti.SheafOfModules (ringCatSheaf)
attribute [local instance] smallEtaleHasDerivedCategory
set_option quotPrecheck false
local notation "FLF[" M "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor _))) M
local notation "EtaleOf" E:max =>
  (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
    (stackFiniteLocallyFree_toEtale E)
local notation "Two[" K ", " E₁ ", " E₀ "]" =>
  ((K).IsStrictlyGE (-1) ∧ (K).IsStrictlyLE 0 ∧ FLF[(K).X (-1)] ∧ FLF[(K).X 0] ∧
    Nonempty (EtaleOf E₁ ≅ ((K).X (-1)).dual) ∧ Nonempty (EtaleOf E₀ ≅ ((K).X 0).dual))

/-- Eliminate the positive model at its actual tower and matching map. Retain
the ordered presentation of the moving bundles and the two evaluation squares. -/
theorem BigJAssembly.PositiveGeometry.elim (req : Request) {m h : ℕ}
    (incl : Fin (m+1) ↪ Fin req.s) (σ : Fin h → Fin req.s) (powers : Fin h → ℕ)
    (F₀ : SmoothProjectiveComplexVariety) {weights : Finset ℤ}
    (norm : weights → FiniteLocallyFreeSheaf F₀.scheme)
    (β₀ : IntegralSingularHomology 2 (ComplexPoint F₀.over))
    (ζ : ULift.{0} (Fin 1) →₀ ℤ)
    (J : Fin (m+1) → FppfSliceStack S₀)
    (hJ : ∀ i, IsSeparatedDMFiniteType (Base(J i)))
    (coeff : Λ →+* Laur)
    (parts : ∀ i, Arm (J i) (hJ i) (Finset.univ.filter fun j => σ j = incl i).card)
    (L₀ : Fin (m+1) → SmoothProjectiveComplexVariety)
    (g : ∀ i, Hom (Base(J i)) (schemeOverStack (L₀ i).over))
    (ar : ∀ i, (L₀ i).over ⟶ F₀.over) (A : ∀ i, P((L₀ i).over))
    (ends : ∀ j, Hom (Base(J j)) (schemeOverStack F₀.over))
    (src₀ : Fin (req.s+1) → Polynomial (CohomologyRing F₀)) (inv : ℕ)
    (result : Tower req) (arrow : Hom (Base(result.X))
      (let s := req.s;
        let D' : FppfSliceStack S₀ := ⟨(degreeStableMapProperty F₀ (s+1) β₀).fullsubcategory,
          HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} F₀ (s+1) β₀,
          HilbertGraph.homologicalDegreeComponent_isStack.{0} F₀ (s+1) β₀⟩
        let mark := fun l => (sliceStackMapToScheme (X := D') (V := F₀.over)
          (stableMapSliceMarkedEvaluation F₀ (s+1) β₀ (incl l).castSucc)).val
        let BB := fun l => Base(J l)
        let M := bigJFixedOrderedMatching BB mark ends
        M.1))
    (geom : PositiveGeometry req incl σ powers F₀ norm β₀ ζ J hJ coeff parts L₀ g ar A ends src₀ inv result arrow) :
    ∀ (need : ∀ (result : Tower req), Hom (Base(result.X))
      (let s := req.s;
        let D' : FppfSliceStack S₀ := ⟨(degreeStableMapProperty F₀ (s+1) β₀).fullsubcategory,
          HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} F₀ (s+1) β₀,
          HilbertGraph.homologicalDegreeComponent_isStack.{0} F₀ (s+1) β₀⟩
        let mark := fun l => (sliceStackMapToScheme (X := D') (V := F₀.over)
          (stableMapSliceMarkedEvaluation F₀ (s+1) β₀ (incl l).castSucc)).val
        let BB := fun l => Base(J l)
        let M := bigJFixedOrderedMatching BB mark ends
        M.1) → Prop),
    let F := F₀.over
    let slots := fun i => Finset.univ.filter fun j => σ j = i
    let ord := fun i => (slots i).orderEmbOfFin rfl
    let count := fun i => (slots (incl i)).card
    let s := req.s
    let nmark := s+1
    let embed : Fin (m+1) ↪ Fin nmark := incl.trans Fin.castSuccEmb
    let B := fun i => Base(J i)
    let cenSlice : FppfSliceStack S₀ := ⟨(degreeStableMapProperty F₀ (s+1) β₀).fullsubcategory,
      HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} F₀ (s+1) β₀,
      HilbertGraph.homologicalDegreeComponent_isStack.{0} F₀ (s+1) β₀⟩
    let realized := stableMapDMRealization F₀ (s+1) β₀
    let Fn := schemePower F₀.over (s+1)
    let ev := evaluationProductMorphism F₀ (s+1) β₀
    let mark := fun j => (sliceStackMapToScheme (X := cenSlice) (V := F₀.over)
      (stableMapSliceMarkedEvaluation F₀ (s+1) β₀ j)).val
    let hReal := stableMapDMRealization_dm F₀ (s+1) β₀
    let C := Base(cenSlice)
    let M := bigJFixedOrderedMatching B (fun i => mark (embed i)) ends
    (∀ (prodSlice : FppfSliceStack S₀) (hProd : IsDeligneMumford (Base(prodSlice)).X)
      (leftB rightB : Wts(prodSlice)) (leftRank rightRank : Idx → ℕ) (saved : List Idx)
      (projA : ∀ j, Arr (Base(prodSlice)).X (B j).X),
    let B₁ := fun i => Function.extend (parts i).s ((parts i).B (-1)) (fun _ => stackFiniteLocallyFree_zero _)
    let B₀ := fun i => Function.extend (parts i).s ((parts i).B 0) (fun _ => stackFiniteLocallyFree_zero _)
    (∀ (χ : Idx) (A : ∀ i, DerivedCategory (DifferentialStackModules (B i).X)),
      (∀ i, ∃ K : CochainComplex (DifferentialStackModules (B i).X) ℤ,
        Two[K,B₁ i χ,B₀ i χ] ∧ Nonempty (DerivedCategory.Q.obj K ≅ A i)) →
      ∀ {D : StackInGroupoids.{0}} (hD : IsDeligneMumford D) (j : Arr D (Base(prodSlice)).X)
        (gammaMap : ∀ i, Arr D (B i).X),
      (∀ i, Nonempty Cell(j.vcomp (projA i),gammaMap i)) →
      ∃ R : CochainComplex (DifferentialStackModules D) ℤ,
        Two[R,PB(j,leftB χ),PB(j,rightB χ)] ∧
        Nonempty (DerivedCategory.Q.obj R ≅ ⨁ fun i =>
          (dmStackDerivedPullback (gammaMap i) (hJ i).1 hD).obj (A i))) →
    let W := weights
    let V := norm
    ∀ (U : StableMapUniversalCurve F₀ (s+1) β₀)
      (R : ∀ α, StableMapIndexResolution U hReal.1 ((normalChartEtaleModule F₀.scheme).obj (V α).obj))
      (E₀ : W → StackFiniteLocallyFreeModule (schemeStack F₀.scheme))
      (hC : IsSeparatedDMFiniteType C) (p : Hom realized C)
      (cenE cenG : W → StackFiniteLocallyFreeModule (Base(cenSlice)).X)
      (cot : Fin (s+1) → StackFiniteLocallyFreeModule (Base(cenSlice)).X)
      (fev : StackOver.Hom (Base(cenSlice)) (schemeOverStack Fn)),
      (∃ e : realized = Base(cenSlice), p = eqToHom (congrArg StackOver.toOver e)) →
      p.left.IsFiberwiseEquiv →
      (∀ α z w, ((cenE α).pullback z).rank w = (R α).rankA) →
      (∀ α z w, ((cenG α).pullback z).rank w = (R α).rankB) →
      (∀ α, Nonempty (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left (cenE α)) ≅
        stackFiniteLocallyFree_toEtale (R α).EA)) →
      (∀ α, Nonempty (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left (cenG α)) ≅
        stackFiniteLocallyFree_toEtale (R α).EB)) →
      (∀ i z t, ((cot i).pullback z).rank t = 1) →
      (∀ i, Nonempty (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left (cot i)) ≅
        stableMapPsiPowerCotangentModule F₀ (s+1) β₀ hReal.1
          (chosenStableMapMarkedCotangentPresentation F₀ (s+1) β₀ hReal.1) i)) →
    (∀ j x t, ((E₀ j).pullback x).rank t = (V j).rank (genericPoint F₀.scheme)) →
    (∀ j, Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
      (stackFiniteLocallyFree_toEtale (E₀ j)) ≅ (normalChartEtaleModule F₀.scheme).obj (V j).obj)) →
    let normals : Fin (s+1) → W → StackFiniteLocallyFreeModule (Base(cenSlice)).X := fun i j => stackFiniteLocallyFree_pullback fev.left (stackFiniteLocallyFree_pullback
      (schemeStackMap (WidePullback.π (fun _ : Fin (s+1) => F₀.over.hom) i)) (E₀ j))
    (∀ i j z t, ((normals i j).pullback z).rank t = (V j).rank (genericPoint F₀.scheme)) →
    (∀ i j, stackFiniteLocallyFree_pullback p.left (normals i j) =
      stackFiniteLocallyFree_pullback ev.left (stackFiniteLocallyFree_pullback
        (schemeStackMap (WidePullback.π (fun _ : Fin (s+1) => F₀.over.hom) i)) (E₀ j))) →
    let cenRank := fun α => (R α).rankA
    let cenRank' := fun α => (R α).rankB
    ∀ (H : FppfSliceStack S₀) (hH : IsSeparatedDMFiniteType (Base(H)))
      (prH : dmFiniteTypeProperStacks.IsProperStack (Base(H))) (map₀ : Hom (Base(H)) M.1)
      (pK : Arr (Base(H)).X (Base(prodSlice)).X)
      (pD : Arr (Base(H)).X C.X),
    Nonempty Cell(map₀.left.vcomp M.2.1.left,pD) →
    (∀ j, Nonempty Cell(map₀.left.vcomp (M.2.2 j).left,pK.vcomp (projA j))) →
    ∀ (L W : Over S₀) (evH : Hom (Base(H)) (schemeOverStack W))
      (l : W ⟶ L) (r : W ⟶ Fn) (projections : ∀ j, L ⟶ (L₀ j).over),
    (∀ V x, (pt(evH,V).obj x).down.as ≫ r.left =
      (pt(fev,V).obj (pt(M.2.1,V).obj (pt(map₀,V).obj x))).down.as) →
    (∀ V x j, (pt(evH,V).obj x).down.as ≫ l.left ≫ (projections j).left =
      (pt(g j,V).obj (pt(M.2.2 j,V).obj (pt(map₀,V).obj x))).down.as) →
    (∀ (T : LocallyDiscrete Scheme.{0}ᵒᵖ) z j,
      (pt(fev,T).obj z).down.as ≫ WidePullback.π (fun _ : Fin (s+1) => F₀.over.hom) j =
      (pt(mark j,T).obj z).down.as) →
      ∀ (MH : Over (AlgSpace.ofScheme.obj S₀)) (πH : StackOver.Hom (Base(H)) (StackOver.ofAlgSpace MH))
        (hcH : coarseModuliSpaceDMStack (Base(H)) hH.1 hH.2.1 hH.2.2 MH.left πH.left)
        (dH : _) (hdH : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) H H
          (trivialCoherentAction (yonedaGrp.obj Tgrp) H.val) (𝟙 _) dH),
      let cmpH := IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap W (𝟙 _)).hom
        (isHomeomorph_complexAlgebraicSpaceSchemeMap_id W)
      let rH := cmpH.symm.toContinuousMap.comp
        (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hH πH hcH evH).val).hom
      let ZH := trivialEquivariantDMStack H hH 1
      ∀ (dim : ℤ) (value : rationalChowGroup (Base(H)).X dim),
      let pull := fun {X X' : Over S₀} (p : X ⟶ X') =>
        show OrdinaryCohomologyRing (ComplexPoint X') ℂ →ₐ[ℂ] OrdinaryCohomologyRing (ComplexPoint X) ℂ from
          ordinaryCohomologyPullback ℂ (complexAnalytification.map p).hom
      let insA := (Polynomial.mapRingHom (ordinaryCohomologyPullback ℂ rH).toRingHom).comp
        (Polynomial.mapRingHom (pull l).toRingHom)
      let P' := (Polynomial.mapRingHom (ordinaryCohomologyPullback ℂ rH).toRingHom).comp
        (Polynomial.mapRingHom (pull r).toRingHom)
      let H' := complexAlgebraicSpaceRealization.obj MH
      let free := fun i => (src₀ i).map
        (ordinaryCohomologyPullback ℂ (schemePowerProjTop F₀.over nmark i).hom).toRingHom
      let pol := fun i => pm(projections i) (A i)
      let w' := Function.extend embed (fun i => insA (pol i)) (fun j => P' (free j))
      ∀ scalar : LocalizedEquivariantChow ZH →+ Laur,
      (∀ c, scalar c = bigJFixed_componentScalar H'
        (localizedTrivialActionBettiCycleClass 1 H hH prH πH hcH coeff c) (List.ofFn w').prod) →
      let lines := fun j i => PB(projA j,(parts j).line i)
      let lineWeight := fun j => (parts j).weight
      let bundles := fun i => normals (embed i)
      let ranks := fun j => (norm j).rank (genericPoint F₀.scheme)
      let chars := (Finset.univ : Finset weights).sort (· ≤ ·)
      let ξ := fun j : weights => j.val • ζ
      let κ := fun α : weights => Finsupp.embDomain
        (Equiv.ulift.toEmbedding : ULift.{0} (Fin 1) ↪ Fin 1) (-(α.val • ζ))
      let list := (saved ++ chars.map κ).dedup
      0 ∉ list →
      let C₀ := Function.extend κ cenE (fun _ => stackFiniteLocallyFree_zero _)
      let C₁ := Function.extend κ cenG (fun _ => stackFiniteLocallyFree_zero _)
      let s₀ := Function.extend κ cenRank (fun _ => 0)
      let s₁ := Function.extend κ cenRank' (fun _ => 0)
      let pk := fun (B : Wts(prodSlice)) i => PB(pK,B i)
      let pd := fun (B : Wts(cenSlice)) i => PB(pD,B i)
      let unused := (Finset.univ.map incl)ᶜ
      let projH : StackInGroupoids.Hom (stackActionQuotient Tgrp ZH.stack ZH.action).X (Base(H)).X := (trivialActionQuotientProjection Tgrp H dH hdH).left
      let lineH := fun j i => localizedEquivariantChowCap (ZH)
        (characterWeightEulerFactor ZH (PB(projH,PB(pK,lines j i))) 1 (lineWeight j i))
      let ψ := fun i => localizedEquivariantChernCap (ZH) (PB(projH,PB(pD,cot i))) 1
      let node := fun i => localizedEquivariantChowCap (ZH) (chars.map fun j =>
        characterWeightEulerFactor ZH (PB(projH,PB(pD,bundles i j))) (ranks j) (ξ j)).prod
      let E := Function.extend incl node (fun _ => 1)
      let weight := fun i => Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i)
      let eu := fun (l : List Idx) (bundles : Wts(H)) (rank : Idx → ℕ) =>
        (l.map fun i => localizedEquivariantChowCap (ZH)
          (characterWeightEulerFactor ZH (PB(projH,bundles i)) (rank i) (weight i))).prod
      let W₁ := fun i => stackFiniteLocallyFree_biprod (pk leftB i) (pd C₁ i)
      let W₀ := fun i => stackFiniteLocallyFree_biprod (pk rightB i) (pd C₀ i)
      (∀ i x t, ((W₁ i).pullback x).rank t = leftRank i + s₁ i) →
      (∀ i x t, ((W₀ i).pullback x).rank t = rightRank i + s₀ i) →
      ∀ (nil : ∀ i, IsNilpotent (ψ i)) (units : Fin req.s → (Cap(ZH))ˣ) (mark : Fin h → Cap(ZH)),
      (∀ i, E (incl i) = node i) →
      (∀ i, ↑(units (incl i)) = lineH i (Fin.last (count i))) →
      (∀ i j, mark (ord (incl i) j) = lineH i j.castSucc) →
      ∀ z : rationalChowGroup (Base(H)).X dim →+ LocalizedEquivariantChow ZH,
      (∀ (l : List Idx), l.Nodup → 0 ∉ l → list ⊆ l → ∀ V,
      let y := localizedHomogeneousChowClass ZH dim (trivialEquivariantChowLift 1 H hH hdH dim V)
      eu l W₀ (rightRank+s₀) (z V) = eu l W₁ (leftRank+s₁) y) →
      let marked := (List.ofFn fun a => if σ a ∈ unused then (1 : Cap(ZH)) else mark a ^ powers a).prod
      let test₀ := ((-1 : ℂ)^inv) • (scalar.comp marked.toAddMonoidHom)
      let tower : Tower req := ⟨H,hH,dim,value,ψ,E,units,fun i _ => nil i.castSucc,z,test₀⟩
      need tower map₀) → need result arrow := by
  intro need
  have z := (PositiveGeometry_iff req incl σ powers F₀ norm β₀ ζ J hJ coeff parts L₀ g ar A ends src₀ inv result arrow).mp geom
  refine z.elim fun L z => ?_
  have z := z.2
  have z := z.2
  have z := z.2
  have z := z.2
  refine z.elim fun H z => ?_
  refine z.elim fun r z => ?_
  refine z.elim fun f z => ?_
  refine z.elim fun dm z => ?_
  refine z.elim fun pr z => ?_
  refine z.elim fun hg z => ?_
  refine z.elim fun pg z => ?_
  refine z.elim fun hρ z => ?_
  refine z.elim fun p z => ?_
  refine z.elim fun q z => ?_
  refine z.elim fun sq z => ?_
  refine z.elim fun D₀ z => ?_
  refine z.elim fun TH z => ?_
  have projections := z.2.1
  have products := z.2.2.1
  have z := z.2
  have z := z.2
  have z := z.2
  have z := z.2
  have z := z.2
  have z := z.2
  have cancel := z.1
  have z := z.2
  refine z.elim fun W₁ z => ?_
  refine z.elim fun W₀ z => ?_
  refine z.elim fun d₁ z => ?_
  refine z.elim fun d₀ z => ?_
  have seed := z.1
  have z := z.2
  have z := z.2
  have z := z.2
  have z := z.2
  have z := z.2
  have step := z.1
  have z := z.2
  refine z.elim fun top z => ?_
  refine z.elim fun proj z => ?_
  have z := z.2
  have prj := z.1
  have z := z.2
  refine z.elim fun U z => ?_
  refine z.elim fun R z => ?_
  refine z.elim fun E₀ z => ?_
  refine z.elim fun hC z => ?_
  refine z.elim fun prC z => ?_
  refine z.elim fun pc z => ?_
  refine z.elim fun hpc z => ?_
  refine z.elim fun Z z => ?_
  refine z.elim fun π z => ?_
  refine z.elim fun hc z => ?_
  refine z.elim fun desc z => ?_
  refine z.elim fun hd z => ?_
  refine z.elim fun cenE z => ?_
  refine z.elim fun cenG z => ?_
  refine z.elim fun cot z => ?_
  refine z.elim fun fev z => ?_
  have ep := z.1
  have z := z.2
  have pEff := z.1
  have z := z.2
  have rcE := z.1
  have z := z.2
  have rcG := z.1
  have z := z.2
  have ea := z.1
  have z := z.2
  have eb := z.1
  have z := z.2
  have rcot := z.1
  have z := z.2
  have cotEq := z.1
  have z := z.2
  have fmark := z.1
  have z := z.2
  have z := z.2
  have rankE := z.1
  have z := z.2
  have isoE := z.1
  have z := z.2
  have rn := z.1
  have z := z.2
  have en := z.1
  have z := z.2
  refine z.elim fun b z => ?_
  refine z.elim fun s z => ?_
  have z := z.2
  have z := z.2
  have z := z.2
  have z := z.2
  refine z.elim fun hM z => ?_
  have z := z.2
  have z := z.2
  have z := z.2
  have z := z.2
  refine z.elim fun xy z => ?_
  have sm := z.1
  have z := z.2
  refine z.elim fun hP z => ?_
  refine z.elim fun hY z => ?_
  refine z.elim fun hB z => ?_
  refine z.elim fun j z => ?_
  have hj := z.1
  have z := z.2
  refine z.elim fun reg z => ?_
  refine z.elim fun c z => ?_
  refine z.elim fun β z => ?_
  refine z.elim fun t z => ?_
  have hc₀ := z.1
  have z := z.2
  have hβ := z.1
  have z := z.2
  have ht₁ := z.1
  have z := z.2
  have ht₂ := z.1
  have z := z.2
  have prZ := z.1
  have z := z.2
  refine z.elim fun link z => ?_
  refine z.elim fun hlink z => ?_
  have elink := z.1
  have z := z.2
  have hpoints := z.1
  have z := z.2
  have left := z.1
  have z := z.2
  have right := z.1
  have z := z.2
  have z := z.2
  have z := z.2
  have z := z.2
  have z := z.2
  have z := z.2
  have z := z.2
  refine z.elim fun hL z => ?_
  refine z.elim fun hR z => ?_
  refine z.elim fun hT z => ?_
  refine z.elim fun hW z => ?_
  refine z.elim fun pf z => ?_
  refine z.elim fun qf z => ?_
  refine z.elim fun incS z => ?_
  refine z.elim fun incStack z => ?_
  refine z.elim fun test z => ?_
  have pfEq := z.1
  have z := z.2
  have qfEq := z.1
  have z := z.2
  have z := z.2
  have incL := z.1
  have z := z.2
  have incR := z.1
  have z := z.2
  have incEq := z.1
  have z := z.2
  refine z.elim fun hi z => ?_
  have z := z.2
  have z := z.2
  have z := z.2
  have testL := z.1
  have z := z.2
  have testR := z.1
  have z := z.2
  have z := z.2
  have z := z.2
  refine z.elim fun e z => ?_
  have z := z.2
  have ecell := z.1
  have z := z.2
  refine z.elim fun he z => ?_
  have cutEq := z.1
  have z := z.2
  refine z.elim fun slice z => ?_
  refine z.elim fun hH z => ?_
  refine z.elim fun prH z => ?_
  refine z.elim fun back z => ?_
  refine z.elim fun eback z => ?_
  refine z.elim fun bf z => ?_
  refine z.elim fun hb z => ?_
  have z := z.2
  have z := z.2
  have z := z.2
  have ef := z.1
  have z := z.2
  refine z.elim fun hp z => ?_
  refine z.elim fun hf z => ?_
  refine z.elim fun hd₀ z => ?_
  refine z.elim fun ρ z => ?_
  refine z.elim fun hρ₀ z => ?_
  have z := z.2
  have z := z.2
  have model := z.1
  have z := z.2
  refine z.elim fun MH z => ?_
  refine z.elim fun πH z => ?_
  refine z.elim fun hcH z => ?_
  refine z.elim fun dH z => ?_
  refine z.elim fun hdH z => ?_
  refine z.elim fun scalar z => ?_
  have scalarEq := z.1
  have z := z.2
  have z := z.2
  have miss := z.1
  have z := z.2
  have rank1 := z.1
  have z := z.2
  have rank0 := z.1
  have z := z.2
  refine z.elim fun nil z => ?_
  refine z.elim fun units z => ?_
  refine z.elim fun marks z => ?_
  have nodeEq := z.1
  have z := z.2
  have unitEq := z.1
  have z := z.2
  have markEq := z.1
  have z := z.2
  refine z.elim fun zz z => ?_
  have euEq := z.1
  have z := z.2
  have hres := z.1
  have harr := z.2
  clear z
  refine fun finish => ?_
  have tr {α : Type _} {β : α → Type _} (P : ∀ a, β a → Prop)
      {a b : α} {f : β a} {g : β b} (h : a = b) (e : HEq f g) (u : P b g) : P a f := by
    subst b
    cases eq_of_heq e
    exact u
  refine tr need hres harr ?_

  let B := fun i => Base(J i)
  let X := bigJFixedOrderedMatching (C := B (Fin.last m)) (F := baseStackL S₀)
    (fun j : Fin m => B j.castSucc) (fun _ => toBaseHomL (B (Fin.last m)))
    (fun j => toBaseHomL (B j.castSucc))
  let cenSlice : FppfSliceStack S₀ := ⟨(degreeStableMapProperty F₀ (req.s+1) β₀).fullsubcategory,
      HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} F₀ (req.s+1) β₀,
      HilbertGraph.homologicalDegreeComponent_isStack.{0} F₀ (req.s+1) β₀⟩
  let C := Base(cenSlice)
  let central := fun k => (sliceStackMapToScheme (X := cenSlice) (V := F₀.over)
      (stableMapSliceMarkedEvaluation F₀ (req.s+1) β₀ (incl k).castSucc)).val
  let M := bigJFixedOrderedMatching B central ends
  let x := StackOver.twoFibreProductFst (toBaseHomL X.1) (toBaseHomL C)
  let y := StackOver.twoFibreProductSnd (toBaseHomL X.1) (toBaseHomL C)
  let fst := StackOver.twoFibreProductFst test incStack
  let fst' := StackOver.twoFibreProductFst t j
  let projX : ∀ i, Hom X.1 (B i) :=
    Fin.lastCases (motive := fun i => Hom X.1 (B i)) X.2.1 X.2.2
  let projA := Fin.lastCases (motive := fun j => Arr (Base(H m id)).X (B j).X)
      ((f m id).left.vcomp X.2.1.left) (fun j => (f m id).left.vcomp (X.2.2 j).left)
  have projEq (i) : projA i = (f m id).left.vcomp (projX i).left := by
    induction i using Fin.lastCases with
    | last =>
      simp only [projX, Fin.lastCases_last]
      exact Fin.lastCases_last (motive := fun j => Arr (Base(H m id)).X (B j).X)
        (last := (f m id).left.vcomp X.2.1.left) (cast := fun j => (f m id).left.vcomp (X.2.2 j).left)
    | cast i =>
      simp only [projX, Fin.lastCases_castSucc]
      exact Fin.lastCases_castSucc (motive := fun j => Arr (Base(H m id)).X (B j).X)
        (last := (f m id).left.vcomp X.2.1.left) (cast := fun j => (f m id).left.vcomp (X.2.2 j).left) i
  have cellC := (bigJFixed_cap_matching_cell back e link M.2.1 fst fst' y.left
    ecell.some left.some).some
  have cellA (i) := (bigJFixed_cap_matching_cell back e link (M.2.2 i) fst fst'
    (x.left.vcomp (projX i).left) ecell.some (right i).some).some
  refine finish (H m id) (hg (Sum.inl ⟨m,id⟩)).1 (W₁ m id) (W₀ m id) (d₁ m id) (d₀ m id) L
    (Fin.lastCases (motive := fun j => Arr (Base(H m id)).X (B j).X)
      ((f m id).left.vcomp X.2.1.left) (fun j => (f m id).left.vcomp (X.2.2 j).left))
    ?prod U R E₀ hC pc cenE cenG cot fev ep pEff rcE rcG ea eb rcot cotEq rankE isoE rn en
    slice hH prH _ _ _ ?cc ?ca top.1.over _ _ _ _ proj ?ec ?ea fmark
    MH πH hcH dH hdH _ _ scalar scalarEq miss rank1 rank0 nil units marks nodeEq unitEq markEq zz
    (fun l nd nz sub v => (euEq l nd nz sub v).1)
  case prod =>
    intro χ obj reps D hD u maps cells
    let model := fun (k : ℕ) (e : Fin k → Fin m) =>
      bigJFixedOrderedMatching (C := B (Fin.last m)) (F := baseStackL S₀) (fun j => B (e j).castSucc)
        (fun _ => toBaseHomL (B (Fin.last m))) (fun j => toBaseHomL (B (e j).castSucc))
    let B₁ := fun i => Function.extend (parts i).s ((parts i).B (-1)) (fun _ => stackFiniteLocallyFree_zero _)
    let B₀ := fun i => Function.extend (parts i).s ((parts i).B 0) (fun _ => stackFiniteLocallyFree_zero _)
    refine (bigJFixed_ordered_two J (fun k e => (model k e).1) H f r
      (fun k e => (model k e).2.1) (fun k e => (model k e).2.2) p q projections
      (fun k e => cancel (Sum.inl ⟨k,e⟩)) (fun i => (hJ i).1) (hg (Sum.inl ⟨m,id⟩)).1
      B₁ B₀ W₁ W₀ ?_ (fun k e => ⟨(step k e).1,(step k e).2.1⟩) χ obj reps).2 hD u maps ?_
    · intro a
      have h := seed a
      exact ⟨h.1,h.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1⟩
    · intro i
      exact ⟨Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) u (eqToIso (projEq i).symm) ≪≫
        (cells i).some⟩
  case cc =>
    exact ⟨cellC ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) back.left
      (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (fst.left.vcomp y.left)).symm⟩
  case ca =>
    intro i
    have c' := bigJFixed_cap_product_cell back fst x (r m id) (f m id) (projX i)
      (cancel (Sum.inl ⟨m,id⟩))
    exact ⟨cellA i ≪≫ c'.some ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0})
      (back.left.vcomp ((fst.left.vcomp x.left).vcomp (r m id).left)) (eqToIso (projEq i).symm)⟩
  case ec =>
    intro V z
    have v := bigJFixed_cap_pullback_projection test incStack qf y fev _ _ _
      incEq qfEq incR testR.some V (pt(back,V).obj z)
    have h := hom_schemeStack_eq_of_iso (Bicategory.whiskerRightIso
      (B := SchPseudofunctor.{0}) cellC fev.left)
    exact v.trans (congrArg (fun k : Arr (Base(slice)).X (schemeStack (schemePower F₀.over (req.s+1)).left) =>
      ((k.app V).toFunctor.obj z).down.as) h.symm)
  case ea =>
    intro V z i
    have v := bigJFixed_cap_pullback_projection test incStack pf x top.2.2.1 _ _ _
      incEq pfEq incL testL.some V (pt(back,V).obj z)
    have h := hom_schemeStack_eq_of_iso (Bicategory.whiskerRightIso
      (B := SchPseudofunctor.{0}) (cellA i) (g i).left)
    refine (Category.assoc _ _ (proj i).left).symm.trans ?_
    refine (congrArg (fun a => a ≫ (proj i).left) v).trans ?_
    refine (prj V _ i).trans ?_
    exact congrArg (fun k : Arr (Base(slice)).X (schemeStack (L₀ i).scheme) =>
      ((k.app V).toFunctor.obj z).down.as) h.symm

end HodgeAtoms
