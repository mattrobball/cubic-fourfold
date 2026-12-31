module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.slice_tower
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.occupied_cut
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.free_input
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.actual_centre
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_tuple.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_integral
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

local notation "Open(" A "," X ";" j ")" => representableOpenImmersion
  (StackInGroupoids.toSchPseudofunctor (StackOver.X X)) (StackInGroupoids.toSchPseudofunctor (StackOver.X A)) j

local notation "comp₂" => @CategoryStruct.comp (Over (schemeStack S₀)) inferInstance _ _ _
/-- Geometry of an occupied tuple, including the ordered product, central resolution,
both diagonal cuts and the Euler and evaluation operators on the same inverse slice. -/
def BigJAssembly.PositiveGeometry (req : Request) {m h : ℕ}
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
        M.1)) : Prop :=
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
    let X := bigJFixedOrderedMatching (C := B (Fin.last m)) (F := baseStackL S₀)
      (fun j : Fin m => B j.castSucc) (fun _ => toBaseHomL (B (Fin.last m)))
      (fun j => toBaseHomL (B j.castSucc))
    let cut := fun (prodSlice : FppfSliceStack S₀) (fromProd : Hom X.1 (Base(prodSlice)))
      (toProd : Hom (Base(prodSlice)) X.1) (hX : IsSeparatedDMFiniteType X.1)
      (cyc : Σ i, rationalChowGroup X.1.X i)
      (leftB rightB : Wts(prodSlice)) (leftRank rightRank : Idx → ℕ) (saved : List Idx)
      (L : SmoothProjectiveComplexVariety) (D : ℕ) (smoothL : SmoothOfRelativeDimension D L.over.hom)
      (f : Hom X.1 (schemeOverStack L.over)) (projections : ∀ j, L.over ⟶ (L₀ j).over)
      (endpoint : L.over ⟶ schemePower F (m+1))
      (hC : IsSeparatedDMFiniteType C) (pCentral : Hom realized C)
      (hpCentral : IsProperMorphismDMStacks hReal hC pCentral) (fev : Hom C (schemeOverStack Fn))
      (normals : Fin nmark → weights → StackFiniteLocallyFreeModule C.X)
      (cot : Fin nmark → StackFiniteLocallyFreeModule C.X)
      (cenE cenG : weights → StackFiniteLocallyFreeModule C.X) (cenRank cenRank' : weights → ℕ) =>
      let centre := fun i => mark (embed i)
      let branch := ends
      let k := nmark
      let u := embed
      let a := endpoint
      let g := fev
      letI : SmoothOfRelativeDimension D L.over.hom := smoothL
      let proj : ∀ j, Hom X.1 (B j) :=
        Fin.lastCases (motive := fun j => Hom X.1 (B j)) X.2.1 X.2.2
      let r := toBaseHomL X.1
      let v := toBaseHomL C
      let P := StackOver.twoFibreProduct r v
      let x := StackOver.twoFibreProductFst r v
      let y := StackOver.twoFibreProductSnd r v
      let M := bigJFixedOrderedMatching B centre branch
      let Y := schemePower F (m+1)
      let Z₀ : SmoothProjectiveComplexVariety :=
        @SmoothProjectiveComplexVariety.mk Y.left (schemePower_projective_integral F₀ (m+1)).1 Y.hom
          (by
            have := schemePower_smoothOfRelativeDimension F₀.over (TopologicalSpace.dim F₀.over.left) (m+1)
            exact SmoothOfRelativeDimension.smooth ((m+1) * TopologicalSpace.dim F₀.over.left) _)
          (schemePower_projective_integral F₀ (m+1)).2.2.1
      letI : AlgebraicGeometry.IsIntegral Y.left := (schemePower_projective_integral F₀ (m+1)).1
      letI : IsProjective Y.hom := (schemePower_projective_integral F₀ (m+1)).2.2.1
      let B₀ := Over.mk (pullback.fst Y.hom Y.hom ≫ Y.hom)
      let Pow : ℕ → SmoothProjectiveComplexVariety := fun j =>
        @SmoothProjectiveComplexVariety.mk (schemePower F₀.over j).left
          (schemePower_projective_integral F₀ j).1 (schemePower F₀.over j).hom
          (by
            have := schemePower_smoothOfRelativeDimension F₀.over (TopologicalSpace.dim F₀.over.left) j
            exact SmoothOfRelativeDimension.smooth (j * TopologicalSpace.dim F₀.over.left) _)
          (schemePower_projective_integral F₀ j).2.2.1
      let R := Pow k
      let U := Pow (k-(m+1))
      let m₀ := (k-(m+1)) * TopologicalSpace.dim F.left
      ∃ (b : R.over ⟶ Y) (s : R.over ⟶ U.over),
      IsPullback b.left s.left Y.hom U.over.hom ∧
      SmoothOfRelativeDimension m₀ U.over.hom ∧ SmoothOfRelativeDimension m₀ b.left ∧
      (∀ i, b.left ≫ WidePullback.π (fun _ : Fin (m+1) => F.hom) i =
        WidePullback.π (fun _ : Fin k => F.hom) (u i)) ∧
      ∃ hM : IsSeparatedDMFiniteType M.1, dmFiniteTypeProperStacks.IsProperStack M.1 ∧
      IsSeparatedDMFiniteType X.1 ∧ dmFiniteTypeProperStacks.IsProperStack X.1 ∧
      dmFiniteTypeProperStacks.IsProperStack P ∧
      ∃ xy : IsTwoCartesian x.left y.left X.1.toBase C.toBase,
      SmoothAlgebraicStackOfDimension (schemeOverStack Y) (TopologicalSpace.dim Y.left) ∧
      ∃ (hP : IsSeparatedDMFiniteType P) (hY : IsSeparatedDMFiniteType (schemeOverStack Y))
        (hB₀ : IsSeparatedDMFiniteType (schemeOverStack B₀))
        (j : Hom (schemeOverStack Y) (schemeOverStack B₀)),
        j.left = schemeStackMap (pullback.diagonal Y.hom) ∧
        ∃ reg : IsStackRegularClosedImmersionOfCodimension (TopologicalSpace.dim Y.left) j.left,
      ∃ (c : Hom C (schemeOverStack Y)) (β : Hom X.1 (schemeOverStack Y))
        (t : Hom P (schemeOverStack B₀)),
        (∀ V z k, (pt(c,V).obj z).down.as ≫ WidePullback.π (fun _ : Fin (m+1) => F.hom) k =
          (pt(centre k,V).obj z).down.as) ∧
        (∀ V z k, (pt(β,V).obj z).down.as ≫ WidePullback.π (fun _ : Fin (m+1) => F.hom) k =
          (pt(branch k,V).obj (pt(proj k,V).obj z)).down.as) ∧
        (∀ V z, (pt(t,V).obj z).down.as ≫ pullback.fst Y.hom Y.hom =
          (pt(β,V).obj (pt(x,V).obj z)).down.as) ∧
        (∀ V z, (pt(t,V).obj z).down.as ≫ pullback.snd Y.hom Y.hom =
          (pt(c,V).obj (pt(y,V).obj z)).down.as) ∧
        let Z := StackOver.twoFibreProduct t j
        let π' := StackOver.twoFibreProductFst t j
        let hZ := twoFibreProduct_dmFiniteType hY hB₀ hP j t
        dmFiniteTypeProperStacks.IsProperStack Z ∧
        ∃ (link : Hom Z M.1) (hlink : IsProperMorphismDMStacks hZ hM link), link.left.IsFiberwiseEquiv ∧
          (∀ V : LocallyDiscrete Scheme.{0}ᵒᵖ,
            pt(link,V) ⋙ pt(M.2.1,V) = pt(π',V) ⋙ pt(y,V) ∧
            ∀ j, pt(link,V) ⋙ pt(M.2.2 j,V) = pt(π',V) ⋙ pt(x,V) ⋙ pt(proj j,V)) ∧
          Nonempty (@Iso (Z.X.toSchPseudofunctor ⟶ C.X.toSchPseudofunctor)
            Pseudofunctor.StrongTrans.homCategory (link.left.vcomp M.2.1.left)
            (π'.left.vcomp y.left)) ∧
          (∀ k, Nonempty (@Iso (Z.X.toSchPseudofunctor ⟶ (B k).X.toSchPseudofunctor)
            Pseudofunctor.StrongTrans.homCategory (link.left.vcomp (M.2.2 k).left)
            (π'.left.vcomp (x.left.vcomp (proj k).left)))) ∧
        (∀ V z, (pt(f,V).obj z).down.as ≫ a.left = (pt(β,V).obj z).down.as) ∧
        (∀ V z, (pt(g,V).obj z).down.as ≫ b.left = (pt(c,V).obj z).down.as) ∧
        let d := TopologicalSpace.dim Y.left
      let W := Over.mk (pullback.fst a.left b.left ≫ (a.left ≫ Z₀.over.hom))
      let T := Over.mk (pullback.fst L.over.hom R.over.hom ≫ L.over.hom)
      IsPullback (pullback.fst a.left b.left) (pullback.snd a.left b.left ≫ s.left)
        L.over.hom U.over.hom ∧
      AlgebraicGeometry.IsIntegral W.left ∧ IsProjective W.hom ∧
      SmoothOfRelativeDimension (D + m₀) W.hom ∧
      ∃ (hL : IsSeparatedDMFiniteType (schemeOverStack L.over))
        (hR : IsSeparatedDMFiniteType (schemeOverStack R.over))
        (hT : IsSeparatedDMFiniteType (schemeOverStack T))
        (hW : IsSeparatedDMFiniteType (schemeOverStack W))
        (p : Hom (schemeOverStack T) (schemeOverStack L.over))
        (q : Hom (schemeOverStack T) (schemeOverStack R.over))
        (inc : W.left ⟶ T.left) (incStack : Hom (schemeOverStack W) (schemeOverStack T))
        (test : Hom P (schemeOverStack T)),
        p.left = schemeStackMap (pullback.fst L.over.hom R.over.hom) ∧
        q.left = schemeStackMap (pullback.snd L.over.hom R.over.hom) ∧
        IsTwoCartesian p.left q.left (schemeOverStack L.over).toBase (schemeOverStack R.over).toBase ∧
        inc ≫ pullback.fst L.over.hom R.over.hom = pullback.fst a.left b.left ∧
        inc ≫ pullback.snd L.over.hom R.over.hom = pullback.snd a.left b.left ∧
        incStack.left = schemeStackMap inc ∧
        ∃ hi : IsStackRegularClosedImmersionOfCodimension d incStack.left,
        IsProperMorphismDMStacks hX hL f ∧ IsProperMorphismDMStacks hC hR g ∧
        IsProperMorphismDMStacks hP hT test ∧
        Nonempty ((test.left ≫ p.left : P.X.toSchPseudofunctor ⟶ (schemeStack L.over.left).toSchPseudofunctor) ≅
          x.left ≫ f.left) ∧
        Nonempty ((test.left ≫ q.left : P.X.toSchPseudofunctor ⟶ (schemeStack R.over.left).toSchPseudofunctor) ≅
          y.left ≫ g.left) ∧
        let Q := StackOver.twoFibreProduct test incStack
        let π := StackOver.twoFibreProductFst test incStack
        let hQ := twoFibreProduct_dmFiniteType hW hT hP incStack test
        dmFiniteTypeProperStacks.IsProperStack Q ∧
        IsProperMorphismDMStacks hQ hW (StackOver.twoFibreProductSnd test incStack) ∧
        ∃ e : Hom Q Z, e.left.IsFiberwiseEquiv ∧
          Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (e.left.vcomp π'.left) π.left) ∧
          ∃ he : IsProperMorphismDMStacks hQ hZ e,
            (∀ (k n : ℤ) (u : rationalChowGroup X.1.X k) (v : rationalChowGroup C.X n),
              bigJFixed_matchingCut hX hC hP hW hT hM x y xy incStack test d hi
                (comp₂ e link) (dmStackProperComposition _ _ _ e link he hlink) k n u v =
              bigJFixed_matchingCut hX hC hP hY hB₀ hM x y xy j t d reg link hlink k n u v) ∧
      let bproj := b
      let aQ : Hom Q M.1 := comp₂ e link
      let haQ := dmStackProperComposition _ _ _ e link he hlink
      ∃ (D : FppfSliceStack S₀),
      let H := StackOver.ofSlice D.val D.property.1 D.property.2
      ∃ (hH : IsSeparatedDMFiniteType H) (prH : dmFiniteTypeProperStacks.IsProperStack H)
        (a : Hom H Q) (_ : a.left.IsFiberwiseEquiv)
        (b : Hom Q H) (hb : IsProperMorphismDMStacks hQ hH b),
        b.left.IsFiberwiseEquiv ∧
        (∀ {Y : Scheme.{0}} (g : StackInGroupoids.Hom Q.X (schemeStack Y)),
          b.left.vcomp (a.left.vcomp g) = g) ∧
        (∀ {Z A B : StackOver S₀} (j : Hom Z Q) (v : Hom Q A) (p : Hom Z A) (g : Hom A B),
          Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (j.left.vcomp v.left) p.left) →
          Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
            ((j.left.vcomp b.left).vcomp (a.left.vcomp (v.left.vcomp g.left))) (p.left.vcomp g.left))) ∧
      let f : Hom H M.1 := comp₂ a aQ
      f.left.IsFiberwiseEquiv ∧
      ∃ (hp : IsProperMorphismDMStacks hH hM f)
        (hf : IsFlatMorphismDMStacks f.left) (hd : IsPureRelativeDimensionDMStacks f.left 0)
        (ρ : Hom M.1 H) (hρ : IsProperMorphismDMStacks hM hH ρ),
      ρ.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (ρ.left.vcomp f.left) (𝟙 (M.1.X.toSchPseudofunctor))) ∧
      (∀ (k n : ℤ) (u : rationalChowGroup X.1.X k) (v : rationalChowGroup C.X n),
      let l := k + n - d
      let V := bigJFixed_matchingCut hX hC hP hW hT hM x y xy incStack test d hi aQ haQ k n u v
      let G := refinedGysin hW hT hP incStack test d hi (k+n)
        ((bigJFixed_chow_product hX hC hP x y xy k n).exists.choose u v)
      let lift := rationalChowReindex (Int.add_zero l) (rationalChowFlatPullback hH hM f hf 0 hd l V)
      chowProperPushforward ℂ l hQ hH b hb G = lift ∧
      chowProperPushforward ℂ l hM hH ρ hρ V = lift ∧
      chowProperPushforward ℂ l hH hM f hp lift = chowProperPushforward ℂ l hQ hM aQ haQ G ∧
      ∀ {B : StackOver S₀} (hB : IsSeparatedDMFiniteType B) (j : Hom B H) (hj : Open(B,H; j.left)),
        ∃ w : Hom B Q,
          Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
            (w.left.vcomp aQ.left) (j.left.vcomp f.left)) ∧
          ∃ hw : Open(B,Q; w.left),
            openChowRestriction hB hH j hj l lift = openChowRestriction hB hQ w hw l G) ∧
      let ρcut := b
      let hcut := hb
      let back := a
      let H := D
      let map₀ := f
      let q := StackOver.twoFibreProductSnd test incStack
      let evH : StackOver.Hom (Base(H)) (schemeOverStack W) := show (Base(H)).toOver ⟶ _ from back ≫ q
      ∃ (MH : Over (AlgSpace.ofScheme.obj S₀)) (πH : StackOver.Hom (Base(H)) (StackOver.ofAlgSpace MH))
        (hcH : coarseModuliSpaceDMStack (Base(H)) hH.1 hH.2.1 hH.2.2 MH.left πH.left)
        (dH : _) (hdH : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) H H
          (trivialCoherentAction (yonedaGrp.obj Tgrp) H.val) (𝟙 _) dH),
      let cmpH := IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap W (𝟙 _)).hom
        (isHomeomorph_complexAlgebraicSpaceSchemeMap_id W)
      let rH := cmpH.symm.toContinuousMap.comp
        (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hH πH hcH evH).val).hom
      let f₀ : Hom Q X.1 := comp₂ π x
      let g₀ : Hom Q C := comp₂ π y
      let ZH := trivialEquivariantDMStack H hH 1
      let pK : StackInGroupoids.Hom (Base(H)).X (Base(prodSlice)).X :=
        back.left.vcomp (f₀.left.vcomp fromProd.left)
      let pD : StackInGroupoids.Hom (Base(H)).X C.X :=
        back.left.vcomp (g₀.left.vcomp (show Hom C C from 𝟙 C.toOver).left)
      let dimD := gwVirtualDimension F₀ nmark β₀
      let vc := chowProperPushforward ℂ dimD hReal hC pCentral hpCentral
        (virtualFundamentalClass F₀ nmark β₀ dimD)
      let dim := cyc.1 + dimD - d
      let value := chowProperPushforward ℂ dim hQ hH ρcut hcut
        (refinedGysin hW hT hP incStack test d hi (cyc.1+dimD)
          ((bigJFixed_chow_product hX hC hP x y xy cyc.1 dimD).exists.choose cyc.2 vc))
      let l : W ⟶ L.over := Over.homMk (pullback.fst endpoint.left bproj.left)
        (by change _ ≫ L.over.hom = _ ≫ endpoint.left ≫ Y.hom; rw [Over.w])
      let r : W ⟶ R.over := Over.homMk (pullback.snd endpoint.left bproj.left)
        (by change _ ≫ R.over.hom = _ ≫ endpoint.left ≫ Y.hom; rw [← Category.assoc, pullback.condition, Category.assoc, Over.w])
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
      ∃ scalar : LocalizedEquivariantChow ZH →+ Laur,
      (∀ c, scalar c = bigJFixed_componentScalar H'
        (localizedTrivialActionBettiCycleClass 1 H hH prH πH hcH coeff c) (List.ofFn w').prod) ∧
      let projA : ∀ j, StackInGroupoids.Hom (Base(prodSlice)).X (B j).X :=
        Fin.lastCases (motive := fun j => StackInGroupoids.Hom (Base(prodSlice)).X (B j).X)
          (toProd.left.vcomp X.2.1.left)
          (fun j => toProd.left.vcomp (X.2.2 j).left)
      let lines := fun j i => PB(projA j,(parts j).line i)
      let lineWeight := fun j => (parts j).weight
      let bundles := fun i => normals (embed i)
      let ranks := fun j => (norm j).rank (genericPoint F₀.scheme)
      let chars := (Finset.univ : Finset weights).sort (· ≤ ·)
      let ξ := fun j : weights => j.val • ζ
      let κ := fun α : weights => Finsupp.embDomain
        (Equiv.ulift.toEmbedding : ULift.{0} (Fin 1) ↪ Fin 1) (-(α.val • ζ))
      let list := (saved ++ chars.map κ).dedup
      list.Nodup ∧ 0 ∉ list ∧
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
      (∀ i x t, ((W₁ i).pullback x).rank t = leftRank i + s₁ i) ∧
      (∀ i x t, ((W₀ i).pullback x).rank t = rightRank i + s₀ i) ∧
      ∃ (nil : ∀ i, IsNilpotent (ψ i)) (units : Fin req.s → (Cap(ZH))ˣ) (mark : Fin h → Cap(ZH)),
      (∀ i, E (incl i) = node i) ∧
      (∀ i, ↑(units (incl i)) = lineH i (Fin.last (count i))) ∧
      (∀ i j, mark (ord (incl i) j) = lineH i j.castSucc) ∧
      ∃ z : rationalChowGroup (Base(H)).X dim →+ LocalizedEquivariantChow ZH,
      (∀ (l : List Idx), l.Nodup → 0 ∉ l → list ⊆ l → ∀ V,
      let y := localizedHomogeneousChowClass ZH dim (trivialEquivariantChowLift 1 H hH hdH dim V)
      eu l W₀ (rightRank+s₀) (z V) = eu l W₁ (leftRank+s₁) y ∧
      (eu l (pk rightB) rightRank * eu l (pd C₀) s₀) (z V) = (eu l (pk leftB) leftRank * eu l (pd C₁) s₁) y) ∧
      let marked := (List.ofFn fun a => if σ a ∈ unused then (1 : Cap(ZH)) else mark a ^ powers a).prod
      let test₀ := ((-1 : ℂ)^inv) • (scalar.comp marked.toAddMonoidHom)
      let tower : Tower req := ⟨H,hH,dim,value,ψ,E,units,fun i _ => nil i.castSucc,z,test₀⟩
      result = tower ∧ HEq arrow map₀
    let hA := fun i => (parts i).hA
    let arr := fun i => out(J i)
    let O := fun i => (parts i).O
    let U := fun i => (parts i).H
    let s₁ := fun i => (parts i).r₁
    let s₀ := fun i => (parts i).r₀
    let K := fun i => (L₀ i).over
    let B₁ := fun i => Function.extend (parts i).s ((parts i).B (-1)) (fun _ => stackFiniteLocallyFree_zero _)
    let B₀ := fun i => Function.extend (parts i).s ((parts i).B 0) (fun _ => stackFiniteLocallyFree_zero _)
    let r₁ := fun i => Function.extend (parts i).s ((parts i).rank (-1)) (fun _ => 0)
    let r₀ := fun i => Function.extend (parts i).s ((parts i).rank 0) (fun _ => 0)
    ∃ L : List Idx, L.Nodup ∧ 0 ∉ L ∧
    (∀ i, (parts i).support.map (parts i).s ⊆ L) ∧
    (∀ i j, j ∉ L → r₀ i j = 0 ∧ r₁ i j = 0) ∧
    let I := (Σ k : ℕ, Fin k → Fin m) ⊕ Fin (m+1)
    let u : ∀ k : ℕ, (Fin k → Fin m) → I := fun k e => Sum.inl ⟨k,e⟩
    let v : Fin (m+1) → I := Sum.inr
    let l := Fin.last m
    let B := fun i => Base(J i)
    let V := fun j => (⟨_,behrendFantechiVirtualClass (hJ j) (hA j) (arr j) (O j) (U j)⟩ :
      Σ d : ℤ, rationalChowGroup (B j).X d)
    let model := fun (k : ℕ) (e : Fin k → Fin m) =>
      bigJFixedOrderedMatching (C := B l) (F := baseStackL S₀) (fun j => B (e j).castSucc)
        (fun _ => toBaseHomL (B l)) (fun j => toBaseHomL (B (e j).castSucc))
    let X := fun k e => (model k e).1
    let w := fun k e => (model k e).2.2
    let c := fun k e => (model k e).2.1
    ∃ (H : ∀ k : ℕ, (Fin k → Fin m) → FppfSliceStack S₀)
      (r : ∀ k e, Hom (X k e) (Base(H k e)))
      (f : ∀ k e, Hom (Base(H k e)) (X k e)),
    let M : I → StackOver S₀ := Sum.elim (fun z => X z.1 z.2) B
    let G : I → FppfSliceStack S₀ := Sum.elim (fun z => H z.1 z.2) J
    let ρ : ∀ i, Hom (M i) (Base(G i)) :=
      Sum.rec (fun z => r z.1 z.2) (fun j => 𝟙 (B j).toOver)
    let E : ∀ i, Hom (Base(G i)) (M i) :=
      Sum.rec (fun z => f z.1 z.2) (fun j => 𝟙 (B j).toOver)
    ∃ (dm : ∀ i, IsSeparatedDMFiniteType (M i))
      (_pr : ∀ i, dmFiniteTypeProperStacks.IsProperStack (M i))
      (hg : ∀ i, IsSeparatedDMFiniteType (Base(G i)))
      (pg : ∀ i, dmFiniteTypeProperStacks.IsProperStack (Base(G i)))
      (hρ : ∀ i, IsProperMorphismDMStacks (dm i) (hg i) (ρ i))
    (p : ∀ k (e : Fin (k+1) → Fin m), StackOver.Hom (M (u (k+1) e)) (M (u k (fun i => e i.succ))))
    (q : ∀ k (e : Fin (k+1) → Fin m), StackOver.Hom (M (u (k+1) e)) (M (v (e 0).castSucc)))
    (sq : ∀ k e, IsTwoCartesian (p k e).left (q k e).left
      (M (u k (fun i => e i.succ))).toBase (M (v (e 0).castSucc)).toBase),
    let T := fun i => Σ d : ℤ, rationalChowGroup (M i).X d
    let C' := fun k e => Σ d : ℤ, rationalChowGroup (X k e).X d
    ∃ (D₀ : ∀ k e, C' k e),
    let C : ∀ i, T i := Sum.rec (fun z => D₀ z.1 z.2) V
    ∃ (TH : ∀ k e, BigJProductTheory (hJ l) (fun j => hJ (e j).castSucc) (hA l) (O l)
        (fun j => hA (e j).castSucc) (fun j => O (e j).castSucc) (s₁ l) (s₀ l)
        (fun j => s₁ (e j).castSucc) (fun j => s₀ (e j).castSucc) (dm (u k e))
        (c k e) (w k e) (D₀ k e)),
    (∀ e, IsIso (TH 0 e).seed.arrow) ∧
    (∀ k e, w (k+1) e 0 = q k e ∧
      (∀ i : Fin k, w (k+1) e i.succ = cmp(p k e,w k (fun j => e j.succ) i)) ∧
      c (k+1) e = cmp(p k e,c k (fun j => e j.succ))) ∧
      (∀ k (e : Fin (k+1) → Fin m),
        let x := u k (fun i => e i.succ)
        let y := v (e 0).castSucc
        let b := u (k+1) e
        C b = ⟨(C x).1 + (C y).1,
          (bigJFixed_chow_product (dm x) (dm y) (dm b) (p k e) (q k e) (sq k e)
            (C x).1 (C y).1).exists.choose (C x).2 (C y).2⟩) ∧
    (∀ k (e : Fin (k+1) → Fin m),
      ∃ (L : TheorySummand (TH k fun j => e j.succ).G (TH (k+1) e).G (p k e).left)
        (R : TheorySummand (O (e 0).castSucc) (TH (k+1) e).G (q k e).left),
        L.IsSum R ∧ L.IsProduct R) ∧
    (∀ i, (ρ i).left.IsFiberwiseEquiv) ∧
    (∀ k e, (f k e).left.IsFiberwiseEquiv ∧
      ∀ {Z : Scheme.{0}} (g : StackInGroupoids.Hom (X k e).X (schemeStack Z)),
        (r k e).left.vcomp ((f k e).left.vcomp g) = g) ∧
      (∀ i, ∀ {Q A D : StackOver S₀} (t : Hom Q (M i)) (v : Hom (M i) A)
        (p : Hom Q A) (g : Hom A D),
        Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (t.left.vcomp v.left) p.left) →
        Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
          ((t.left.vcomp (ρ i).left).vcomp ((E i).left.vcomp (v.left.vcomp g.left))) (p.left.vcomp g.left))) ∧
    let State := fun i => Σ L : SmoothProjectiveComplexVariety, Σ dim : ℕ,
      Σ f : StackOver.Hom (M i) (schemeOverStack L.over),
      {ev : StackOver.Hom (Base(G i)) (schemeOverStack L.over) //
        SmoothOfRelativeDimension dim L.over.hom ∧
        ∀ x, (f.left.app ⟨op S₀⟩).toFunctor.obj x =
          (ev.left.app ⟨op S₀⟩).toFunctor.obj (((ρ i).left.app ⟨op S₀⟩).toFunctor.obj x)}
    let W : ∀ i, Hom (X m id) (B i) :=
      Fin.lastCases (motive := fun i => Hom (X m id) (B i)) (c m id) (w m id)
    let pK := fun k e => (E (u (k+1) e)).left.vcomp
      ((p k e).left.vcomp (ρ (u k (fun j => e j.succ))).left)
    let pD := fun k e => (E (u (k+1) e)).left.vcomp ((q k e).left.vcomp (ρ (v (e 0).castSucc)).left)
    ∃ (W₁ W₀ : ∀ k e, Wts(H k e)) (d₁ d₀ : ∀ k : ℕ, (Fin k → Fin m) → Idx → ℕ),
      (∀ e, X 0 e = B l ∧ H 0 e = J l ∧ HEq (r 0 e) (𝟙 (B l).toOver) ∧
        HEq (f 0 e) (𝟙 (B l).toOver) ∧ HEq (c 0 e) (𝟙 (B l).toOver) ∧ HEq (C (u 0 e)) (C (v l)) ∧
        HEq (W₁ 0 e) (B₁ l) ∧ HEq (W₀ 0 e) (B₀ l) ∧ d₁ 0 e = r₁ l ∧ d₀ 0 e = r₀ l) ∧
      (∀ k e i x t, ((W₁ k e i).pullback x).rank t = d₁ k e i) ∧
      (∀ k e i x t, ((W₀ k e i).pullback x).rank t = d₀ k e i) ∧
      (∀ k e i, i ∉ L → d₁ k e i = 0) ∧ (∀ k e i, i ∉ L → d₀ k e i = 0) ∧
      (∀ k (e : Fin (k+1) → Fin m),
        let t := fun j : Fin k => e j.succ
        W₁ (k+1) e = (fun i => stackFiniteLocallyFree_biprod
          (PB(pK k e,W₁ k t i)) (PB(pD k e,B₁ (e 0).castSucc i))) ∧
        W₀ (k+1) e = (fun i => stackFiniteLocallyFree_biprod
          (PB(pK k e,W₀ k t i)) (PB(pD k e,B₀ (e 0).castSucc i))) ∧
        d₁ (k+1) e = (fun i => d₁ k t i + r₁ (e 0).castSucc i) ∧
        d₀ (k+1) e = (fun i => d₀ k t i + r₀ (e 0).castSucc i)) ∧
    ∃ (top : State (u m id)) (R : ∀ i, top.1.over ⟶ K i),
    let endpoint := schemePowerLift F (m+1) (fun i => R i ≫ ar i)
    (∃ l, SmoothOfRelativeDimension l endpoint.left) ∧
    (∀ V z i, (pt(top.2.2.1,V).obj z).down.as ≫ (R i).left =
      (pt(g i,V).obj (pt(W i,V).obj z)).down.as) ∧
    let projections := R
    let s := req.s
    let nmark := s+1
    let embed : Fin (m+1) ↪ Fin nmark := incl.trans Fin.castSuccEmb
    let saved := L
    let prodSlice := H m id
    let toProd := f m id
    let fromProd := r m id
    let cyc := D₀ m id
    let leftB := W₁ m id
    let rightB := W₀ m id
    let leftRank := d₁ m id
    let rightRank := d₀ m id
    let W := weights
    let V := norm
    let cenSlice : FppfSliceStack S₀ := ⟨(degreeStableMapProperty F₀ (s+1) β₀).fullsubcategory,
      HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} F₀ (s+1) β₀,
      HilbertGraph.homologicalDegreeComponent_isStack.{0} F₀ (s+1) β₀⟩
    let realized := stableMapDMRealization F₀ (s+1) β₀
    let Fn := schemePower F₀.over (s+1)
    let ev := evaluationProductMorphism F₀ (s+1) β₀
    let mark := fun j => (sliceStackMapToScheme (X := cenSlice) (V := F₀.over)
      (stableMapSliceMarkedEvaluation F₀ (s+1) β₀ j)).val
    let hReal := stableMapDMRealization_dm F₀ (s+1) β₀
    ∃ (U : StableMapUniversalCurve F₀ (s+1) β₀)
      (R : ∀ α, StableMapIndexResolution U hReal.1 ((normalChartEtaleModule F₀.scheme).obj (V α).obj))
      (E₀ : W → StackFiniteLocallyFreeModule (schemeStack F₀.scheme))
      (hC : IsSeparatedDMFiniteType (Base(cenSlice))) (hproper : dmFiniteTypeProperStacks.IsProperStack (Base(cenSlice)))
      (p : StackOver.Hom realized (Base(cenSlice))) (hp : IsProperMorphismDMStacks hReal hC p)
      (Z : Over (AlgSpace.ofScheme.obj S₀)) (π₀ : StackOver.Hom (Base(cenSlice)) (StackOver.ofAlgSpace Z))
      (hc : coarseModuliSpaceDMStack (Base(cenSlice)) hC.1 hC.2.1 hC.2.2 Z.left π₀.left)
      (desc : _) (hd : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) cenSlice cenSlice
        (trivialCoherentAction (yonedaGrp.obj Tgrp) cenSlice.val) (𝟙 _) desc)
      (cenE cenG : W → StackFiniteLocallyFreeModule (Base(cenSlice)).X)
      (cot : Fin (s+1) → StackFiniteLocallyFreeModule (Base(cenSlice)).X)
      (fev : StackOver.Hom (Base(cenSlice)) (schemeOverStack Fn)),
      (∃ e : realized = Base(cenSlice), p = eqToHom (congrArg StackOver.toOver e)) ∧
      p.left.IsFiberwiseEquiv ∧
      (∀ α z w, ((cenE α).pullback z).rank w = (R α).rankA) ∧
      (∀ α z w, ((cenG α).pullback z).rank w = (R α).rankB) ∧
      (∀ α, Nonempty (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left (cenE α)) ≅
        stackFiniteLocallyFree_toEtale (R α).EA)) ∧
      (∀ α, Nonempty (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left (cenG α)) ≅
        stackFiniteLocallyFree_toEtale (R α).EB)) ∧
      (∀ i z t, ((cot i).pullback z).rank t = 1) ∧
      (∀ i, Nonempty (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left (cot i)) ≅
        stableMapPsiPowerCotangentModule F₀ (s+1) β₀ hReal.1
          (chosenStableMapMarkedCotangentPresentation F₀ (s+1) β₀ hReal.1) i)) ∧
    (∀ (T : LocallyDiscrete Scheme.{0}ᵒᵖ) z j,
      (((fev.left.app T).toFunctor.obj z).down.as ≫ WidePullback.π (fun _ : Fin (s+1) => F₀.over.hom) j) =
        (((mark j).left.app T).toFunctor.obj z).down.as) ∧
    (∀ o, (ev.left.app ⟨op S₀⟩).toFunctor.obj o =
      (fev.left.app ⟨op S₀⟩).toFunctor.obj ((p.left.app ⟨op S₀⟩).toFunctor.obj o)) ∧
    (∀ j x t, ((E₀ j).pullback x).rank t = (V j).rank (genericPoint F₀.scheme)) ∧
    (∀ j, Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
      (stackFiniteLocallyFree_toEtale (E₀ j)) ≅ (normalChartEtaleModule F₀.scheme).obj (V j).obj)) ∧
    let normals : Fin (s+1) → W → StackFiniteLocallyFreeModule (Base(cenSlice)).X := fun i j => stackFiniteLocallyFree_pullback fev.left (stackFiniteLocallyFree_pullback
      (schemeStackMap (WidePullback.π (fun _ : Fin (s+1) => F₀.over.hom) i)) (E₀ j))
    (∀ i j z t, ((normals i j).pullback z).rank t = (V j).rank (genericPoint F₀.scheme)) ∧
    (∀ i j, stackFiniteLocallyFree_pullback p.left (normals i j) =
      stackFiniteLocallyFree_pullback ev.left (stackFiniteLocallyFree_pullback
        (schemeStackMap (WidePullback.π (fun _ : Fin (s+1) => F₀.over.hom) i)) (E₀ j))) ∧
    let cenRank := fun α => (R α).rankA
    let cenRank' := fun α => (R α).rankB
    let pCentral := p
    let hpCentral := hp
    cut prodSlice fromProd toProd (dm (u m id)) cyc leftB rightB leftRank rightRank saved
      top.1 top.2.1 top.2.2.2.2.1 top.2.2.1 projections endpoint hC pCentral hpCentral fev
      normals cot cenE cenG cenRank cenRank'
end HodgeAtoms
