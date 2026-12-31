module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.positive_geometry.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.centre_cone
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.positive_model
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

/-- The top cycle comes from the ordered sequence of exterior products,
including the seed at the last arm and every projection equation. -/
structure BigJAssembly.ArmCycles {m : ℕ} (B : Fin (m+1) → StackOver S₀)
    (V : ∀ j, Σ d : ℤ, rationalChowGroup (B j).X d)
    (cyc : Σ d : ℤ, rationalChowGroup
      (bigJFixedOrderedMatching (C := B (Fin.last m)) (F := baseStackL S₀)
        (fun j : Fin m => B j.castSucc) (fun _ => toBaseHomL (B (Fin.last m)))
        (fun j => toBaseHomL (B j.castSucc))).1.X d) : Prop where
  out :
    let I := (Σ k : ℕ, Fin k → Fin m) ⊕ Fin (m+1)
    let u : ∀ k : ℕ, (Fin k → Fin m) → I := fun k e => Sum.inl ⟨k,e⟩
    let v : Fin (m+1) → I := Sum.inr
    let l := Fin.last m
    let model := fun (k : ℕ) (e : Fin k → Fin m) =>
      bigJFixedOrderedMatching (C := B l) (F := baseStackL S₀) (fun j => B (e j).castSucc)
        (fun _ => toBaseHomL (B l)) (fun j => toBaseHomL (B (e j).castSucc))
    let X := fun k e => (model k e).1
    let w := fun k e => (model k e).2.2
    let c := fun k e => (model k e).2.1
    let M : I → StackOver S₀ := Sum.elim (fun z => X z.1 z.2) B
    ∃ (dm : ∀ i, IsSeparatedDMFiniteType (M i))
      (_pr : ∀ i, dmFiniteTypeProperStacks.IsProperStack (M i))
    (p : ∀ k (e : Fin (k+1) → Fin m), StackOver.Hom (M (u (k+1) e)) (M (u k (fun i => e i.succ))))
    (q : ∀ k (e : Fin (k+1) → Fin m), StackOver.Hom (M (u (k+1) e)) (M (v (e 0).castSucc)))
    (sq : ∀ k e, IsTwoCartesian (p k e).left (q k e).left
      (M (u k (fun i => e i.succ))).toBase (M (v (e 0).castSucc)).toBase),
    let T := fun i => Σ d : ℤ, rationalChowGroup (M i).X d
    let C' := fun k e => Σ d : ℤ, rationalChowGroup (X k e).X d
    ∃ (D₀ : ∀ k e, C' k e),
    let C : ∀ i, T i := Sum.rec (fun z => D₀ z.1 z.2) V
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
    (∀ e, HEq (C (u 0 e)) (C (v l))) ∧ D₀ m id = cyc

/-- The chosen positive tower has the diagonal cut model, with the
same product theory, actual prestable centre and evaluation projections. -/
theorem BigJAssembly.positiveDiagonal (req : Request) {m h : ℕ}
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
    let need := fun (result : Tower req) (arrow : Hom (Base(result.X))
      (let s := req.s;
        let D' : FppfSliceStack S₀ := ⟨(degreeStableMapProperty F₀ (s+1) β₀).fullsubcategory,
          HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} F₀ (s+1) β₀,
          HilbertGraph.homologicalDegreeComponent_isStack.{0} F₀ (s+1) β₀⟩
        let mark := fun l => (sliceStackMapToScheme (X := D') (V := F₀.over)
          (stableMapSliceMarkedEvaluation F₀ (s+1) β₀ (incl l).castSucc)).val
        let BB := fun l => Base(J l)
        let M := bigJFixedOrderedMatching BB mark ends
        M.1)) =>
      let F := F₀.over
      let s := req.s
      let nmark := s+1
      let embed : Fin (m+1) ↪ Fin nmark := incl.trans Fin.castSuccEmb
      let B := fun i => Base(J i)
      let cenSlice : FppfSliceStack S₀ := ⟨(degreeStableMapProperty F₀ (s+1) β₀).fullsubcategory,
        HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} F₀ (s+1) β₀,
        HilbertGraph.homologicalDegreeComponent_isStack.{0} F₀ (s+1) β₀⟩
      let mark := fun j => (sliceStackMapToScheme (X := cenSlice) (V := F₀.over)
        (stableMapSliceMarkedEvaluation F₀ (s+1) β₀ j)).val
      let C := Base(cenSlice)
      let X := bigJFixedOrderedMatching (C := B (Fin.last m)) (F := baseStackL S₀)
        (fun j : Fin m => B j.castSucc) (fun _ => toBaseHomL (B (Fin.last m)))
        (fun j => toBaseHomL (B j.castSucc))
      let centre := fun i => mark (embed i)
      let branch := ends
      let proj : ∀ j, Hom X.1 (B j) :=
          Fin.lastCases (motive := fun j => Hom X.1 (B j)) X.2.1 X.2.2
      let r := toBaseHomL X.1
      let v := toBaseHomL C
      let P := StackOver.twoFibreProduct r v
      let x := StackOver.twoFibreProductFst r v
      let y := StackOver.twoFibreProductSnd r v
      let M := bigJFixedOrderedMatching B centre branch
      let Y := schemePower F (m+1)
      letI : AlgebraicGeometry.IsIntegral Y.left := (schemePower_projective_integral F₀ (m+1)).1
      let B₀ := Over.mk (pullback.fst Y.hom Y.hom ≫ Y.hom)
      let l := Fin.last m
      ∃ (hX : IsSeparatedDMFiniteType X.1)
          (cyc : Σ k, rationalChowGroup X.1.X k)
          (th : BigJProductTheory (hJ l) (fun i : Fin m => hJ i.castSucc)
            (i₀ := out(J l)) (parts l).hA (parts l).O
            (i := fun i => out(J i.castSucc)) (fun i => (parts i.castSucc).hA)
            (fun i => (parts i.castSucc).O) (parts l).r₁ (parts l).r₀
            (fun i => (parts i.castSucc).r₁) (fun i => (parts i.castSucc).r₀)
            hX X.2.1 X.2.2 cyc)
          (hC : IsSeparatedDMFiniteType C) (D : PrestableTheory F₀ nmark β₀)
          (hD : SmoothAlgebraicStackOfDimension D.base ((nmark : ℤ) - 3))
          (k : Hom C D.base) (G : RelativePerfectObstructionTheory k.left hC.1 hD.1)
          (r₁ r₀ : ℕ) (cone : BehrendFantechiConeWitness (E := G) hC hD k r₁ r₀),
          ArmCycles B (fun i => ⟨_, behrendFantechiVirtualClass (hJ i) (parts i).hA
            out(J i) (parts i).O (parts i).H⟩) cyc ∧
          HEq k.left D.p ∧ HEq G D.theory.pot ∧
          gwVirtualDimension F₀ nmark β₀ = (nmark : ℤ) - 3 + r₀ - r₁ ∧
          ∃ (hM : IsSeparatedDMFiniteType M.1)
            (hp : IsProperMorphismDMStacks result.hX hM arrow),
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
          let dim := (nmark : ℤ) - 3 + r₀ - r₁
          let d := TopologicalSpace.dim Y.left
          let V := (bigJFixed_chow_product hX hC hP x y xy cyc.1 dim).exists.choose cyc.2
            (behrendFantechiVirtualClass hC hD k G cone)
          ∀ {U : StackOver S₀} (hU : IsSeparatedDMFiniteType U)
            (inc : Hom U (Base(result.X))) (_ : Open(U,Base(result.X); inc.left)),
          ∃ hedeg : result.k = cyc.1 + dim - d,
            chowProperPushforward ℂ _ result.hX hM arrow hp (rationalChowReindex hedeg result.V) =
              chowProperPushforward ℂ _ hZ hM link hlink (refinedGysin hY hB₀ hP j t d reg (cyc.1+dim) V) ∧
            ∃ w : Hom U Z, Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
              (w.left.vcomp link.left) (inc.left.vcomp arrow.left)) ∧ Open(U,Z; w.left)
    need result arrow := by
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
  have z := z.2
  refine z.elim fun top z => ?_
  refine z.elim fun proj z => ?_
  have z := z.2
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
  have z := z.2
  have z := z.2
  have z := z.2
  have z := z.2
  have z := z.2
  have z := z.2
  have z := z.2
  have z := z.2
  have z := z.2
  have z := z.2
  have z := z.2
  have z := z.2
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
  have z := z.2
  have z := z.2
  have z := z.2
  have z := z.2
  have z := z.2
  have z := z.2
  refine z.elim fun hi z => ?_
  have z := z.2
  have z := z.2
  have z := z.2
  have z := z.2
  have z := z.2
  have z := z.2
  have z := z.2
  refine z.elim fun e z => ?_
  have z := z.2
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
  have z := z.2
  have z := z.2
  have z := z.2
  have z := z.2
  have z := z.2
  refine z.elim fun nil z => ?_
  refine z.elim fun units z => ?_
  refine z.elim fun marks z => ?_
  have z := z.2
  have z := z.2
  have z := z.2
  refine z.elim fun zz z => ?_
  have z := z.2
  have hres := z.1
  have harr := z.2
  clear z
  intro need
  have tr {α : Type _} {β : α → Type _} (P : ∀ a, β a → Prop)
      {a b : α} {f : β a} {g : β b} (h : a = b) (e : HEq f g) (u : P b g) : P a f := by
    subst b
    cases eq_of_heq e
    exact u
  refine tr need hres harr ?_
  unfold need
  have src := bigJFixed_centre_cone F₀ (req.s+1) β₀ hC pc hpc ep
  refine src.elim fun D src => ?_
  refine src.elim fun hD src => ?_
  refine src.elim fun k src => ?_
  refine src.elim fun G src => ?_
  refine src.elim fun r₁ src => ?_
  refine src.elim fun r₀ src => ?_
  refine src.elim fun cone src => ?_
  have hk := src.1
  have hG := src.2.1
  have hdeg := src.2.2.1
  have hcycle := src.2.2.2
  refine ⟨dm (Sum.inl ⟨m,id⟩), D₀ m id, TH m id, hC, D, hD, k, G, r₁, r₀, cone,
    ⟨dm, pr, p, q, sq, D₀, projections, products, fun a => (seed a).2.2.2.2.2.1, rfl⟩,
    hk, hG, hdeg,
      hM, hp, xy, sm, hP, hY, hB, j, hj, reg, c, β, t, hc₀, hβ, ht₁, ht₂, prZ,
      link, hlink, elink, hpoints, left, right, ?_⟩
  intro dim d V B hB' inc hopen
  let v := chowProperPushforward ℂ _ _ hC pc hpc
    (virtualFundamentalClass F₀ (req.s+1) β₀ (gwVirtualDimension F₀ (req.s+1) β₀))
  have hv := model _ _ (D₀ m id).2 v
  have ans := bigJFixed_positiveModel _ hC hP hW hT hM _ _ xy incStack test _ hi _ _ hH _ ef hp
    bf hb hY hB j t reg link hlink elink _ _ _ (D₀ m id).2 v _ hdeg hcycle
    (cutEq _ _ (D₀ m id).2 v) _ hB' inc hopen hv.1 hv.2.2.1
  with_reducible_and_instances exact ans

end HodgeAtoms
