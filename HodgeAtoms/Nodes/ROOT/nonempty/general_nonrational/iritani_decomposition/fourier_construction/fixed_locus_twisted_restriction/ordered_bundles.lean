module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_product_bundles
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_arm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.signed_factors
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.suffix_base_slices
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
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

/-- The ordered product of the chosen inverse arms, with the projected
line units, supported moving bundles and signed pairing on its top slice. -/
theorem bigJFixed_ordered_bundles (m : ℕ) (J : Fin (m+1) → FppfSliceStack S₀)
    (hJ : ∀ i, IsSeparatedDMFiniteType (Base(J i)))
    (prJ : ∀ i, dmFiniteTypeProperStacks.IsProperStack (Base(J i)))
    (n : Fin (m+1) → ℕ) (parts : ∀ i, BigJAssembly.Arm (J i) (hJ i) (n i))
    (M₁ : Fin (m+1) → Over (AlgSpace.ofScheme.obj S₀))
    (π₁ : ∀ i, Hom (Base(J i)) (StackOver.ofAlgSpace (M₁ i)))
    (hc₁ : ∀ i, coarseModuliSpaceDMStack (Base(J i)) (hJ i).1 (hJ i).2.1 (hJ i).2.2 (M₁ i).left (π₁ i).left)
    (coeff : Λ →+* Laur)
    (L₀ : Fin (m+1) → SmoothProjectiveComplexVariety)
    (dim : Fin (m+1) → ℕ) (sm₀ : ∀ i, SmoothOfRelativeDimension (dim i) (L₀ i).over.hom)
    (g : ∀ i, Hom (Base(J i)) (schemeOverStack (L₀ i).over))
    (F : Over S₀) (a : ∀ i, (L₀ i).over ⟶ F)
    (sm : ∀ i, ∃ l, SmoothOfRelativeDimension l (a i).left)
    (A : ∀ i, P((L₀ i).over)) (deg : Fin (m+1) → ℕ)
    (hA₀ : ∀ i, (A i).map θ(ComplexPoint (L₀ i).over) = (-1 : ℂ)^deg i • A i)
    {ν : Type} (φ : ν → OrdinaryCohomologyRing (ComplexPoint F) ℂ)
    (pow : ∀ i, Fin (n i) → ℕ) (tbl : Fin (m+1) → ℕ → ν → Laur) :
    let hA := fun i => (parts i).hA
    let arr := fun i => out(J i)
    let O := fun i => (parts i).O
    let U := fun i => (parts i).H
    let s₁ := fun i => (parts i).r₁
    let s₀ := fun i => (parts i).r₀
    let K := fun i => (L₀ i).over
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
    let push := fun i (j : T i) => chowProperPushforward ℂ j.1 (dm i) (hg i) (ρ i) (hρ i) j.2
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
    let Pack := fun i => Σ Y : Over (AlgSpace.ofScheme.obj S₀),
      Σ π : Hom (Base(G i)) (StackOver.ofAlgSpace Y),
      Σ δ : (stackActionQuotientSlicePresentation Tgrp (G i)
        ((trivialCoherentAction (yonedaGrp.obj Tgrp) (G i).val).restrictGroup
          (yonedaGrp.map (𝟙 Tgrp)))).1 ⟶ (G i).val,
      PLift (coarseModuliSpaceDMStack (Base(G i)) (hg i).1 (hg i).2.1 (hg i).2.2 Y.left π.left ∧
        IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) (G i) (G i)
          (trivialCoherentAction (yonedaGrp.obj Tgrp) (G i).val) (𝟙 _) δ)
    ∃ Pp : ∀ k e, Pack (u k e),
    let Pa : ∀ i, Pack (v i) :=
      fun i => ⟨M₁ i,π₁ i,(parts i).d,⟨hc₁ i,(parts i).hd⟩⟩
    let P₀ : ∀ i, Pack i := Sum.rec (fun z => Pp z.1 z.2) Pa
    let State := fun i => Σ L : SmoothProjectiveComplexVariety, Σ dim : ℕ,
      Σ f : StackOver.Hom (M i) (schemeOverStack L.over),
      {ev : StackOver.Hom (Base(G i)) (schemeOverStack L.over) //
        SmoothOfRelativeDimension dim L.over.hom ∧
        ∀ x, (f.left.app ⟨op S₀⟩).toFunctor.obj x =
          (ev.left.app ⟨op S₀⟩).toFunctor.obj (((ρ i).left.app ⟨op S₀⟩).toFunctor.obj x)}
    let W : ∀ i, Hom (X m id) (B i) :=
      Fin.lastCases (motive := fun i => Hom (X m id) (B i)) (c m id) (w m id)
    let Z := fun i => trivialEquivariantDMStack (G i) (hg i) 1
    let χ := fun i : Idx =>
      Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i)
    ∃ Pz : ∀ e, Pack (u 0 e),
    let data : ∀ i, Pack i := Sum.rec (fun z => Nat.casesOn
      (motive := fun k => ∀ e, Pack (u k e)) z.1 Pz (fun k e => P₀ (u (k+1) e)) z.2)
      (fun j => P₀ (v j))
    let Y := fun i => (data i).1
    let π := fun i => (data i).2.1
    let hc := fun i => (data i).2.2.2.down.1
    let δ := fun i => (data i).2.2.1
    let hd := fun i => (data i).2.2.2.down.2
    let val := fun i (a : State i) (z : LocalizedEquivariantChow (Z i))
        (P : Polynomial (CohomologyRing a.1)) =>
      let T := a.1.over
      let cmp := IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap T (𝟙 _)).hom
        (isHomeomorph_complexAlgebraicSpaceSchemeMap_id T)
      let r := cmp.symm.toContinuousMap.comp (complexAlgebraicSpaceRealization.map
        (coarseModuliFactorOver (hg i) (π i) (hc i) a.2.2.2.1).val).hom
      bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj (Y i))
        (localizedTrivialActionBettiCycleClass 1 (G i) (hg i) (pg i) (π i) (hc i) coeff z)
        (P.map (ordinaryCohomologyPullback ℂ r).toRingHom)
    let lift := fun i (j : T i) => localizedHomogeneousChowClass (Z i) j.1
      (trivialEquivariantChowLift 1 (G i) (hg i) (hd i) j.1 (push i j))
    let π₀ := fun i => (trivialActionQuotientProjection Tgrp (G i) (δ i) (hd i)).left
    let eu := fun i (list : List Idx) (B : Wts(G i)) (r : Idx → ℕ) =>
      (list.map fun j => localizedEquivariantChowCap (Z i)
        (characterWeightEulerFactor (Z i) (PB(π₀ i,B j)) (r j) (χ j))).prod
    let pK := fun k e => (E (u (k+1) e)).left.vcomp
      ((p k e).left.vcomp (ρ (u k (fun j => e j.succ))).left)
    let pD := fun k e => (E (u (k+1) e)).left.vcomp ((q k e).left.vcomp (ρ (v (e 0).castSucc)).left)
    ∃ (W₁ W₀ : ∀ k e, Wts(H k e)) (d₁ d₀ : ∀ k : ℕ, (Fin k → Fin m) → Idx → ℕ)
      (z : ∀ k e l, rationalChowGroup (Base(H k e)).X l →+ LocalizedEquivariantChow (Z (u k e))),
      (∀ e, X 0 e = B l ∧ H 0 e = J l ∧ HEq (r 0 e) (𝟙 (B l).toOver) ∧
        HEq (f 0 e) (𝟙 (B l).toOver) ∧ HEq (c 0 e) (𝟙 (B l).toOver) ∧ HEq (C (u 0 e)) (C (v l)) ∧
        HEq (W₁ 0 e) (B₁ l) ∧ HEq (W₀ 0 e) (B₀ l) ∧ d₁ 0 e = r₁ l ∧ d₀ 0 e = r₀ l) ∧
      (∀ k e i x t, ((W₁ k e i).pullback x).rank t = d₁ k e i) ∧
      (∀ k e i x t, ((W₀ k e i).pullback x).rank t = d₀ k e i) ∧
      (∀ k e i, i ∉ L → d₁ k e i = 0) ∧ (∀ k e i, i ∉ L → d₀ k e i = 0) ∧
      (∀ k e (list : List Idx), list.Nodup → 0 ∉ list → L ⊆ list →
        let b := u k e
        eu b list (W₀ k e) (d₀ k e) (z k e (C b).1 (push b (C b))) =
          eu b list (W₁ k e) (d₁ k e) (lift b (C b))) ∧
      (∀ k (e : Fin (k+1) → Fin m),
        let t := fun j : Fin k => e j.succ
        W₁ (k+1) e = (fun i => stackFiniteLocallyFree_biprod
          (PB(pK k e,W₁ k t i)) (PB(pD k e,B₁ (e 0).castSucc i))) ∧
        W₀ (k+1) e = (fun i => stackFiniteLocallyFree_biprod
          (PB(pK k e,W₀ k t i)) (PB(pD k e,B₀ (e 0).castSucc i))) ∧
        d₁ (k+1) e = (fun i => d₁ k t i + r₁ (e 0).castSucc i) ∧
        d₀ (k+1) e = (fun i => d₀ k t i + r₀ (e 0).castSucc i)) ∧
    ∃ (top : State (u m id)) (R : ∀ i, top.1.over ⟶ K i),
    let endpoint := schemePowerLift F (m+1) (fun i => R i ≫ a i)
    (∃ l, SmoothOfRelativeDimension l endpoint.left) ∧
    (∀ V z i, (pt(top.2.2.1,V).obj z).down.as ≫ (R i).left =
      (pt(g i,V).obj (pt(W i,V).obj z)).down.as) ∧
    (∀ (b : ∀ i, Hom (B i) (schemeOverStack F)) (β : Hom (X m id) (schemeOverStack (schemePower F (m+1)))),
    (∀ i V z, (pt(g i,V).obj z).down.as ≫ (a i).left = (pt(b i,V).obj z).down.as) →
    (∀ V z i, (pt(β,V).obj z).down.as ≫ WidePullback.π (fun _ : Fin (m+1) => F.hom) i =
      (pt(b i,V).obj (pt(W i,V).obj z)).down.as) →
    ∀ V z, (pt(top.2.2.1,V).obj z).down.as ≫ endpoint.left = (pt(β,V).obj z).down.as) ∧
    let raw := fun k e => z k e (C (u k e)).1 (push _ (C (u k e)))
    let D := fun j => (B j).X
    let P := fun i j => StackInGroupoids.Hom (Base(G i)).X (D j)
    let last := fun k e => (E (u k e)).left.vcomp (c k e).left
    let line := fun k e j => (E (u k e)).left.vcomp (w k e j).left
    let N := fun j => (parts j).line
    let ξ := fun j => (parts j).weight
    let f := fun i j (l : P i j) r => localizedEquivariantChowCap (Z i)
      (characterWeightEulerFactor (Z i) (PB(π₀ i,PB(l,N j r))) 1 (ξ j r))
    let proj : ∀ j, P (u m id) j :=
      Fin.lastCases (motive := fun j => P (u m id) j) (last m id) (line m id)
    ∃ y : Fin (m+1) → (Cap(Z (u m id)))ˣ,
    (∀ j, ↑(y j) = f (u m id) j (proj j) (Fin.last (n j))) ∧
    let B := fun i => pm(R i) (A i)
    let π := fun i => (Over.homMk (WidePullback.π (fun _ : Fin (m+1) => F.hom) i)
      (WidePullback.π_arrow _ _) : schemePower F (m+1) ⟶ F)
    (∀ i, (B i).map θ(ComplexPoint top.1.over) = (-1 : ℂ)^deg i • B i) ∧
    ∀ t : Fin (m+1) → ℕ,
    let table := fun i => tbl i (t i)
    let d := pow
    let φK := fun i j => Polynomial.C (pb(a i) (φ j))
    let φL := fun i j => Polynomial.C (pb(endpoint) (pb(π i) (φ j)))
    let right := fun i => (-1 : Cap(Z (u m id))) ^ (t i+1) *
      (↑(y i ^ (-(t i : ℤ) - 1)) : Cap(Z (u m id))) *
      (List.ofFn fun r : Fin (n i) => f (u m id) i (proj i) r.castSucc ^ d i r).reverse.prod
    let op := right (Fin.last m) * (List.ofFn fun i : Fin m => right i.castSucc).reverse.prod
    ∃ arm : ∀ i, P(K i) → Laur,
    (∀ i x y, arm i (x+y) = arm i x + arm i y) ∧
    (∀ i x, arm i (x.map θ(ComplexPoint (K i))) = arm i x) ∧
    (∀ e : Fin (m+1) → ν,
      val _ top (op (raw m id)) ((List.ofFn B).prod * (List.ofFn fun i => φL i (e i)).reverse.prod) =
        ∏ i, arm i (A i * φK i (e i))) ∧
    ∀ i j, arm i (A i * φK i j) = (-1 : Laur)^(t i+1) * table i j := by
  intro hA arr O U s₁ s₀ K evals B₁ B₀ r₁ r₀
  classical
  let S := Finset.univ.biUnion fun i => ((parts i).support.map (parts i).s).toFinset
  let L := S.toList
  have nL : 0 ∉ L := by
    intro h
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp (Finset.mem_toList.mp h)
    exact (evals i).1 (List.mem_toFinset.mp hi)
  have sub (i) : (parts i).support.map (parts i).s ⊆ L :=
    fun _ h => Finset.mem_toList.mpr (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,List.mem_toFinset.mpr h⟩)
  have supp (i j) (hj : j ∉ L) := (evals i).2.1 j (fun h => hj (sub i h))
  refine ⟨L,S.nodup_toList,nL,sub,supp,?_⟩
  intro I u v l B V model X w c
  choose rank₀ rank₁ y eqprod signed using fun i => (evals i).2.2 L S.nodup_toList nL (sub i)
  obtain ⟨H,r,f,pr⟩ := bigJFixed_arm_product_bundles m J hJ prJ hA arr O U
  refine ⟨H,r,f,?_⟩
  intro M G ρ E
  obtain ⟨dm,prM,hg,pg,hρ,p,q,sq,pr'⟩ := pr
  refine ⟨dm,prM,hg,pg,hρ,p,q,sq,?_⟩
  intro T push C'
  obtain ⟨D₀,TH,seed,step,cycle,th,eqv,sch,cancel,Pp,hp⟩ := pr'
  refine ⟨D₀,TH,seed,step,cycle,th,eqv,sch,cancel,Pp,?_⟩
  intro Pa P₀ State W Z χ
  let arm : ∀ j, State (v j) := fun j => ⟨L₀ j,dim j,g j,g j,sm₀ j,fun _ => rfl⟩
  have work := hp Pa coeff L₀ dim sm₀ g F a sm B₁ B₀ r₁ r₀ rank₁ rank₀ L S.nodup_toList nL
    (fun i j hj => (supp i j hj).2) (fun i j hj => (supp i j hj).1) y eqprod
  obtain ⟨Pz,W₁,W₀,d₁,d₀,z,base,h₁,h₀,h₁',h₀',eqs,add,top,R,he,hr,heval,hw⟩ := work
  refine ⟨Pz,?_⟩
  intro data Y π hc δ hd val lift π₀ eu pK pD
  refine ⟨W₁,W₀,d₁,d₀,z,base,h₁,h₀,h₁',h₀',eqs,add,top,R,he,hr,heval,?_⟩
  intro raw D P last line N ξ f₀
  let armMap := fun j => (E (v j)).left
  have fac := bigJFixed_signed_factors u v Z P last line armMap n f₀ K F top.1.over a R
    (schemePowerLift F (m+1) (fun i => R i ≫ a i))
    (fun i op => val (v i) (arm i) (op (y i))) (fun op => val _ top (op (raw m id))) (hw n N ξ (fun i => (parts i).last) (fun i => (parts i).one))
  obtain ⟨units,hu,rest⟩ := fac
  refine ⟨units,hu,(rest A deg hA₀).1,?_⟩
  intro t
  exact (rest A deg hA₀).2 φ t pow (fun i => tbl i (t i))
    (fun i ψ hψ j => signed i ψ hψ (t i) j)
end HodgeAtoms
