module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_signed_lifts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.seed_bundles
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

/-- An ordered arm product evaluated on the actual exterior cycles.
The identity presentation at stage zero fixes the initial scalar. -/
theorem bigJFixed_product_initial_bundles (m : ℕ) :
    let I := (Σ k : ℕ, Fin k → Fin m) ⊕ Fin (m+1)
    let u : ∀ k : ℕ, (Fin k → Fin m) → I := fun k e => Sum.inl ⟨k,e⟩
    let v : Fin (m+1) → I := Sum.inr
    let l := Fin.last m
    ∀ (X : ∀ k : ℕ, (Fin k → Fin m) → StackOver S₀)
      (H : ∀ k : ℕ, (Fin k → Fin m) → FppfSliceStack S₀)
      (J : Fin (m+1) → FppfSliceStack S₀),
    let B := fun i => Base(J i)
    let M : I → StackOver S₀ := Sum.elim (fun z => X z.1 z.2) B
    let G : I → FppfSliceStack S₀ := Sum.elim (fun z => H z.1 z.2) J
    ∀ (dm : ∀ i, IsSeparatedDMFiniteType (M i))
      (_ : ∀ i, dmFiniteTypeProperStacks.IsProperStack (M i))
      (hg : ∀ i, IsSeparatedDMFiniteType (Base(G i)))
      (pg : ∀ i, dmFiniteTypeProperStacks.IsProperStack (Base(G i)))
      (r : ∀ k e, Hom (X k e) (Base(H k e)))
      (f : ∀ k e, Hom (Base(H k e)) (X k e)),
    let ρ : ∀ i, Hom (M i) (Base(G i)) :=
      Sum.rec (fun z => r z.1 z.2) (fun j => 𝟙 (B j).toOver)
    let E : ∀ i, Hom (Base(G i)) (M i) :=
      Sum.rec (fun z => f z.1 z.2) (fun j => 𝟙 (B j).toOver)
    ∀ (hρ : ∀ i, IsProperMorphismDMStacks (dm i) (hg i) (ρ i))
    (_ : ∀ i, (ρ i).left.IsFiberwiseEquiv)
    (coeff : Λ →+* Laur)
    (p : ∀ k (e : Fin (k+1) → Fin m), StackOver.Hom (M (u (k+1) e)) (M (u k (fun i => e i.succ))))
    (q : ∀ k (e : Fin (k+1) → Fin m), StackOver.Hom (M (u (k+1) e)) (M (v (e 0).castSucc)))
    (sq : ∀ k e, IsTwoCartesian (p k e).left (q k e).left
      (M (u k (fun i => e i.succ))).toBase (M (v (e 0).castSucc)).toBase),
    let State := fun i => Σ L : SmoothProjectiveComplexVariety, Σ dim : ℕ,
      Σ f : StackOver.Hom (M i) (schemeOverStack L.over),
      {ev : StackOver.Hom (Base(G i)) (schemeOverStack L.over) //
        SmoothOfRelativeDimension dim L.over.hom ∧
        ∀ x, (f.left.app ⟨op S₀⟩).toFunctor.obj x =
          (ev.left.app ⟨op S₀⟩).toFunctor.obj (((ρ i).left.app ⟨op S₀⟩).toFunctor.obj x)}
    ∀ (L₀ : Fin (m+1) → SmoothProjectiveComplexVariety)
      (dim : Fin (m+1) → ℕ) (sm₀ : ∀ i, SmoothOfRelativeDimension (dim i) (L₀ i).over.hom)
      (g : ∀ i, Hom (B i) (schemeOverStack (L₀ i).over)),
    let arm : ∀ j, State (v j) := fun j => ⟨L₀ j,dim j,g j,g j,sm₀ j,fun _ => rfl⟩
    let K := fun i => (L₀ i).over
    ∀ (F : Over S₀) (a : ∀ i, K i ⟶ F)
      (_ : ∀ i, ∃ l, SmoothOfRelativeDimension l (a i).left)
      (w : ∀ k e, (i : Fin k) → Hom (X k e) (B (e i).castSucc))
      (c : ∀ k e, Hom (X k e) (B (Fin.last m)))
      (_ : ∀ k e, w (k+1) e 0 = q k e ∧
        (∀ i : Fin k, w (k+1) e i.succ = cmp(p k e,w k (fun j => e j.succ) i)) ∧
        c (k+1) e = cmp(p k e,c k (fun j => e j.succ))),
    let W : ∀ i, Hom (X m id) (B i) :=
      Fin.lastCases (motive := fun i => Hom (X m id) (B i)) (c m id) (w m id)
    let T := fun i => Σ d : ℤ, rationalChowGroup (M i).X d
    let push := fun i (j : T i) => chowProperPushforward ℂ j.1 (dm i) (hg i) (ρ i) (hρ i) j.2
    ∀ (C : ∀ i, T i)
      (_ : ∀ k (e : Fin (k+1) → Fin m),
        let x := u k (fun i => e i.succ)
        let y := v (e 0).castSucc
        let b := u (k+1) e
        C b = ⟨(C x).1 + (C y).1,
          (bigJFixed_chow_product (dm x) (dm y) (dm b) (p k e) (q k e) (sq k e)
            (C x).1 (C y).1).exists.choose (C x).2 (C y).2⟩)
      (_ : ∀ i, ∀ {Q A D : StackOver S₀} (t : Hom Q (M i)) (v : Hom (M i) A)
        (p : Hom Q A) (g : Hom A D),
        Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (t.left.vcomp v.left) p.left) →
        Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
          ((t.left.vcomp (ρ i).left).vcomp ((E i).left.vcomp (v.left.vcomp g.left))) (p.left.vcomp g.left))),
    let Pack := fun i => Σ Y : Over (AlgSpace.ofScheme.obj S₀),
      Σ π : Hom (Base(G i)) (StackOver.ofAlgSpace Y),
      Σ δ : (stackActionQuotientSlicePresentation Tgrp (G i)
        ((trivialCoherentAction (yonedaGrp.obj Tgrp) (G i).val).restrictGroup
          (yonedaGrp.map (𝟙 Tgrp)))).1 ⟶ (G i).val,
      PLift (coarseModuliSpaceDMStack (Base(G i)) (hg i).1 (hg i).2.1 (hg i).2.2 Y.left π.left ∧
        IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) (G i) (G i)
          (trivialCoherentAction (yonedaGrp.obj Tgrp) (G i).val) (𝟙 _) δ)
    ∀ (P₀ : ∀ i, Pack i)
      (_ : ∀ e, X 0 e = B l ∧ H 0 e = J l ∧ HEq (r 0 e) (𝟙 (B l).toOver) ∧
        HEq (f 0 e) (𝟙 (B l).toOver) ∧ HEq (c 0 e) (𝟙 (B l).toOver) ∧ HEq (C (u 0 e)) (C (v l))),
    let Z := fun i => trivialEquivariantDMStack (G i) (hg i) 1
    let χ := fun i : Idx =>
      Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i)
    let eu₀ := fun i (list : List Idx) (A : Wts(G i)) (d : Idx → ℕ) =>
      let π := (trivialActionQuotientProjection Tgrp (G i) (P₀ i).2.2.1 (P₀ i).2.2.2.down.2).left
      (list.map fun j => localizedEquivariantChowCap (Z i)
        (characterWeightEulerFactor (Z i) (PB(π,A j)) (d j) (χ j))).prod
    ∀ (B₁ B₀ : ∀ j, Wts(J j)) (r₁ r₀ : Fin (m+1) → Idx → ℕ)
      (_ : ∀ j i x, ∀ t : x.base, ((B₁ j i).pullback x).rank t = r₁ j i)
      (_ : ∀ j i x, ∀ t : x.base, ((B₀ j i).pullback x).rank t = r₀ j i)
      (L : List Idx) (_ : L.Nodup) (_ : 0 ∉ L)
      (_ : ∀ j i, i ∉ L → r₁ j i = 0) (_ : ∀ j i, i ∉ L → r₀ j i = 0)
      (y : ∀ i, LocalizedEquivariantChow (Z (v i)))
      (_ : ∀ i, eu₀ (v i) L (B₀ i) (r₀ i) (y i) =
        eu₀ (v i) L (B₁ i) (r₁ i) (localizedHomogeneousChowClass (Z (v i)) (C (v i)).1
          (trivialEquivariantChowLift 1 (J i) (hg (v i)) (P₀ (v i)).2.2.2.down.2 (C (v i)).1 (C (v i)).2))),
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
    let armMap := fun j => (E (v j)).left
    ∀ (n : Fin (m+1) → ℕ) (N : ∀ j, Fin (n j+1) → StackFiniteLocallyFreeModule (D j))
      (ξ : ∀ j, Fin (n j+1) → ULift.{0} (Fin 1) →₀ ℤ)
      (_ : ∀ j, ξ j (Fin.last (n j)) ≠ 0)
      (_ : ∀ j i z y, ((N j i).pullback z).rank y = 1),
    let f := fun i j (l : P i j) r => localizedEquivariantChowCap (Z i)
      (characterWeightEulerFactor (Z i) (PB(π₀ i,PB(l,N j r))) 1 (ξ j r))
    ∃ x : ∀ i j, P i j → (Cap(Z i))ˣ,
    (∀ i j l, ↑(x i j l) = f i j l (Fin.last (n j))) ∧
    ∀ (t : Fin (m+1) → ℕ) (d : ∀ j, Fin (n j) → ℕ),
    let o := fun i j (l : P i j) => (-1 : Cap(Z i)) ^ (t j+1) *
      (↑((x i j l) ^ (-(t j : ℤ) - 1)) : Cap(Z i)) *
      (List.ofFn fun r : Fin (n j) => f i j l r.castSucc ^ d j r).reverse.prod
    let start := fun k e => o (u k e) _ (last k e)
    let word := fun k e j => o (u k e) _ (line k e j)
    ∃ opCap : ∀ i, Cap(Z i),
    (∀ j, opCap (v j) = o (v j) j (armMap j)) ∧
    (∀ k e, opCap (u k e) = start k e * (List.ofFn (word k e)).reverse.prod) ∧
    let integral := fun i => val (v i) (arm i) (opCap (v i) (y i))
    (∀ i P Q, integral i (P+Q) = integral i P + integral i Q) ∧
    (∀ i P, integral i (P.map θ(ComplexPoint (K i))) = integral i P) ∧
    ∀ (A : ∀ i, P(K i)) (d : Fin (m+1) → ℕ),
    (∀ i, (A i).map θ(ComplexPoint (K i)) = (-1 : ℂ)^d i • A i) →
    let B := fun i => pm(R i) (A i)
    let π := fun i => (Over.homMk (WidePullback.π (fun _ : Fin (m+1) => F.hom) i)
      (WidePullback.π_arrow _ _) : schemePower F (m+1) ⟶ F)
    (∀ i, (B i).map θ(ComplexPoint top.1.over) = (-1 : ℂ)^d i • B i) ∧
    ∀ φ : Fin (m+1) → OrdinaryCohomologyRing (ComplexPoint F) ℂ,
      val _ top (opCap (u m id) (raw m id)) ((List.ofFn B).prod * (List.ofFn fun i =>
        Polynomial.C (pb(endpoint) (pb(π i) (φ i)))).reverse.prod) =
        ∏ i, integral i (A i * Polynomial.C (pb(a i) (φ i))) := by
  intro I u v l X H J B M G dm pr hg pg r f ρ E hρ eqv coeff p q sq State L₀ dim sm₀ g arm K
    F a sm w c hw W T push C hC he Pack P₀ hz Z χ eu₀ B₁ B₀ r₁ r₀ hB₁ hB₀ L hn hL hr₁ hr₀ y hy
  let A := P₀ (v l)
  choose πz hπz δz hδz fz gz C₁ C₀ eq₁ eq₀ hC₁ hC₀ ptz pts scalar using fun e =>
    bigJFixed_seed_bundles (J l) (hg (v l)) (pg (v l)) A.1 A.2.1 A.2.2.2.down.1 A.2.2.2.down.2
      coeff (K l) (g l) (C (v l)) (B₁ l) (B₀ l) (r₁ l) (r₀ l) (hB₁ l) (hB₀ l) L hL (y l) (hy l)
      (X 0 e) (H 0 e) (dm (u 0 e)) (hg (u 0 e)) (pg (u 0 e)) (r 0 e) (hρ (u 0 e)) (f 0 e) (c 0 e) (C (u 0 e))
      (hz e).1 (hz e).2.1 (hz e).2.2.1 (hz e).2.2.2.1 (hz e).2.2.2.2.1 (hz e).2.2.2.2.2
  refine ⟨fun e => ⟨A.1,πz e,δz e,⟨hπz e,hδz e⟩⟩,?_⟩
  intro data Y π hc δ hd val lift π₀ eu pK pD
  let seed : ∀ e, State (u 0 e) := fun e => ⟨L₀ l,dim l,fz e,gz e,sm₀ l,ptz e⟩
  have hy' : ∀ i, eu (v i) L (B₀ i) (r₀ i) (y i) = eu (v i) L (B₁ i) (r₁ i) (lift (v i) (C (v i))) := by
    intro i
    have h : push (v i) (C (v i)) = (C (v i)).2 :=
      DFunLike.congr_fun (chowProperPushforward_id ℂ (C (v i)).1 (dm (v i))).2 _
    unfold lift
    rw [h]
    exact hy i
  obtain ⟨W₁,W₀,d₁,d₀,z,base,rk₁,rk₀,sup₁,sup₀,clear,step,top,R,smooth,points,endpt,mult⟩ :=
    bigJFixed_product_signed_lifts m M dm pr G hg pg π hc hd ρ hρ eqv coeff p q sq seed arm
      F a sm w c hw (fun _ => 𝟙 (K l)) (fun _ => by change IsIso (𝟙 (K l).left); infer_instance)
      pts C hC E he C₁ C₀ B₁ B₀ (r₁ l) (r₀ l) r₁ r₀ hC₁ hC₀ hB₁ hB₀ L hn hL (hr₁ l) (hr₀ l) hr₁ hr₀ y hy'
  refine ⟨W₁,W₀,d₁,d₀,z,?_,rk₁,rk₀,sup₁,sup₀,clear,step,top,R,smooth,points,endpt,?_⟩
  · intro e
    obtain ⟨hx,hh,hr,hf,hc',hc₀⟩ := hz e
    obtain ⟨hw₁,hw₀,hd₁,hd₀⟩ := base e
    exact ⟨hx,hh,hr,hf,hc',hc₀,(heq_of_eq hw₁).trans (eq₁ e),
      (heq_of_eq hw₀).trans (eq₀ e),hd₁,hd₀⟩
  intro raw D P last line armMap n N ξ nz rk f₀
  obtain ⟨x,hx,ops⟩ := mult n N ξ nz rk
  refine ⟨x,hx,?_⟩
  intro t d o start word
  obtain ⟨opCap,ha,hb,h⟩ := ops t d
  refine ⟨opCap,ha,hb,h ?_⟩
  intro e Q
  have hclear := clear 0 e L hn hL (fun _ h => h)
  obtain ⟨h₁,h₀,hd₁,hd₀⟩ := base e
  dsimp only at hclear
  rw [h₁,h₀,hd₁,hd₀] at hclear
  dsimp only
  rw [hb 0 e,ha l,List.ofFn_zero,List.reverse_nil,List.prod_nil,mul_one]
  exact scalar e (raw 0 e) hclear (n l) (N l) (ξ l) (x (v l) l (armMap l))
    (x (u 0 e) l (last 0 e)) (hx _ _ _) (hx _ _ _) (t l) (d l) Q
end HodgeAtoms
