module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_lifts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.signed_products
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.suffix_cells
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

/-- An ordered product with inverse presentations carries corrected lifts
factoring the full signed descendant integral. Only the scalar identification
at the empty product remains as an initial condition. -/
theorem bigJFixed_product_signed_lifts (m : ℕ) :
    let I := (Σ k : ℕ, Fin k → Fin m) ⊕ Fin (m+1)
    let u : ∀ k : ℕ, (Fin k → Fin m) → I := fun k e => Sum.inl ⟨k,e⟩
    let v : Fin (m+1) → I := Sum.inr
    ∀ (M : I → StackOver S₀) (dm : ∀ i, IsSeparatedDMFiniteType (M i))
    (_ : ∀ i, dmFiniteTypeProperStacks.IsProperStack (M i))
    (G : I → FppfSliceStack S₀) (hg : ∀ i, IsSeparatedDMFiniteType (Base(G i)))
    (pg : ∀ i, dmFiniteTypeProperStacks.IsProperStack (Base(G i)))
    {Y : I → Over (AlgSpace.ofScheme.obj S₀)}
    (π : ∀ i, StackOver.Hom (Base(G i)) (StackOver.ofAlgSpace (Y i)))
    (hc : ∀ i, coarseModuliSpaceDMStack (Base(G i)) (hg i).1 (hg i).2.1 (hg i).2.2
      (Y i).left (π i).left)
    {δ : ∀ i, (stackActionQuotientSlicePresentation Tgrp (G i)
        ((trivialCoherentAction (yonedaGrp.obj Tgrp) (G i).val).restrictGroup
          (yonedaGrp.map (𝟙 Tgrp)))).1 ⟶ (G i).val}
    (hd : ∀ i, IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) (G i) (G i)
      (trivialCoherentAction (yonedaGrp.obj Tgrp) (G i).val) (𝟙 _) (δ i))
    (ρ : ∀ i, StackOver.Hom (M i) (Base(G i)))
    (hρ : ∀ i, IsProperMorphismDMStacks (dm i) (hg i) (ρ i))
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
    ∀ (seed : ∀ e, State (u 0 e)) (arm : ∀ i, State (v i)),
    let Z := fun i => trivialEquivariantDMStack (G i) (hg i) 1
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
    let B := fun i => M (v i)
    let K := fun i => (arm i).1.over
    let g := fun i => (arm i).2.2.1
    let X := fun k e => M (u k e)
    ∀ (F : Over S₀) (a : ∀ i, K i ⟶ F)
      (_ : ∀ i, ∃ l, SmoothOfRelativeDimension l (a i).left)
      (w : ∀ k e, (i : Fin k) → Hom (X k e) (B (e i).castSucc))
      (c : ∀ k e, Hom (X k e) (B (Fin.last m)))
      (_ : ∀ k e, w (k+1) e 0 = q k e ∧
        (∀ i : Fin k, w (k+1) e i.succ = cmp(p k e,w k (fun j => e j.succ) i)) ∧
        c (k+1) e = cmp(p k e,c k (fun j => e j.succ)))
      (s₀ : ∀ e, (seed e).1.over ⟶ K (Fin.last m)) (_ : ∀ e, IsIso (s₀ e).left)
      (_ : ∀ e V z, (pt((seed e).2.2.1,V).obj z).down.as ≫ (s₀ e).left =
        (pt(g (Fin.last m),V).obj (pt(c 0 e,V).obj z)).down.as),
    let W : ∀ i, Hom (X m id) (B i) :=
      Fin.lastCases (motive := fun i => Hom (X m id) (B i)) (c m id) (w m id)
    let H := fun k e => G (u k e)
    let J := fun i => G (v i)
    let T := fun i => Σ d : ℤ, rationalChowGroup (M i).X d
    let push := fun i (j : T i) => chowProperPushforward ℂ j.1 (dm i) (hg i) (ρ i) (hρ i) j.2
    let lift := fun i (j : T i) => localizedHomogeneousChowClass (Z i) j.1
      (trivialEquivariantChowLift 1 (G i) (hg i) (hd i) j.1 (push i j))
    let π₀ := fun i => (trivialActionQuotientProjection Tgrp (G i) (δ i) (hd i)).left
    let χ := fun i : Idx =>
      Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i)
    let eu := fun i (list : List Idx) (B : Wts(G i)) (r : Idx → ℕ) =>
      (list.map fun j => localizedEquivariantChowCap (Z i)
        (characterWeightEulerFactor (Z i) (PB(π₀ i,B j)) (r j) (χ j))).prod
    ∀ (C : ∀ i, T i)
      (_ : ∀ k (e : Fin (k+1) → Fin m),
        let x := u k (fun i => e i.succ)
        let y := v (e 0).castSucc
        let b := u (k+1) e
        C b = ⟨(C x).1 + (C y).1,
          (bigJFixed_chow_product (dm x) (dm y) (dm b) (p k e) (q k e) (sq k e)
            (C x).1 (C y).1).exists.choose (C x).2 (C y).2⟩)
      (E : ∀ i, Hom (Base(G i)) (M i))
      (_ : ∀ i, ∀ {Q A D : StackOver S₀} (t : Hom Q (M i)) (v : Hom (M i) A)
        (p : Hom Q A) (g : Hom A D),
        Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (t.left.vcomp v.left) p.left) →
        Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
          ((t.left.vcomp (ρ i).left).vcomp ((E i).left.vcomp (v.left.vcomp g.left))) (p.left.vcomp g.left))),
    let pK := fun k e => (E (u (k+1) e)).left.vcomp
      ((p k e).left.vcomp (ρ (u k (fun j => e j.succ))).left)
    let pD := fun k e => (E (u (k+1) e)).left.vcomp ((q k e).left.vcomp (ρ (v (e 0).castSucc)).left)
    ∀ (C₁ C₀ : ∀ e, Wts(H 0 e)) (B₁ B₀ : ∀ j, Wts(J j))
      (n₁ n₀ : Idx → ℕ) (r₁ r₀ : Fin (m+1) → Idx → ℕ)
      (_ : ∀ e i x, ∀ t : x.base, ((C₁ e i).pullback x).rank t = n₁ i)
      (_ : ∀ e i x, ∀ t : x.base, ((C₀ e i).pullback x).rank t = n₀ i)
      (_ : ∀ j i x, ∀ t : x.base, ((B₁ j i).pullback x).rank t = r₁ j i)
      (_ : ∀ j i x, ∀ t : x.base, ((B₀ j i).pullback x).rank t = r₀ j i)
      (L : List Idx) (_ : L.Nodup) (_ : 0 ∉ L)
      (_ : ∀ i ∉ L, n₁ i = 0) (_ : ∀ i ∉ L, n₀ i = 0)
      (_ : ∀ j i, i ∉ L → r₁ j i = 0) (_ : ∀ j i, i ∉ L → r₀ j i = 0)
      (y : ∀ i, LocalizedEquivariantChow (Z (v i)))
      (_ : ∀ i, eu (v i) L (B₀ i) (r₀ i) (y i) =
        eu (v i) L (B₁ i) (r₁ i) (lift (v i) (C (v i)))),
    ∃ (W₁ W₀ : ∀ k e, Wts(H k e)) (d₁ d₀ : ∀ k : ℕ, (Fin k → Fin m) → Idx → ℕ)
      (z : ∀ k e l, rationalChowGroup (Base(H k e)).X l →+ LocalizedEquivariantChow (Z (u k e))),
      (∀ e, W₁ 0 e = C₁ e ∧ W₀ 0 e = C₀ e ∧ d₁ 0 e = n₁ ∧ d₀ 0 e = n₀) ∧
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
    (∀ e x, val _ (seed e) (opCap (u 0 e) (raw 0 e)) (pm(s₀ e) x) = integral (Fin.last m) x) →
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
  intro I u v M dm pr G hg pg Y π hc δ hd ρ hρ eqv coeff p q sq State seed arm Z val
    B K g X F a sm w c hw s₀ hs₀ pts₀ W H J T push lift π₀ χ eu C hC E he pK pD
    C₁ C₀ B₁ B₀ n₁ n₀ r₁ r₀ hC₁ hC₀ hB₁ hB₀ L hn hL hn₁ hn₀ hr₁ hr₀ y hy
  have cell := fun i => bigJFixed_suffix_cells (E i) (ρ i) (he i)
  obtain ⟨W₁,W₀,d₁,d₀,z,base,rk₁,rk₀,sup₁,sup₀,clear,step,top,R,smooth,points,endpt,mult⟩ :=
    bigJFixed_product_lifts m M dm pr G hg pg π hc hd ρ hρ eqv coeff p q sq seed arm F a sm
      w c hw s₀ hs₀ pts₀ C hC pK pD
      (fun k e => ((cell _).1 (p k e) (ρ _)).some)
      (fun k e => ((cell _).1 (q k e) (ρ _)).some)
      C₁ C₀ B₁ B₀ n₁ n₀ r₁ r₀ hC₁ hC₀ hB₁ hB₀ L hn hL hn₁ hn₀ hr₁ hr₀ y hy
  refine ⟨W₁,W₀,d₁,d₀,z,base,rk₁,rk₀,sup₁,sup₀,clear,step,top,R,smooth,points,endpt,?_⟩
  intro raw D P last line armMap n N ξ nz rk f
  have head (k : ℕ) (e : Fin (k+1) → Fin m) :
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        ((ρ (u (k+1) e)).left.vcomp (line (k+1) e 0))
        ((q k e).left.vcomp ((ρ _).left.vcomp (armMap (e 0).castSucc)))) := by
    let j := v (e 0).castSucc
    obtain ⟨i⟩ := (cell (u (k+1) e)).2.1 (w (k+1) e 0)
    rw [(hw k e).1] at i
    obtain ⟨ii⟩ := (cell j).2.1 (𝟙 (M j).toOver)
    let hh := Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (ρ j).left
      (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (E j).left).symm ≪≫ ii
    unfold line
    rw [(hw k e).1]
    exact ⟨i ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (q k e).left).symm ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (q k e).left hh.symm⟩
  obtain ⟨x,hx,ops⟩ := bigJFixed_signed_products m M G hg hd ρ p q D last line armMap
    (fun k e => ((cell _).2.2 (E _) (ρ _) (cell _).2.1 (p k e) (c k _) (c (k+1) e) (hw k e).2.2).some)
    (fun k e j => ((cell _).2.2 (E _) (ρ _) (cell _).2.1 (p k e) (w k _ j)
      (w (k+1) e j.succ) ((hw k e).2.1 j)).some)
    (fun k e => (head k e).some) n N ξ nz rk
  refine ⟨x,hx,?_⟩
  intro t d o start word
  obtain ⟨opCap,ha,hb,pair⟩ := ops t d
  refine ⟨opCap,ha,hb,mult opCap ?_⟩
  intro k e
  obtain ⟨α,β,hab,comm,eq,eqK,eqD⟩ := pair k e
  let tail := fun j : Fin k => e j.succ
  let b := u (k+1) e
  refine ⟨α,β,hab,?_,?_,eq,eqK,eqD⟩
  · exact comm (fun i => PB(π₀ b,PB(pK k e,W₀ k tail i))) (d₀ k tail)
      (fun i => stackFiniteLocallyFree_pullback_rank _ _ _
        (stackFiniteLocallyFree_pullback_rank _ _ _ (rk₀ k tail i))) χ L
  · exact comm (fun i => PB(π₀ b,PB(pK k e,W₁ k tail i))) (d₁ k tail)
      (fun i => stackFiniteLocallyFree_pullback_rank _ _ _
        (stackFiniteLocallyFree_pullback_rank _ _ _ (rk₁ k tail i))) χ L
end HodgeAtoms
