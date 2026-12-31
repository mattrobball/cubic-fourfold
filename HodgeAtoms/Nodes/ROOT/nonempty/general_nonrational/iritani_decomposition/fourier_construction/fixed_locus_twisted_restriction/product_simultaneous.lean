module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_values
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_evaluation_product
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

/-- The product of the arm stacks has a single smooth projective target
whose evaluation realizes the simultaneous matching endpoint on all schemes.
Its corrected integral factors at every compatible descendant insertion. -/
theorem bigJFixed_product_simultaneous {m : ℕ} {I : Type}
    (M : I → StackOver S₀) (dm : ∀ i, IsSeparatedDMFiniteType (M i))
    (pr : ∀ i, dmFiniteTypeProperStacks.IsProperStack (M i))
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
    (eqv : ∀ i, (ρ i).left.IsFiberwiseEquiv)
    (coeff : Λ →+* Laur)
    (u : ∀ k : ℕ, (Fin k → Fin m) → I) (v : Fin (m+1) → I)
    (p : ∀ k (e : Fin (k+1) → Fin m), StackOver.Hom (M (u (k+1) e)) (M (u k (fun i => e i.succ))))
    (q : ∀ k (e : Fin (k+1) → Fin m), StackOver.Hom (M (u (k+1) e)) (M (v (e 0).castSucc)))
    (sq : ∀ k e, IsTwoCartesian (p k e).left (q k e).left
      (M (u k (fun i => e i.succ))).toBase (M (v (e 0).castSucc)).toBase) :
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
    let Valid := fun (z₀ : ∀ i, LocalizedEquivariantChow (Z i)) k (e : Fin (k+1) → Fin m) =>
      let x := u k (fun i => e i.succ)
      let c := v (e 0).castSucc
      let b := u (k+1) e
      let p₁ := p k e
      let p₂ := q k e
      let xy := sq k e
      let X := M x
      let hX := dm x
      let K := G x
      let hK := hg x
      let dK := δ x
      let hdK := hd x
      let ρK := ρ x
      let hρK := hρ x
      let C := M c
      let hC := dm c
      let D' := G c
      let hD := hg c
      let dD := δ c
      let hdD := hd c
      let ρD := ρ c
      let hρD := hρ c
      let hP := dm b
      let H := G b
      let hH := hg b
      let dH := δ b
      let hdH := hd b
      let ρH := ρ b
      let hρH := hρ b
      let f₀ := p₁
      let g₀ := p₂
      let ZH := trivialEquivariantDMStack H hH 1
      let ZK := trivialEquivariantDMStack K hK 1
      let ZD := trivialEquivariantDMStack D' hD 1
      let IX := Σ i, rationalChowGroup X.X i
      let JC := Σ j, rationalChowGroup C.X j
      let left := fun i : IX => localizedHomogeneousChowClass ZK i.1
        (trivialEquivariantChowLift 1 K hK hdK i.1 (chowProperPushforward ℂ i.1 hX hK ρK hρK i.2))
      let right := fun j : JC => localizedHomogeneousChowClass ZD j.1
        (trivialEquivariantChowLift 1 D' hD hdD j.1 (chowProperPushforward ℂ j.1 hC hD ρD hρD j.2))
      let matchLift := fun (i : IX) (j : JC) => localizedHomogeneousChowClass ZH (i.1+j.1)
        (trivialEquivariantChowLift 1 H hH hdH _ (chowProperPushforward ℂ _ hP hH ρH hρH
          ((bigJFixed_chow_product hX hC hP p₁ p₂ xy i.1 j.1).exists.choose i.2 j.2)))
      ∀ Goal : Prop, (∀ (pK : StackInGroupoids.Hom (Base(H)).X (Base(K)).X)
        (pD : StackInGroupoids.Hom (Base(H)).X (Base(D')).X),
      (@Iso _ Pseudofunctor.StrongTrans.homCategory (ρH.left.vcomp pK) (f₀.left.vcomp ρK.left)) →
      (@Iso _ Pseudofunctor.StrongTrans.homCategory (ρH.left.vcomp pD) (g₀.left.vcomp ρD.left)) →
      ∀ (B₁ B₀ : Wts(K)) (C₁ C₀ : Wts(D')) (r₁ r₀ s₁ s₀ : Idx → ℕ),
      (∀ i x, ∀ t : x.base, ((B₁ i).pullback x).rank t = r₁ i) →
      (∀ i x, ∀ t : x.base, ((B₀ i).pullback x).rank t = r₀ i) →
      (∀ i x, ∀ t : x.base, ((C₁ i).pullback x).rank t = s₁ i) →
      (∀ i x, ∀ t : x.base, ((C₀ i).pullback x).rank t = s₀ i) →
      ∀ list : List Idx, 0 ∉ list →
      let χ := fun i : Idx =>
        Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i)
      let projH := (trivialActionQuotientProjection Tgrp H dH hdH).left
      let eH := fun (B : Wts(H)) (ρ : Idx → ℕ) =>
        (list.map fun i => localizedEquivariantChowCap ZH
          (characterWeightEulerFactor ZH (PB(projH, B i)) (ρ i) (χ i))).prod
      let projK := (trivialActionQuotientProjection Tgrp K dK hdK).left
      let eK := fun (B : Wts(K)) (ρ : Idx → ℕ) =>
        (list.map fun i => localizedEquivariantChowCap ZK
          (characterWeightEulerFactor ZK (PB(projK, B i)) (ρ i) (χ i))).prod
      let projD := (trivialActionQuotientProjection Tgrp D' dD hdD).left
      let eD := fun (B : Wts(D')) (ρ : Idx → ℕ) =>
        (list.map fun i => localizedEquivariantChowCap ZD
          (characterWeightEulerFactor ZD (PB(projD, B i)) (ρ i) (χ i))).prod
      let pk := fun (B : Wts(K)) i => PB(pK,B i)
      let pd := fun (C : Wts(D')) i => PB(pD,C i)
      ∀ (i : IX) (j : JC) (z : LocalizedEquivariantChow ZH)
        (w : LocalizedEquivariantChow ZK) (t : LocalizedEquivariantChow ZD),
      (eH (pk B₀) r₀ * eH (pd C₀) s₀) z = (eH (pk B₁) r₁ * eH (pd C₁) s₁) (matchLift i j) →
      eK B₀ r₀ w = eK B₁ r₁ (left i) → eD C₀ s₀ t = eD C₁ s₁ (right j) →
      ∀ (α : Cap(ZH) × Cap(ZK)) (β : Cap(ZH) × Cap(ZD)),
      (∀ (U : Subalgebra Λ (Cap(ZH) × Cap(ZK))) (V : Subalgebra Λ (Cap(ZH) × Cap(ZD))),
        (∀ (E : StackFiniteLocallyFreeModule (Base(H)).X) (G : StackFiniteLocallyFreeModule (Base(K)).X)
          (n : ℕ), (∀ o t, (E.pullback o).rank t = n) → (∀ o t, (G.pullback o).rank t = n) →
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback ρH.left E) ≅
            stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback f₀.left
              (stackFiniteLocallyFree_pullback ρK.left G))) → ∀ k : ℕ,
          (localizedEquivariantChernCap ZH (stackFiniteLocallyFree_pullback
              (trivialActionQuotientProjection Tgrp H dH hdH).left E) k,
           localizedEquivariantChernCap ZK (stackFiniteLocallyFree_pullback
              (trivialActionQuotientProjection Tgrp K dK hdK).left G) k) ∈ U) →
        (∀ (E : StackFiniteLocallyFreeModule (Base(H)).X) (G : StackFiniteLocallyFreeModule (Base(D')).X)
          (n : ℕ), (∀ o t, (E.pullback o).rank t = n) → (∀ o t, (G.pullback o).rank t = n) →
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback ρH.left E) ≅
            stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g₀.left
              (stackFiniteLocallyFree_pullback ρD.left G))) → ∀ k : ℕ,
          (localizedEquivariantChernCap ZH (stackFiniteLocallyFree_pullback
              (trivialActionQuotientProjection Tgrp H dH hdH).left E) k,
           localizedEquivariantChernCap ZD (stackFiniteLocallyFree_pullback
              (trivialActionQuotientProjection Tgrp D' dD hdD).left G) k) ∈ V) →
        α ∈ U ∧ β ∈ V) →
      Commute β.1 (eH (pk B₀) r₀) → Commute β.1 (eH (pk B₁) r₁) →
      z₀ b = α.1 (β.1 z) → z₀ x = α.2 w → z₀ c = β.2 t → Goal) → Goal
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
    ∀ z₀ : ∀ i, LocalizedEquivariantChow (Z i),
    (∀ k e, Valid z₀ k e) →
    let integral := fun i => val (v i) (arm i) (z₀ (v i))
    (∀ e x, val _ (seed e) (z₀ _) (pm(s₀ e) x) = integral (Fin.last m) x) →
    (∀ i P Q, integral i (P+Q) = integral i P + integral i Q) ∧
    (∀ i P, integral i (P.map θ(ComplexPoint (K i))) = integral i P) ∧
    ∀ (A : ∀ i, P(K i)) (d : Fin (m+1) → ℕ),
    (∀ i, (A i).map θ(ComplexPoint (K i)) = (-1 : ℂ)^d i • A i) →
    let B := fun i => pm(R i) (A i)
    let π := fun i => (Over.homMk (WidePullback.π (fun _ : Fin (m+1) => F.hom) i)
      (WidePullback.π_arrow _ _) : schemePower F (m+1) ⟶ F)
    (∀ i, (B i).map θ(ComplexPoint top.1.over) = (-1 : ℂ)^d i • B i) ∧
    ∀ φ : Fin (m+1) → OrdinaryCohomologyRing (ComplexPoint F) ℂ,
      val _ top (z₀ _) ((List.ofFn B).prod * (List.ofFn fun i =>
        Polynomial.C (pb(endpoint) (pb(π i) (φ i)))).reverse.prod) =
        ∏ i, integral i (A i * Polynomial.C (pb(a i) (φ i))) := by
  intro State seed arm Z val Valid B K g X F a h w c hw s₀ hs₀ pts₀ W
  obtain ⟨lin,out,l,r,base,step⟩ := bigJFixed_product_values M dm pr G hg pg π hc hd ρ hρ eqv
    coeff u (fun i => v i.castSucc) p q sq seed (fun i => arm i.castSucc)
  let L := fun k e => (out k e).1.over
  let f := fun k e => (out k e).2.2.1
  have init (e : Fin 0 → Fin m) : ∃ s : L 0 e ⟶ K (Fin.last m), IsIso s.left ∧
      (∀ V z, (pt(f 0 e,V).obj z).down.as ≫ s.left =
        (pt(g (Fin.last m),V).obj (pt(c 0 e,V).obj z)).down.as) ∧
      ∀ z x, val _ (out 0 e) z (pm(s) x) = val _ (seed e) z (pm(s₀ e) x) := by
    unfold L f
    rw [base]
    exact ⟨s₀ e,hs₀ e,pts₀ e,fun _ _ => rfl⟩
  choose s hs pts initval using init
  obtain ⟨R,sm,allpts,endpoint,mult⟩ := bigJFixed_arm_evaluation_product F K a L l r
    (fun k e => (step k e).1) h s hs B X p q w c hw f g pts (fun k e => (step k e).2.1)
  refine ⟨out m id,R,sm,allpts,endpoint,?_⟩
  intro z₀ hz integral hbase
  refine ⟨fun i => (lin _ (arm i) (z₀ _)).1,fun i => (lin _ (arm i) (z₀ _)).2,?_⟩
  intro A d ha
  exact mult A d ha integral (fun k e => val _ (out k e) (z₀ _))
    (fun e x => (initval e _ x).trans (hbase e x))
    (fun k e => (lin _ (out k e) (z₀ _)).2)
    (fun k e => (step k e).2.2 z₀ (hz k e))
end HodgeAtoms
