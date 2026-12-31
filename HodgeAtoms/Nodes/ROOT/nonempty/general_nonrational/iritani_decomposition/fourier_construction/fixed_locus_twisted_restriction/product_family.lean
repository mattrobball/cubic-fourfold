module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_corrected
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.corrected_exterior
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
set_option backward.isDefEq.respectTransparency false
local notation "Base(" G ")" => StackOver.ofSlice (G).val (G).property.1 (G).property.2
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

local notation "Λ" => Localization (equivariantChowDenominators.{0} 1)
local notation "Cap(" X ")" => Module.End Λ (LocalizedEquivariantChow X)

local notation "Idx" => (Fin 1 →₀ ℤ)
local notation "Wts(" A ")" => Idx → StackFiniteLocallyFreeModule (Base(A)).X
local notation "PB(" π "," B ")" => stackFiniteLocallyFree_pullback π B

set_option cleanup.letToHave false

/-- Choose the targets and evaluations coherently along all ordered arm
products. Every adjacent pair retains the corrected scalar formula. -/
theorem bigJFixed_product_family {m : ℕ} {I : Type}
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
    (u : ∀ k : ℕ, (Fin k → Fin m) → I) (v : Fin m → I)
    (p : ∀ k (e : Fin (k+1) → Fin m), StackOver.Hom (M (u (k+1) e)) (M (u k (fun i => e i.succ))))
    (q : ∀ k (e : Fin (k+1) → Fin m), StackOver.Hom (M (u (k+1) e)) (M (v (e 0))))
    (sq : ∀ k e, IsTwoCartesian (p k e).left (q k e).left
      (M (u k (fun i => e i.succ))).toBase (M (v (e 0))).toBase) :
    let State := fun i => Σ L : SmoothProjectiveComplexVariety, Σ dim : ℕ,
      Σ f : StackOver.Hom (M i) (schemeOverStack L.over),
      {ev : StackOver.Hom (Base(G i)) (schemeOverStack L.over) //
        SmoothOfRelativeDimension dim L.over.hom ∧
        ∀ x, (f.left.app ⟨op S₀⟩).toFunctor.obj x =
          (ev.left.app ⟨op S₀⟩).toFunctor.obj (((ρ i).left.app ⟨op S₀⟩).toFunctor.obj x)}
    ∀ (seed : ∀ e, State (u 0 e)) (arm : ∀ i, State (v i)),
    let Rel := fun k (e : Fin (k+1) → Fin m)
        (prev : State (u k (fun i => e i.succ))) (curr : State (u (k+1) e)) =>
      let x := u k (fun i => e i.succ)
      let c := v (e 0)
      let b := u (k+1) e
      let head := arm (e 0)
      let p₁ := p k e
      let p₂ := q k e
      let xy := sq k e
      let X := M x
      let hX := dm x
      let K := G x
      let hK := hg x
      let prK := pg x
      let MK := Y x
      let πK := π x
      let hcK := hc x
      let dK := δ x
      let hdK := hd x
      let ρK := ρ x
      let hρK := hρ x
      let f := prev.2.2.1
      let evK := prev.2.2.2.1
      let C := M c
      let hC := dm c
      let D' := G c
      let hD := hg c
      let prD := pg c
      let MD := Y c
      let πD := π c
      let hcD := hc c
      let dD := δ c
      let hdD := hd c
      let ρD := ρ c
      let hρD := hρ c
      let g := head.2.2.1
      let evD := head.2.2.2.1
      let hP := dm b
      let H := G b
      let hH := hg b
      let prH := pg b
      let MH := Y b
      let πH := π b
      let hcH := hc b
      let dH := δ b
      let hdH := hd b
      let ρH := ρ b
      let hρH := hρ b
      let test := curr.2.2.1
      let evH := curr.2.2.2.1
      let L₀ := prev.1
      let R₀ := head.1
      let T₀ := curr.1
      let L := L₀.over
      let R := R₀.over
      ∃ (l : T₀.over ⟶ L) (r : T₀.over ⟶ R),
        curr.2.1 = prev.2.1 + head.2.1 ∧ IsPullback l.left r.left L.hom R.hom ∧
        (∀ z, let t := ((evH.left.app ⟨op S₀⟩).toFunctor.obj
            ((ρH.left.app ⟨op S₀⟩).toFunctor.obj z)).down.as
          t ≫ l.left = ((f.left.app ⟨op S₀⟩).toFunctor.obj ((p₁.left.app ⟨op S₀⟩).toFunctor.obj z)).down.as ∧
          t ≫ r.left = ((g.left.app ⟨op S₀⟩).toFunctor.obj ((p₂.left.app ⟨op S₀⟩).toFunctor.obj z)).down.as) ∧
        (∀ V z, let t := ((test.left.app V).toFunctor.obj z).down.as
          t ≫ l.left = ((f.left.app V).toFunctor.obj ((p₁.left.app V).toFunctor.obj z)).down.as ∧
          t ≫ r.left = ((g.left.app V).toFunctor.obj ((p₂.left.app V).toFunctor.obj z)).down.as) ∧
      let T := T₀.over
      let pull := fun {X X' : Over S₀} (p : X ⟶ X') =>
        show OrdinaryCohomologyRing (ComplexPoint X') ℂ →ₐ[ℂ] OrdinaryCohomologyRing (ComplexPoint X) ℂ from
          ordinaryCohomologyPullback ℂ (complexAnalytification.map p).hom
      let cmpH := IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap T (𝟙 _)).hom
        (isHomeomorph_complexAlgebraicSpaceSchemeMap_id T)
      let rH := cmpH.symm.toContinuousMap.comp
        (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hH πH hcH evH).val).hom
      let cmpK := IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap L (𝟙 _)).hom
        (isHomeomorph_complexAlgebraicSpaceSchemeMap_id L)
      let rK := cmpK.symm.toContinuousMap.comp
        (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hK πK hcK evK).val).hom
      let cmpD := IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap R (𝟙 _)).hom
        (isHomeomorph_complexAlgebraicSpaceSchemeMap_id R)
      let rD := cmpD.symm.toContinuousMap.comp
        (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hD πD hcD evD).val).hom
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
      ∃ (U : Subalgebra Λ (Cap(ZH) × Cap(ZK))) (V : Subalgebra Λ (Cap(ZH) × Cap(ZD))),
        (∀ (E : StackFiniteLocallyFreeModule (Base(H)).X) (G : StackFiniteLocallyFreeModule (Base(K)).X)
          (n : ℕ), (∀ o t, (E.pullback o).rank t = n) → (∀ o t, (G.pullback o).rank t = n) →
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback ρH.left E) ≅
            stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback f₀.left
              (stackFiniteLocallyFree_pullback ρK.left G))) → ∀ k : ℕ,
          (localizedEquivariantChernCap ZH (stackFiniteLocallyFree_pullback
              (trivialActionQuotientProjection Tgrp H dH hdH).left E) k,
           localizedEquivariantChernCap ZK (stackFiniteLocallyFree_pullback
              (trivialActionQuotientProjection Tgrp K dK hdK).left G) k) ∈ U) ∧
        (∀ (E : StackFiniteLocallyFreeModule (Base(H)).X) (G : StackFiniteLocallyFreeModule (Base(D')).X)
          (n : ℕ), (∀ o t, (E.pullback o).rank t = n) → (∀ o t, (G.pullback o).rank t = n) →
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback ρH.left E) ≅
            stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g₀.left
              (stackFiniteLocallyFree_pullback ρD.left G))) → ∀ k : ℕ,
          (localizedEquivariantChernCap ZH (stackFiniteLocallyFree_pullback
              (trivialActionQuotientProjection Tgrp H dH hdH).left E) k,
           localizedEquivariantChernCap ZD (stackFiniteLocallyFree_pullback
              (trivialActionQuotientProjection Tgrp D' dD hdD).left G) k) ∈ V) ∧
      ∀ (pK : StackInGroupoids.Hom (Base(H)).X (Base(K)).X)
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
      ∀ α ∈ U, ∀ β ∈ V,
      Commute β.1 (eH (pk B₀) r₀) → Commute β.1 (eH (pk B₁) r₁) →
        ∀ (A : Polynomial (CohomologyRing L₀)) (B : Polynomial (CohomologyRing R₀)),
        let tH := (A.map (pull l).toRingHom * B.map (pull r).toRingHom).map
          (ordinaryCohomologyPullback ℂ rH).toRingHom
        let tK := A.map (ordinaryCohomologyPullback ℂ rK).toRingHom
        let tD := B.map (ordinaryCohomologyPullback ℂ rD).toRingHom
        bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj MH)
          (localizedTrivialActionBettiCycleClass 1 H hH prH πH hcH coeff
            (α.1 (β.1 z))) tH =
          bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj MK)
            (localizedTrivialActionBettiCycleClass 1 K hK prK πK hcK coeff (α.2 w)) tK *
           bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj MD)
            (localizedTrivialActionBettiCycleClass 1 D' hD prD πD hcD coeff (β.2 t)) tD
    ∃ out : ∀ k e, State (u k e), (∀ e, out 0 e = seed e) ∧
      ∀ k e, Rel k e (out k (fun i => e i.succ)) (out (k+1) e) := by
  intro State seed arm Rel
  have make (k : ℕ) (e : Fin (k+1) → Fin m) (prev : State (u k (fun i => e i.succ))) :
      ∃ curr, Rel k e prev curr := by
    let x := u k (fun i => e i.succ)
    let c := v (e 0)
    let b := u (k+1) e
    let head := arm (e 0)
    have := prev.2.2.2.2.1
    have := head.2.2.2.2.1
    obtain ⟨T,l,r,test,evH,ts,pb,heH,pts,ptsAll,U,V,hU,hV,h⟩ :=
      bigJFixed_product_corrected prev.1 head.1 prev.2.1 head.2.1 (dm x) (dm c) (dm b)
        (p k e) (q k e) (sq k e) prev.2.2.1 head.2.2.1 coeff
        (pr b) (G b) (hg b) (pg b) (π b) (hc b) (hd b) (ρ b) (hρ b) (eqv b)
        (pr x) (G x) (hg x) (pg x) (π x) (hc x) (hd x) (ρ x) (hρ x) prev.2.2.2.1 prev.2.2.2.2.2
        (pr c) (G c) (hg c) (pg c) (π c) (hc c) (hd c) (ρ c) (hρ c) head.2.2.2.1 head.2.2.2.2.2
    exact ⟨⟨T,_,test,evH,ts,heH⟩,l,r,rfl,pb,pts,ptsAll,U,V,hU,hV,h⟩
  let out := Nat.rec (motive := fun k => ∀ e, State (u k e)) seed
    (fun k prev e => (make k e (prev (fun i => e i.succ))).choose)
  exact ⟨out,fun _ => rfl,fun k e => (make k e (out k (fun i => e i.succ))).choose_spec⟩
end HodgeAtoms
