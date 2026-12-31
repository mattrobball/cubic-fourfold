module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_polynomial.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.even_test
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.polynomial_pull_parity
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

/-- The same projections work for every system of corrected cycles and
matched descendant operators. Evaluation on each chosen target is additive,
even, and multiplicative on exterior tests. -/
theorem bigJFixed_product_values {m : ℕ} {I : Type}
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
      let c := v (e 0)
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
    (∀ i (a : State i) z, (∀ P Q, val i a z (P+Q) = val i a z P + val i a z Q) ∧
      ∀ P, val i a z (P.map θ(ComplexPoint a.1.over)) = val i a z P) ∧
    ∃ (out : ∀ k e, State (u k e))
      (l : ∀ k (e : Fin (k+1) → Fin m), (out (k+1) e).1.over ⟶ (out k (fun j => e j.succ)).1.over)
      (r : ∀ k (e : Fin (k+1) → Fin m), (out (k+1) e).1.over ⟶ (arm (e 0)).1.over),
      (∀ e, out 0 e = seed e) ∧
      ∀ k (e : Fin (k+1) → Fin m),
      let t := fun j : Fin k => e j.succ
      let a := out (k+1) e
      let b := out k t
      let c := arm (e 0)
      IsPullback (l k e).left (r k e).left b.1.over.hom c.1.over.hom ∧
      (∀ V z, let y := (pt(a.2.2.1,V).obj z).down.as
        y ≫ (l k e).left = (pt(b.2.2.1,V).obj (pt(p k e,V).obj z)).down.as ∧
        y ≫ (r k e).left = (pt(c.2.2.1,V).obj (pt(q k e,V).obj z)).down.as) ∧
      ∀ z₀, Valid z₀ k e →
      ∀ (P : Polynomial (CohomologyRing b.1)) (Q : Polynomial (CohomologyRing c.1)),
        val _ a (z₀ _) (P.map (ordinaryCohomologyPullback ℂ (complexAnalytification.map (l k e)).hom).toRingHom *
          Q.map (ordinaryCohomologyPullback ℂ (complexAnalytification.map (r k e)).hom).toRingHom) =
        val _ b (z₀ _) P * val _ c (z₀ _) Q := by
  intro State seed arm Z val Valid
  constructor
  · intro i a z
    let T := a.1.over
    let cmp := IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap T (𝟙 _)).hom
      (isHomeomorph_complexAlgebraicSpaceSchemeMap_id T)
    let r := cmp.symm.toContinuousMap.comp (complexAlgebraicSpaceRealization.map
      (coarseModuliFactorOver (hg i) (π i) (hc i) a.2.2.2.1).val).hom
    let f := bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj (Y i))
      (localizedTrivialActionBettiCycleClass 1 (G i) (hg i) (pg i) (π i) (hc i) coeff z)
    constructor
    · intro P Q
      exact (congrArg f (Polynomial.map_add (p := P) (q := Q) (ordinaryCohomologyPullback ℂ r).toRingHom)).trans
        ((bigJFixed_component_polynomial _ _).1 _ _)
    · intro P
      exact (congrArg f (bigJFixed_polynomial_pull_parity r P).1).trans
        (bigJFixed_even_test (G i) (hg i) (pg i) (π i) (hc i) coeff z _)
  obtain ⟨out,base,rel⟩ := bigJFixed_product_family M dm pr G hg pg π hc hd ρ hρ eqv coeff
    u v p q sq seed arm
  let l := fun k e => (rel k e).choose
  let r := fun k e => (rel k e).choose_spec.choose
  refine ⟨out,l,r,base,?_⟩
  intro k e t a b c
  obtain ⟨_,pb,_,pts,U,V,hU,hV,h⟩ := (rel k e).choose_spec.choose_spec
  refine ⟨pb,pts,?_⟩
  intro z₀ hv P Q
  refine hv _ ?_
  intro pK pD cpK cpD B₁ B₀ C₁ C₀ r₁ r₀ s₁ s₀ hB₁ hB₀ hC₁ hC₀ list hlist
    χ projH eH projK eK projD eD pk pd i j z w y hz hw hy α β hpair hd₀ hd₁ eq₁ eq₂ eq₃
  obtain ⟨hα,hβ⟩ := hpair U V hU hV
  rw [eq₁,eq₂,eq₃]
  exact h pK pD cpK cpD B₁ B₀ C₁ C₀ r₁ r₀ s₁ s₀ hB₁ hB₀ hC₁ hC₀ list hlist
    i j z w y hz hw hy α hα β hβ hd₀ hd₁ P Q
end HodgeAtoms
