module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.corrected_weights
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.capped_word
public noncomputable section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack

universe u

set_option quotPrecheck false
local notation "Λ" => Localization (equivariantChowDenominators.{0} 1)
local notation "Cap" X:max => Module.End Λ (LocalizedEquivariantChow X)
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

local notation "Idx" => (Fin 1 →₀ ℤ)
local notation "Wts(" A ")" => Idx → StackFiniteLocallyFreeModule (OnBase A).X
local notation "PB(" π "," B ")" => stackFiniteLocallyFree_pullback π B
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry.Spaces
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Laur" => LaurentPolynomial ℂ
local notation "Poly(" A ")" => Polynomial (OrdinaryCohomologyRing A ℂ)
set_option quotPrecheck false
local notation "pb(" f ")" => (ordinaryCohomologyPullback ℂ f).toRingHom
local notation "Rep(" V ")" => StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj V)
local notation "pt(" f "," z ")" => (((Over.Hom.left f).app ⟨op S⟩).toFunctor.obj z).down.as
/-- The paired diagonal identity on raw lifts contracts the ordered
word on corrected cycles including the descendant operators. -/
theorem bigJFixed_matching_word
    (F G H : FppfSliceStack (Spec (CommRingCat.of ℂ)))
    (hF : IsSeparatedDMFiniteType (OnBase F)) (hG : IsSeparatedDMFiniteType (OnBase G))
    (hH : IsSeparatedDMFiniteType (OnBase H))
    {a : _} (ha : IsTorsorQuotientCoconeEvaluation (𝟙 T) F F
      (trivialCoherentAction (yonedaGrp.obj T) F.val) (𝟙 _) a)
    {b : _} (hb : IsTorsorQuotientCoconeEvaluation (𝟙 T) G G
      (trivialCoherentAction (yonedaGrp.obj T) G.val) (𝟙 _) b)
    {c : _} (hc : IsTorsorQuotientCoconeEvaluation (𝟙 T) H H
      (trivialCoherentAction (yonedaGrp.obj T) H.val) (𝟙 _) c)
    (p : StackInGroupoids.Hom (OnBase F).X (OnBase G).X)
    (q : StackInGroupoids.Hom (OnBase F).X (OnBase H).X)
    (B₁ B₀ : Wts(G)) (C₁ C₀ : Wts(H))
    (b₁ b₀ c₁ c₀ : Idx → ℕ)
    (hB₁ : ∀ i x, ∀ t : x.base, ((B₁ i).pullback x).rank t = b₁ i)
    (hB₀ : ∀ i x, ∀ t : x.base, ((B₀ i).pullback x).rank t = b₀ i)
    (hC₁ : ∀ i x, ∀ t : x.base, ((C₁ i).pullback x).rank t = c₁ i)
    (hC₀ : ∀ i x, ∀ t : x.base, ((C₀ i).pullback x).rank t = c₀ i)
    (L : List Idx) (hL : 0 ∉ L) :
    let χ := fun i : Idx =>
      Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i)
    let X := trivialEquivariantDMStack F hF 1
    let πF := (trivialActionQuotientProjection T F a ha).left
    let eF := fun (B : Wts(F)) (ρ : Idx → ℕ) =>
      (L.map fun i => localizedEquivariantChowCap X
        (characterWeightEulerFactor X (PB(πF, B i)) (ρ i) (χ i))).prod
    let Y := trivialEquivariantDMStack G hG 1
    let πG := (trivialActionQuotientProjection T G b hb).left
    let eG := fun (B : Wts(G)) (ρ : Idx → ℕ) =>
      (L.map fun i => localizedEquivariantChowCap Y
        (characterWeightEulerFactor Y (PB(πG, B i)) (ρ i) (χ i))).prod
    let Z := trivialEquivariantDMStack H hH 1
    let πH := (trivialActionQuotientProjection T H c hc).left
    let eH := fun (B : Wts(H)) (ρ : Idx → ℕ) =>
      (L.map fun i => localizedEquivariantChowCap Z
        (characterWeightEulerFactor Z (PB(πH, B i)) (ρ i) (χ i))).prod
    let P := fun (B : Wts(G)) i => PB(p,B i)
    let Q := fun (C : Wts(H)) i => PB(q,C i)
    ∀ (U : Subalgebra Λ (Cap X × Cap Y)) (V : Subalgebra Λ (Cap X × Cap Z)),
    (∀ (B : StackFiniteLocallyFreeModule (OnBase G).X) (d : ℕ),
      (∀ x, ∀ t : x.base, (B.pullback x).rank t = d) → ∀ j : ℕ,
      (localizedEquivariantChernCap X (PB(πF, PB(p,B))) j,
       localizedEquivariantChernCap Y (PB(πG,B)) j) ∈ U) →
    (∀ (B : StackFiniteLocallyFreeModule (OnBase H).X) (d : ℕ),
      (∀ x, ∀ t : x.base, (B.pullback x).rank t = d) → ∀ j : ℕ,
      (localizedEquivariantChernCap X (PB(πF, PB(q,B))) j,
       localizedEquivariantChernCap Z (PB(πH,B)) j) ∈ V) →
    ∀ (x z : LocalizedEquivariantChow X) (y w : LocalizedEquivariantChow Y)
      (t s : LocalizedEquivariantChow Z),
    (eF (Q C₀) c₀ * eF (P B₀) b₀) z = (eF (Q C₁) c₁ * eF (P B₁) b₁) x →
    eG B₀ b₀ w = eG B₁ b₁ y → eH C₀ c₀ s = eH C₁ c₁ t →
    ∀ A ∈ U, ∀ D ∈ V,
    Commute D.1 (eF (P B₀) b₀) → Commute D.1 (eF (P B₁) b₁) →
    ∀ {Y₀ W R : Over S} {n slots : ℕ} {I : Type} [Fintype I] (deg : I → ℕ)
      (u : Fin n ↪ Fin slots) (v : List I) (l : Fin n), l.val = v.length →
    ∀ (L₀ : Fin n → Over S) (r : W ⟶ R) (o : W ⟶ L₀ l) (b' : R ⟶ Y₀)
      {MH MD : Over (AlgSpace.ofScheme.obj S)}
      (mH : StackOver.Hom (OnBase F) (StackOver.ofAlgSpace MH))
      (hcH : coarseModuliSpaceDMStack (OnBase F) hF.1 hF.2.1 hF.2.2 MH.left mH.left)
      (mD : StackOver.Hom (OnBase H) (StackOver.ofAlgSpace MD))
      (hcD : coarseModuliSpaceDMStack (OnBase H) hH.1 hH.2.1 hH.2.2 MD.left mD.left)
      (h : StackOver.Hom (OnBase F) Rep(W)) (g : StackOver.Hom (OnBase H) Rep(R))
      (cH : Fin slots → StackOver.Hom (OnBase F) Rep(Y₀)) (cD : Fin slots → StackOver.Hom (OnBase H) Rep(Y₀))
      (pr : Fin slots → (R ⟶ Y₀)),
    (∀ i z, pt(h,z) ≫ r.left ≫ (pr i).left = pt(cH i,z)) →
    (∀ i z, pt(g,z) ≫ (pr i).left = pt(cD i,z)) →
    (∀ z, pt(g,z) ≫ b'.left = pt(cD (u l),z)) →
    let K := complexAlgebraicSpaceRealization.obj MH
    let B := complexAlgebraicSpaceRealization.obj MD
    let eh := fun (Z : Over S) (f : StackOver.Hom (OnBase F) Rep(Z)) =>
      (IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap Z (𝟙 _)).hom
        (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Z)).symm.toContinuousMap.comp
        (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hF mH hcH f).val).hom
    let ed := fun (Z : Over S) (f : StackOver.Hom (OnBase H) Rep(Z)) =>
      (IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap Z (𝟙 _)).hom
        (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Z)).symm.toContinuousMap.comp
        (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hH mD hcD f).val).hom
    ∀ (vals : ∀ j, Poly(ComplexPoint (L₀ j))) (xH : Fin n → Poly(K)) (xD : Fin n → Poly(B)),
    (∃ f : StackOver.Hom (OnBase F) Rep(L₀ l), (∀ z, pt(h,z) ≫ o.left = pt(f,z)) ∧
      xH l = (vals l).map pb(eh (L₀ l) f)) →
    (∀ j, l < j → ∃ (q : R ⟶ L₀ j) (f : StackOver.Hom (OnBase F) Rep(L₀ j)) (t : StackOver.Hom (OnBase H) Rep(L₀ j)),
      (∀ z, pt(h,z) ≫ r.left ≫ q.left = pt(f,z)) ∧ (∀ z, pt(g,z) ≫ q.left = pt(t,z)) ∧
      xH j = (vals j).map pb(eh (L₀ j) f) ∧ xD j = (vals j).map pb(ed (L₀ j) t)) →
    ∀ (free : Fin slots → Poly(ComplexPoint Y₀)) (dual : I → OrdinaryCohomologyRing (ComplexPoint Y₀) ℂ)
      (ev : LocalizedEquivariantChow X → Poly(K) → Laur)
      (tail : LocalizedEquivariantChow Z → Poly(B) → Laur)
      (arm : LocalizedEquivariantChow Y → I → Laur),
    (∀ α ∈ U, ∀ β ∈ V, ∀ a₁ a₂ : Poly(ComplexPoint R),
      ev (α.1 (β.1 x)) ((a₁.map pb(Point.continuousMap r) * (vals l).map pb(Point.continuousMap o) *
        a₂.map pb(Point.continuousMap r)).map pb(eh W h)) =
        ∑ i, (-1 : ℤ)^deg i • (arm (α.2 y) i *
          tail (β.2 t) ((a₁ * Polynomial.C (ordinaryCohomologyPullback ℂ (Point.continuousMap b') (dual i)) *
            a₂).map pb(ed R g)))) →
    let wordH : Fin slots → Poly(K) := Function.extend u
      (fun j : Fin n => Option.elim (getElem? v j.val) (xH j) (fun i =>
        Polynomial.C (ordinaryCohomologyPullback ℂ (eh Y₀ (cH (u j))) (dual i))))
      (fun i => (free i).map pb(eh Y₀ (cH i)))
    let wordD : I → Fin slots → Poly(B) := fun i : I => Function.extend u
      (fun j : Fin n => Option.elim (getElem? (v ++ [i]) j.val) (xD j) (fun z =>
        Polynomial.C (ordinaryCohomologyPullback ℂ (ed Y₀ (cD (u j))) (dual z))))
      (fun j => (free j).map pb(ed Y₀ (cD j)))
    ev (A.1 (D.1 z)) (List.ofFn wordH).prod =
      ∑ i, (-1 : ℤ)^deg i • (arm (A.2 w) i * tail (D.2 s) (List.ofFn (wordD i)).prod) := by
  intro χ X πF eF Y πG eG Z πH eH P Q U V hU hV x z y w t s hz hw hs A hA D hD hd₀ hd₁
    Y₀ W R n slots I _ deg u v l hl L₀ r o b' MH MD mH hcH mD hcD h g cH cD pr hpH hpD he
    K B eh ed vals xH xD hx hxy free dual ev tail arm diag wordH wordD
  obtain ⟨α,hα,β,hβ,eq₁,eq₂,eq₃⟩ := bigJFixed_corrected_weights F G H hF hG hH ha hb hc
    p q B₁ B₀ C₁ C₀ b₁ b₀ c₁ c₀ hB₁ hB₀ hC₁ hC₀ L hL U V hU hV x z y w t s hz hw hs
    A hA D hD hd₀ hd₁
  have raw := diag α hα β hβ
  rw [eq₁,eq₂,eq₃] at raw
  exact bigJFixed_capped_word deg u v l hl L₀ r o b' hF hH mH hcH mD hcD h g cH cD pr
    hpH hpD he vals xH xD hx hxy free dual (ev (A.1 (D.1 z))) (tail (D.2 s)) (arm (A.2 w)) raw

end HodgeAtoms
