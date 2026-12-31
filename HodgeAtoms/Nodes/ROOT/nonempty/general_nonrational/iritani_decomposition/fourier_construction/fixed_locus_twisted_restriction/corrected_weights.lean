module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.match_weights
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.corrected_pair
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_euler_cap_independent.factor_commute
public noncomputable section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack

universe u
variable {k : Type u} [Field k] {r : ℕ}
set_option quotPrecheck false
local notation "Λ" => Localization (equivariantChowDenominators r)
local notation "Cap" X:max => Module.End Λ (LocalizedEquivariantChow X)
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "T" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

local notation "Idx" => (Fin r →₀ ℤ)
local notation "Wts(" A ")" => Idx → StackFiniteLocallyFreeModule (OnBase A).X
local notation "PB(" π "," B ")" => stackFiniteLocallyFree_pullback π B
set_option backward.isDefEq.respectTransparency false

/-- After splitting the weight terms into the projected head and tail,
the paired Chern algebras carry the corrected descendant cycles. -/
theorem bigJFixed_corrected_weights
    (F G H : FppfSliceStack (Spec (CommRingCat.of k)))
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
      Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin r ↪ ULift.{u} (Fin r)) (-i)
    let X := trivialEquivariantDMStack F hF r
    let πF := (trivialActionQuotientProjection T F a ha).left
    let eF := fun (B : Wts(F)) (ρ : Idx → ℕ) =>
      (L.map fun i => localizedEquivariantChowCap X
        (characterWeightEulerFactor X (PB(πF, B i)) (ρ i) (χ i))).prod
    let Y := trivialEquivariantDMStack G hG r
    let πG := (trivialActionQuotientProjection T G b hb).left
    let eG := fun (B : Wts(G)) (ρ : Idx → ℕ) =>
      (L.map fun i => localizedEquivariantChowCap Y
        (characterWeightEulerFactor Y (PB(πG, B i)) (ρ i) (χ i))).prod
    let Z := trivialEquivariantDMStack H hH r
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
    ∃ α ∈ U, ∃ β ∈ V, α.1 (β.1 x) = A.1 (D.1 z) ∧ α.2 y = A.2 w ∧ β.2 t = D.2 s := by
  intro χ X πF eF Y πG eG Z πH eH P Q U V hU hV x z y w t s hz hw hs A hA D hD hd₀ hd₁
  have comm (C : Wts(H)) (d : Idx → ℕ) (hr : ∀ i o, ∀ t : o.base, ((C i).pullback o).rank t = d i) :
      Commute (eF (Q C) d) (eF (P B₁) b₁) := by
    refine Commute.list_prod_left _ _ fun a ha => Commute.list_prod_right _ _ fun b hb => ?_
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
    exact commute_localizedEquivariantChowCap_characterWeightEulerFactor X _ _
      (stackFiniteLocallyFree_pullback_rank πF _ _ (stackFiniteLocallyFree_pullback_rank q _ _ (hr i)))
      (stackFiniteLocallyFree_pullback_rank πF _ _ (stackFiniteLocallyFree_pullback_rank p _ _ (hB₁ j))) _ _ _ _
  rw [(comm C₁ c₁ hC₁).eq] at hz
  obtain ⟨uB,vB,huB,hvB,_,invB⟩ :=
    bigJFixed_match_weights F G hF hG ha hb (P B₀) B₀ b₀
      (fun l => stackFiniteLocallyFree_pullback_rank p _ _ (hB₀ l)) hB₀ U L hL
      (fun l _ j _ => hU _ _ (hB₀ l) j)
  obtain ⟨_,_,h₁,h₂,mB₁,_⟩ :=
    bigJFixed_match_weights F G hF hG ha hb (P B₁) B₁ b₁
      (fun l => stackFiniteLocallyFree_pullback_rank p _ _ (hB₁ l)) hB₁ U L hL
      (fun l _ j _ => hU _ _ (hB₁ l) j)
  obtain ⟨uC,vC,huC,hvC,_,invC⟩ :=
    bigJFixed_match_weights F H hF hH ha hc (Q C₀) C₀ c₀
      (fun l => stackFiniteLocallyFree_pullback_rank q _ _ (hC₀ l)) hC₀ V L hL
      (fun l _ j _ => hV _ _ (hC₀ l) j)
  obtain ⟨_,_,h₃,h₄,mC₁,_⟩ :=
    bigJFixed_match_weights F H hF hH ha hc (Q C₁) C₁ c₁
      (fun l => stackFiniteLocallyFree_pullback_rank q _ _ (hC₁ l)) hC₁ V L hL
      (fun l _ j _ => hV _ _ (hC₁ l) j)
  rw [h₁,h₂] at mB₁
  rw [h₃,h₄] at mC₁
  refine bigJFixed_corrected_pair U V uB vB uC vC (eF (P B₁) b₁) (eG B₁ b₁)
    (eF (Q C₁) c₁) (eH C₁ c₁) invB invC mB₁ mC₁ x z y w t s ?_ ?_ ?_ A D hA hD ?_ ?_ hd₁
  · rw [huC,huB]
    exact hz
  · rw [hvB]
    exact hw
  · rw [hvC]
    exact hs
  · rw [huC]
    exact comm C₀ c₀ hC₀
  · rw [huB]
    exact hd₀

end HodgeAtoms
