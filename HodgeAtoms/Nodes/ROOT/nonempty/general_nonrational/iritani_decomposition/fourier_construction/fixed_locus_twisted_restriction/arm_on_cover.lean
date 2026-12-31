module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_reweight
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_padding
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.corrected_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_common
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_lines
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_embedding
public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry.Spaces
open scoped TensorProduct Bicategory MonObj Pseudofunctor.StrongTrans BigOperators

namespace HodgeAtoms
open Stack TauCeti.AlgebraicGeometry
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Base(" F ")" => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Laur" => LaurentPolynomial ℂ
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

local notation "Λ" => Localization (equivariantChowDenominators.{0} 1)
local notation "Cap(" X ")" => Module.End Λ (LocalizedEquivariantChow X)



local notation "Wt" => ULift.{0} (Fin 1) →₀ ℤ
local notation "ch" => TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)

local notation "Idx" => (Fin 1 →₀ ℤ)
set_option cleanup.letToHave false in
/-- On a connected arm the common isogeny simultaneously transports
the moving weights, the marked lines and every signed Betti integral. -/
theorem bigJFixed_arm_on_cover (G : FppfSliceStack S) (hG : IsSeparatedDMFiniteType (Base(G)))
    [ConnectedSpace (StackPoints (Base(G)).X)]
    (hproper : dmFiniteTypeProperStacks.IsProperStack (Base(G)))
    {M : Over (AlgSpace.ofScheme.obj S)} (π : StackOver.Hom (Base(G)) (StackOver.ofAlgSpace M))
    (hc : coarseModuliSpaceDMStack (Base(G)) hG.1 hG.2.1 hG.2.2 M.left π.left)
    (c e : Λ →+* Laur) (ρ : T' ⟶ T') (hρ : TauCeti.GroupScheme.IsIsogeny ρ)
    (χ χ' : Wt) (hχ : ρ ≫ ch χ = ch χ')
    (hc₀ : c (algebraMap _ Λ (equivariantChowCharacterGenerator (r := 1) χ)) = LaurentPolynomial.T 1)
    (he₀ : e (algebraMap _ Λ (equivariantChowCharacterGenerator (r := 1) χ')) = LaurentPolynomial.T 1)
    {desc : _} (hd : IsTorsorQuotientCoconeEvaluation (𝟙 T') G G
      (trivialCoherentAction (yonedaGrp.obj T') G.val) (𝟙 _) desc) :
    let X := trivialEquivariantDMStack G hG 1
    let lift := fun n (x : rationalChowGroup (Base(G)).X n) =>
      localizedHomogeneousChowClass X n (trivialEquivariantChowLift 1 G hG hd n x)
    let z := localizedTrivialActionBettiCycleClass 1 G hG hproper π hc
    let pull := stackFiniteLocallyFree_pullback (trivialActionQuotientProjection T' G desc hd).left
    let eu := fun B d w => localizedEquivariantChowCap X (characterWeightEulerFactor X (pull B) d w)
    let wt := fun i : Idx => Finsupp.embDomain
      (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i)
    let prod := fun (L : List Idx) (B : Idx → StackFiniteLocallyFreeModule (Base(G)).X) (r : Idx → ℕ) =>
      (L.map fun i => eu (B i) (r i) (wt i)).prod
    ∀ (L : List Idx) (_ : 0 ∉ L)
      (B₀ B₁ : Idx → StackFiniteLocallyFreeModule (Base(G)).X) (r₀ r₁ : Idx → ℕ)
      (_ : ∀ i x t, ((B₀ i).pullback x).rank t = r₀ i)
      (_ : ∀ i x t, ((B₁ i).pullback x).rank t = r₁ i),
    (∀ i ∉ L, r₀ i = 0 ∧ r₁ i = 0) →
    ∀ (n : ℤ) (ξ : rationalChowGroup (Base(G)).X n) (y : LocalizedEquivariantChow X),
    (∀ l, l.Nodup → 0 ∉ l → L ⊆ l → prod l B₀ r₀ y = prod l B₁ r₁ (lift n ξ)) →
    let q := (stackActionQuotientForget T' G (trivialCoherentAction (yonedaGrp.obj T') G.val)).left
    let twist := fun V a => stackFiniteLocallyFree_tensor V (stackFiniteLocallyFree_pullback q
      (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).symm a))
    ∀ {m : ℕ} (M : Fin (m+1) → StackFiniteLocallyFreeModule
        (stackActionQuotient T' G (trivialCoherentAction (yonedaGrp.obj T') G.val)).X),
    (∀ i y t, ((M i).pullback y).rank t = 1) →
    ¬ IsNilpotent (localizedEquivariantChernCap X (M (Fin.last m)) 1) →
    ∀ (ψ : Cap(X)ˣ), ↑ψ = localizedEquivariantChernCap X (M (Fin.last m)) 1 →
    ∃ (s : Idx ↪ Idx), s 0 = 0 ∧ (∀ i, ρ ≫ ch (wt i) = ch (wt (s i))) ∧
    ∃ (B : Fin (m+1) → StackFiniteLocallyFreeModule (Base(G)).X) (a b : Fin (m+1) → Wt)
      (κ : Fin 1 →₀ ℤ),
      (∀ i y t, ((B i).pullback y).rank t = 1) ∧
      a (Fin.last m) ≠ 0 ∧ (∀ i, ρ ≫ ch (a i) = ch (b i)) ∧ b (Fin.last m) ≠ 0 ∧ κ ≠ 0 ∧
      Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) κ = b (Fin.last m) ∧
      (∀ i, Nonempty ((M i).carrier ≅ (stackFiniteLocallyFree_tensor
        (stackFiniteLocallyFree_pullback (trivialActionQuotientProjection T' G desc hd).left (B i))
        (stackFiniteLocallyFree_pullback
          (stackActionQuotientForget T' G (trivialCoherentAction (yonedaGrp.obj T') G.val)).left
          (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).symm (a i)))).carrier)) ∧
      (∀ i y t, ((twist (pull (B i)) (b i)).pullback y).rank t = 1) ∧
      let N := fun i => twist (pull (B i)) (b i)
      (∀ i, localizedEquivariantChernCap X (N i) 1 = eu (B i) 1 (b i)) ∧
    let C₀ := Function.extend s B₀ (fun _ => stackFiniteLocallyFree_zero _)
    let C₁ := Function.extend s B₁ (fun _ => stackFiniteLocallyFree_zero _)
    let d₀ := Function.extend s r₀ (fun _ => 0)
    let d₁ := Function.extend s r₁ (fun _ => 0)
    0 ∉ L.map s ∧ (∀ i ∉ L.map s, d₀ i = 0 ∧ d₁ i = 0) ∧
    ∀ (U : List Idx), U.Nodup → 0 ∉ U → L.map s ⊆ U →
    (∀ i x t, ((C₀ i).pullback x).rank t = d₀ i) ∧
    (∀ i x t, ((C₁ i).pullback x).rank t = d₁ i) ∧
    ∃ y' : LocalizedEquivariantChow X, prod U C₀ d₀ y' = prod U C₁ d₁ (lift n ξ) ∧
    ∀ (ψ' : Cap(X)ˣ), ↑ψ' = localizedEquivariantChernCap X (N (Fin.last m)) 1 →
    ∀ (k : Fin m → ℕ) (t : ℕ),
    let word := fun (f : Fin (m+1) → Cap(X)) (x : Cap(X)ˣ) =>
      (-1 : Cap(X))^(t+1) * (↑(x ^ (-(t : ℤ) - 1)) : Cap(X)) *
      (List.ofFn fun i : Fin m => f i.castSucc ^ k i).reverse.prod
    z c (word (fun i => localizedEquivariantChernCap X (M i) 1) ψ y) =
      z e (word (fun i => localizedEquivariantChernCap X (N i) 1) ψ' y') := by
  intro X lift z pull eu wt prod L hL B₀ B₁ r₀ r₁ h₀ h₁ supp n ξ y hy q twist m M rank hn ψ hψ
  obtain ⟨s,s0,hs⟩ := bigJFixed_weight_embedding ρ hρ
  obtain ⟨B,a,b,κ,hr,ha,he,hb,hk,hκ,iso,ht,ca,cb⟩ :=
    bigJFixed_arm_lines G hG hd ρ hρ M rank hn
  have h := bigJFixed_arm_common G hG hproper π hc c e ρ hρ χ χ' hχ hc₀ he₀ hd
    s s0 hs L hL B₀ B₁ r₀ r₁ h₀ h₁ supp n ξ y hy
  refine ⟨s,s0,hs,B,a,b,κ,hr,ha,he,hb,hk,hκ,iso,ht,cb,h.1,h.2.1,?_⟩
  intro U nd nz sub
  obtain ⟨r,r',y',eq,rel⟩ := h.2.2 U nd nz sub
  refine ⟨r,r',y',eq,?_⟩
  intro ψ' hψ' k t word
  have ea : (fun i => localizedEquivariantChernCap X (M i) 1) = fun i => eu (B i) 1 (a i) := funext ca
  have eb : (fun i => localizedEquivariantChernCap X (twist (pull (B i)) (b i)) 1) =
      fun i => eu (B i) 1 (b i) := funext cb
  rw [ea, eb]
  exact rel B hr a b ha he ψ ψ' (hψ.trans (ca _)) (hψ'.trans (cb _)) k t
end HodgeAtoms
