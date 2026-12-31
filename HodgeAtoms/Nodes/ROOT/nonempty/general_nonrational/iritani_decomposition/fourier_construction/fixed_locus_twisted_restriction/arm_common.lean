module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_reweight
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_padding
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.corrected_lift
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
/-- Extend the two weight bundles to the common character lattice and
correct the same cycle there, preserving all signed marked evaluations. -/
theorem bigJFixed_arm_common (G : FppfSliceStack S) (hG : IsSeparatedDMFiniteType (Base(G)))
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
    ∀ (s : Idx ↪ Idx) (_ : s 0 = 0) (_ : ∀ i, ρ ≫ ch (wt i) = ch (wt (s i)))
      (L : List Idx) (_ : 0 ∉ L)
      (B₀ B₁ : Idx → StackFiniteLocallyFreeModule (Base(G)).X) (r₀ r₁ : Idx → ℕ)
      (_ : ∀ i x t, ((B₀ i).pullback x).rank t = r₀ i)
      (_ : ∀ i x t, ((B₁ i).pullback x).rank t = r₁ i),
    (∀ i ∉ L, r₀ i = 0 ∧ r₁ i = 0) →
    ∀ (n : ℤ) (ξ : rationalChowGroup (Base(G)).X n) (y : LocalizedEquivariantChow X),
    (∀ l, l.Nodup → 0 ∉ l → L ⊆ l → prod l B₀ r₀ y = prod l B₁ r₁ (lift n ξ)) →
    let C₀ := Function.extend s B₀ (fun _ => stackFiniteLocallyFree_zero _)
    let C₁ := Function.extend s B₁ (fun _ => stackFiniteLocallyFree_zero _)
    let d₀ := Function.extend s r₀ (fun _ => 0)
    let d₁ := Function.extend s r₁ (fun _ => 0)
    0 ∉ L.map s ∧ (∀ i ∉ L.map s, d₀ i = 0 ∧ d₁ i = 0) ∧
    ∀ (U : List Idx), U.Nodup → 0 ∉ U → L.map s ⊆ U →
    (∀ i x t, ((C₀ i).pullback x).rank t = d₀ i) ∧
    (∀ i x t, ((C₁ i).pullback x).rank t = d₁ i) ∧
    ∃ y' : LocalizedEquivariantChow X, prod U C₀ d₀ y' = prod U C₁ d₁ (lift n ξ) ∧
    ∀ {m : ℕ} (M : Fin (m+1) → StackFiniteLocallyFreeModule (Base(G)).X)
      (_ : ∀ i x t, ((M i).pullback x).rank t = 1) (u v : Fin (m+1) → Wt)
      (_ : u (Fin.last m) ≠ 0) (_ : ∀ i, ρ ≫ ch (u i) = ch (v i))
      (ψ ψ' : Cap(X)ˣ),
    ↑ψ = eu (M (Fin.last m)) 1 (u (Fin.last m)) →
    ↑ψ' = eu (M (Fin.last m)) 1 (v (Fin.last m)) →
    ∀ (k : Fin m → ℕ) (t : ℕ),
    let word := fun (w : Fin (m+1) → Wt) (x : Cap(X)ˣ) =>
      (-1 : Cap(X))^(t+1) * (↑(x ^ (-(t : ℤ) - 1)) : Cap(X)) *
      (List.ofFn fun i : Fin m => eu (M i.castSucc) 1 (w i.castSucc) ^ k i).reverse.prod
    z c (word u ψ y) = z e (word v ψ' y') := by
  intro X lift z pull eu wt prod s s0 hs L hL B₀ B₁ r₀ r₁ h₀ h₁ supp n ξ y hy C₀ C₁ d₀ d₁
  refine ⟨fun h => hL ?_,?_,?_⟩
  · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
    exact s.injective (he.trans s0.symm) ▸ hi
  · intro i hi
    unfold d₀ d₁
    by_cases h : ∃ j, s j = i
    · obtain ⟨j,rfl⟩ := h
      rw [s.injective.extend_apply,s.injective.extend_apply]
      exact supp j fun h => hi (List.mem_map.mpr ⟨j,h,rfl⟩)
    rw [Function.extend_apply' _ _ _ h,Function.extend_apply' _ _ _ h]
    exact ⟨rfl,rfl⟩
  intro U hn nz sub
  obtain ⟨l,hl,hnz,hsub,pad⟩ := bigJFixed_cap_padding s s0 L U hn nz sub
  have a := pad X (trivialActionQuotientProjection T' G desc hd).left B₀ r₀ h₀
  have b := pad X (trivialActionQuotientProjection T' G desc hd).left B₁ r₁ h₁
  obtain ⟨y',heq⟩ := (bigJFixed_weight_product_unit G hG hd U nz C₀ d₀ a.1).2 (prod U C₁ d₁ (lift n ξ))
  refine ⟨a.1,b.1,y',heq,?_⟩
  intro m N hN u v hu huv ψ ψ' hψ hψ' k t word
  have ne (i) (hi : i ∈ l) : wt i ≠ 0 := by
    have h : i ≠ 0 := by rintro rfl; exact hnz hi
    simpa [wt] using h
  have old := hy l hl hnz hsub
  have new := (DFunLike.congr_fun a.2.symm y').trans (heq.trans (DFunLike.congr_fun b.2 (lift n ξ)))
  have rel := bigJFixed_arm_reweight G hG hproper π hc c e ρ hρ χ χ' hχ hc₀ he₀ hd
    l wt (wt ∘ s) ne (fun i _ => hs i) B₀ B₁ r₀ r₁ h₀ h₁ n ξ y y' old new
    N hN u v hu huv ψ ψ' hψ hψ' k (-(t : ℤ) - 1)
  unfold word
  rw [neg_one_pow_eq_ite]
  split
  · simp only [one_mul]; exact rel
  · simp only [neg_mul,one_mul,LinearMap.neg_apply,map_neg]
    exact congrArg Neg.neg rel
end HodgeAtoms
