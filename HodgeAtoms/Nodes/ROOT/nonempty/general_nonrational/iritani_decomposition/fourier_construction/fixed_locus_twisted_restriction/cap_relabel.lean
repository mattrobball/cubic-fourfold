module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_paired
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

/-- Reweight a corrected lift and its entire marked word before Betti evaluation. -/
theorem bigJFixed_cap_relabel (G : FppfSliceStack S) (hG : IsSeparatedDMFiniteType (Base(G)))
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
    let w := fun i : Fin 1 →₀ ℤ => Finsupp.embDomain
      (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i)
    ∀ (s : (Fin 1 →₀ ℤ) ↪ (Fin 1 →₀ ℤ)) (_ : ∀ i, ρ ≫ ch (w i) = ch (w (s i)))
      (L : List (Fin 1 →₀ ℤ)) (_ : 0 ∉ L)
      (B₁ B₀ : (Fin 1 →₀ ℤ) → StackFiniteLocallyFreeModule (Base(G)).X)
      (c₁ c₀ : (Fin 1 →₀ ℤ) → ℕ)
      (_ : ∀ i x, ∀ t : x.base, ((B₁ i).pullback x).rank t = c₁ i)
      (_ : ∀ i x, ∀ t : x.base, ((B₀ i).pullback x).rank t = c₀ i),
    let eu := fun E d a => localizedEquivariantChowCap X (characterWeightEulerFactor X (pull E) d a)
    let p := fun (B : (Fin 1 →₀ ℤ) → StackFiniteLocallyFreeModule (Base(G)).X)
      (r : (Fin 1 →₀ ℤ) → ℕ) (a : (Fin 1 →₀ ℤ) → Wt) => (L.map fun i => eu (B i) (r i) (a i)).prod
    ∀ {b : ℕ} (m m' : Fin b → Cap(X)) (k : Fin b → ℕ),
    (∀ i, ∃ E a a', ρ ≫ ch a = ch a' ∧ m i = eu E 1 a ∧ m' i = eu E 1 a') →
    ∀ n v (x : LocalizedEquivariantChow X),
    p B₀ c₀ w x = p B₁ c₁ w (lift n v) →
    ∃ x', p B₀ c₀ (w ∘ s) x' = p B₁ c₁ (w ∘ s) (lift n v) ∧
      z c ((List.ofFn fun i => m i ^ k i).reverse.prod x) =
      z e ((List.ofFn fun i => m' i ^ k i).reverse.prod x') := by
  intro X lift z pull w s hs L hn B₁ B₀ c₁ c₀ h₁ h₀ eu p b m m' k hm n v x hx
  obtain ⟨U,hu,ho,hz⟩ := bigJFixed_match_relabel G hG hproper π hc c e hd
  have pair (B : (Fin 1 →₀ ℤ) → StackFiniteLocallyFreeModule (Base(G)).X)
      (r : (Fin 1 →₀ ℤ) → ℕ) (hr : ∀ i x, ∀ t : x.base, ((B i).pullback x).rank t = r i) :
      ∃ a b : (Cap(X))ˣ, ↑a = p B r w ∧ ↑b = p B r (w ∘ s) ∧
        (↑a, ↑b) ∈ U ∧ (↑a⁻¹, ↑b⁻¹) ∈ U := by
    apply bigJFixed_cap_paired
    intro i hi
    have h : w i ≠ 0 := by
      have hne : i ≠ 0 := by rintro rfl; exact hn hi
      simpa [w] using hne
    exact bigJFixed_relabel_euler G hG hd (B i) (r i) (w i) (w (s i)) h
      (bigJFixed_isogeny_nonzero ρ hρ h (hs i)) (hr i) c e
      (bigJFixed_relabel_character ρ hρ c e χ χ' hχ hc₀ he₀ _ _ (hs i)) U hu
      (fun j _ => ho (B i) j)
  have marks (l : List (Fin b)) :
      ((l.map fun i => m i ^ k i).prod, (l.map fun i => m' i ^ k i).prod) ∈ U := by
    induction l with
    | nil => exact U.one_mem
    | cons i l ih =>
      obtain ⟨E,a,a',ha,hi,hi'⟩ := hm i
      have h : (m i,m' i) ∈ U := by
        rw [hi,hi']
        exact bigJFixed_relabel_factor X (pull E) 1 a a' U (fun j _ => ho E j)
          (hu _ _ (bigJFixed_relabel_character ρ hρ c e χ χ' hχ hc₀ he₀ _ _ ha))
      have pw : (m i,m' i)^k i = (m i ^ k i,m' i ^ k i) :=
        Prod.ext (Prod.pow_fst _ _) (Prod.pow_snd _ _)
      exact U.mul_mem (pw ▸ U.pow_mem h (k i) : (m i ^ k i,m' i ^ k i) ∈ U) ih
  obtain ⟨a,a',ha,ha',_,hi⟩ := pair B₀ c₀ h₀
  obtain ⟨d,d',hd₁,hd',hj,_⟩ := pair B₁ c₁ h₁
  rw [← ha, ← hd₁] at hx
  rw [← ha', ← hd']
  have sol : x = (↑a⁻¹ : Cap(X)) ((↑d : Cap(X)) (lift n v)) := by
    rw [← hx, ← mul_apply_eq_comp, Units.inv_mul]
    rfl
  refine ⟨(↑a'⁻¹ : Cap(X)) ((↑d' : Cap(X)) (lift n v)), ?_, ?_⟩
  · rw [← mul_apply_eq_comp, Units.mul_inv]
    rfl
  · rw [sol]
    have h := marks (List.ofFn (id : Fin b → Fin b)).reverse
    simp only [List.map_reverse, List.map_ofFn, Function.comp_id] at h
    exact hz _ (U.mul_mem h (U.mul_mem hi hj)) n v

end HodgeAtoms
