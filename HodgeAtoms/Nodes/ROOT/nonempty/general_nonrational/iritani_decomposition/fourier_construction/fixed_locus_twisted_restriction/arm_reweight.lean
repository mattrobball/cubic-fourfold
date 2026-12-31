module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.match_relabel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.relabel_euler
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.relabel_character
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_characters

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_paired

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

/-- Changing the arm parametrization preserves every ordered marked test
of the corrected cycle. The last cotangent factor can occur with any integer power. -/
theorem bigJFixed_arm_reweight (G : FppfSliceStack S) (hG : IsSeparatedDMFiniteType (Base(G)))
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
    ∀ {I : Type} (L : List I) (a b : I → Wt)
      (_ : ∀ i ∈ L, a i ≠ 0) (_ : ∀ i ∈ L, ρ ≫ ch (a i) = ch (b i))
      (B₀ B₁ : I → StackFiniteLocallyFreeModule (Base(G)).X) (r₀ r₁ : I → ℕ)
      (_ : ∀ i x t, ((B₀ i).pullback x).rank t = r₀ i)
      (_ : ∀ i x t, ((B₁ i).pullback x).rank t = r₁ i),
    let prod := fun B r w => (L.map fun i => eu (B i) (r i) (w i)).prod
    ∀ (n : ℤ) (ξ : rationalChowGroup (Base(G)).X n) (y y' : LocalizedEquivariantChow X),
    prod B₀ r₀ a y = prod B₁ r₁ a (lift n ξ) →
    prod B₀ r₀ b y' = prod B₁ r₁ b (lift n ξ) →
    ∀ {m : ℕ} (M : Fin (m+1) → StackFiniteLocallyFreeModule (Base(G)).X)
      (_ : ∀ i x t, ((M i).pullback x).rank t = 1) (u v : Fin (m+1) → Wt)
      (_ : u (Fin.last m) ≠ 0) (_ : ∀ i, ρ ≫ ch (u i) = ch (v i))
      (ψ ψ' : Cap(X)ˣ),
    ↑ψ = eu (M (Fin.last m)) 1 (u (Fin.last m)) →
    ↑ψ' = eu (M (Fin.last m)) 1 (v (Fin.last m)) →
    ∀ (k : Fin m → ℕ) (l : ℤ),
    let word := fun w : Fin (m+1) → Wt =>
      (List.ofFn fun i : Fin m => eu (M i.castSucc) 1 (w i.castSucc) ^ k i).reverse.prod
    z c ((↑(ψ ^ l) : Cap(X)) (word u y)) = z e ((↑(ψ' ^ l) : Cap(X)) (word v y')) := by
  intro X lift z pull eu I L a b ha hab B₀ B₁ r₀ r₁ h₀ h₁ prod n ξ y y' hy hy' m M hM u v hu huv ψ ψ' hψ hψ' k l word
  obtain ⟨U,hs,ho,hz⟩ := bigJFixed_match_relabel G hG hproper π hc c e hd
  have hunit (B : StackFiniteLocallyFreeModule (Base(G)).X) (d : ℕ)
      (hB : ∀ x t, (B.pullback x).rank t = d) (i j : Wt) (hi : i ≠ 0) (hij : ρ ≫ ch i = ch j) :=
    bigJFixed_relabel_euler G hG hd B d i j hi (bigJFixed_isogeny_nonzero ρ hρ hi hij) hB
      c e (bigJFixed_relabel_character ρ hρ c e χ χ' hχ hc₀ he₀ i j hij) U hs (fun t _ => ho B t)
  have hprod (B : I → StackFiniteLocallyFreeModule (Base(G)).X) (r : I → ℕ)
      (hr : ∀ i x t, ((B i).pullback x).rank t = r i) :=
    bigJFixed_cap_paired U (fun i => eu (B i) (r i) (a i)) (fun i => eu (B i) (r i) (b i)) L
      (fun i h => hunit _ _ (hr i) _ _ (ha i h) (hab i h))
  obtain ⟨p,q,hp,hq,_,hi⟩ := hprod B₀ r₀ h₀
  obtain ⟨r,s,hr,hs',hm,_⟩ := hprod B₁ r₁ h₁
  have hword : (word u, word v) ∈ U := by
    let f := fun (i : Fin m) (w : Fin (m+1) → Wt) => eu (M i.castSucc) 1 (w i.castSucc) ^ k i
    have hw (i : Fin m) : (f i u,f i v) ∈ U := by
      have hh := bigJFixed_relabel_factor X (pull (M i.castSucc)) 1 (u i.castSucc) (v i.castSucc)
        U (fun t _ => ho _ t) (hs _ _ (bigJFixed_relabel_character ρ hρ c e χ χ' hχ hc₀ he₀ _ _ (huv i.castSucc)))
      exact (show (eu (M i.castSucc) 1 (u i.castSucc), eu (M i.castSucc) 1 (v i.castSucc)) ^ k i =
        (f i u,f i v) from Prod.ext (Prod.pow_fst _ _) (Prod.pow_snd _ _)) ▸ U.pow_mem hh (k i)
    have aux (D : List (Fin m)) :
        ((D.map fun i => f i u).prod,(D.map fun i => f i v).prod) ∈ U := by
      induction D with
      | nil => exact U.one_mem
      | cons i D ih => exact U.mul_mem (hw i) ih
    simpa only [List.map_reverse,List.map_ofFn,Function.comp_def,id_eq,word,f] using aux (List.ofFn id).reverse
  obtain ⟨x₀,x₁,hx₀,hx₁,hx,hxi⟩ := hunit _ _ (hM _) _ _ hu (huv _)
  have hlast : (↑(ψ ^ l),↑(ψ' ^ l)) ∈ U := by
    rw [show ψ = x₀ from Units.ext (hψ.trans hx₀.symm),show ψ' = x₁ from Units.ext (hψ'.trans hx₁.symm)]
    have pw (r s : Cap(X)) (n : ℕ) : (r,s)^n = (r^n,s^n) :=
      Prod.ext (Prod.pow_fst _ _) (Prod.pow_snd _ _)
    cases l with
    | ofNat n =>
      simpa only [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, pw]
        using U.pow_mem hx n
    | negSucc n =>
      simpa only [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, pw]
        using U.pow_mem hxi (n+1)
  have h := hz _ (U.mul_mem hlast (U.mul_mem hword (U.mul_mem hi hm))) n ξ
  have hpy : (↑p : Cap(X)) y = (↑r : Cap(X)) (lift n ξ) := by rw [hp,hr]; exact hy
  have hqy : (↑q : Cap(X)) y' = (↑s : Cap(X)) (lift n ξ) := by rw [hq,hs']; exact hy'
  change z c ((↑(ψ ^ l) : Cap(X)) (word u ((↑p⁻¹ : Cap(X)) ((↑r : Cap(X)) (lift n ξ))))) =
    z e ((↑(ψ' ^ l) : Cap(X)) (word v ((↑q⁻¹ : Cap(X)) ((↑s : Cap(X)) (lift n ξ))))) at h
  rw [← hpy,← hqy,← mul_apply_eq_comp (↑p⁻¹ : Cap(X)),← mul_apply_eq_comp (↑q⁻¹ : Cap(X))] at h
  simpa only [Units.inv_mul,one_apply_eq_self] using h

end HodgeAtoms
