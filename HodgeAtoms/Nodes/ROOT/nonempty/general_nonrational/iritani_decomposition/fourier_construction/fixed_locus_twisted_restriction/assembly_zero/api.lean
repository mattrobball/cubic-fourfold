module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_zero
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_zero

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_tower.api

public noncomputable section
open CategoryTheory
open scoped Bicategory Pseudofunctor.StrongTrans
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry AlgebraicTopology
open HodgeAtoms.Stack Opposite TauCeti.AlgebraicGeometry.Spaces
open scoped TensorProduct
namespace HodgeAtoms.BigJAssembly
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

local notation "Poly(" X ")" => Polynomial (OrdinaryCohomologyRing X ℂ)
local notation "θ(" X ")" => (ordinaryCohomologyParity X).toRingEquiv.toRingHom
local notation "gr(" X "," d ")" => DirectSum.summand ℂ (cohomologyPart X) d

set_option cleanup.letToHave false

open SchemeEtaleZariski AlgebraicTopology.Singular
open scoped Classical
local notation "S" => Spec (CommRingCat.of ℂ)

theorem centralInputs_iff {s : ℕ} (k₀ : Fin s → ℕ) (j : ℕ)
    (H : FppfSliceStack S) (hH : IsSeparatedDMFiniteType (Base(H)))
    (q : LocalizedEquivariantChow (trivialEquivariantDMStack H hH 1))
    (psi : Fin (s+1) → Cap(trivialEquivariantDMStack H hH 1))
    (scalar : LocalizedEquivariantChow (trivialEquivariantDMStack H hH 1) →+ Laur)
    (raw : (Fin s → ℕ) → Laur) :
    CentralInputs k₀ j H hH q psi scalar raw ↔
  let n : ℕ := 0
  ∀ (t : Fin s → ℕ) (Goal : Prop), (∀ (inv : ℕ) (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hw : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    (e : Polynomial (CohomologyRing F)) (_he : e.toLaurent = gradedBundleEquivariantEulerClass F W V)
    {ν : Type} [Fintype ν] [DecidableEq ν] (φ : Module.Basis ν ℂ (CohomologyRing F))
    {Γ : Type} [AddCommMonoid Γ] {N m : ℕ}
    (δ : Fin N → ℕ) (src : Fin N → Polynomial (CohomologyRing F)) (dual : Fin N → ν → Laur)
    (D : ∀ m : ℕ, Γ → (Fin (m+1) → Fin N) → (Fin m → ℕ) → ℤ → Laur)
    (w : Fin m → Fin N) (k : Fin m → ℕ) (σ : Fin m → Fin s) (d : Fin s → Γ)
    (u : Fin n ↪ Fin s)
    (β : IntegralSingularHomology 2 (ComplexPoint F.over))
    (out : Polynomial (CohomologyRing F))
    (src₀ : Fin (s+1) → Polynomial (CohomologyRing F)),
    let L := fun i => Finset.univ.filter fun a => σ a = i
    let f := fun i => (L i).orderEmbOfFin rfl
    let free := (Finset.univ.map u)ᶜ
    let coord := fun (a : Polynomial (CohomologyRing F)) j =>
      TensorProduct.rid ℂ Laur ((φ.coord j).lTensor Laur (TauCeti.toLaurentTensor ℂ _ a))
    let b := Fin.snoc (α := fun _ => ℕ) t j
    raw t = ((-1 : ℂ)^inv) •
      ∑ v : Fin (s+1) → ν,
      (∏ i ∈ free, bigJFixed_leg δ (fun a => coord (src a)) dual D (L i).card (d i)
        (fun a => k (f i a)) (t i) (fun a => w (f i a)) (v i.castSucc)) *
      coord out (v (Fin.last s)) *
      eulerTwistedCorrelatorFixedClass F hw V (s+1) β (fun i => φ (v i)) b →
    ((∀ y : rationalChowGroup (stableMapDMRealization F (s+1) β).X (gwVirtualDimension F (s+1) β),
      y = 0) → q = 0) →
    let X := trivialEquivariantDMStack H hH 1
    let ψ := (List.ofFn fun i => psi i ^ b i).prod
    ∀ (Y : TopCat.{0}) (test : LocalizedEquivariantChow X → Poly(Y) → Laur),
    ∀ (xH : Fin n → Polynomial (OrdinaryCohomologyRing Y ℂ)),
    (∀ i, i ∉ Set.range u ↔ (L i).card = 1 ∧ d i = 0) →
    (∀ a, σ a ∈ free → k₀ (σ a) = k a) →
    (∀ a, σ a ∈ free → src₀ (σ a).castSucc = src (w a)) →
    src₀ (Fin.last s) = out →
    let P := schemePower F.over (s+1)
    let h := schemePower_projective_integral F (s+1)
    letI : AlgebraicGeometry.IsIntegral P.left := h.1
    letI : IsLocallyNoetherian P.left := h.2.1
    letI : IsProjective P.hom := h.2.2.1
    letI : P.left.Over (Spec (.of ℂ)) := ⟨P.hom⟩
    letI : LocallyOfFiniteType (P.left ↘ Spec (CommRingCat.of ℂ)) := h.2.2.2.1
    let M := TopCat.of (ComplexPoint P)
    let b := Fin.snoc (α := fun _ => ℕ) t j
    let m := gwVirtualDimension F (s+1) β - ∑ i, (b i : ℤ)
    let lift := DirectSum.lmap (fun i : ℕ => TensorProduct.mk ℚ Laur (Homology ℚ M i : Type) 1)
    let rank := ∏ α : W, equivariantEulerFactor α (-(stableMapIndexVirtualRank F (s+1) β (V α)))
    let z := rank • ∑ j ∈ Finset.range (m.toNat + 1), (LaurentPolynomial.T (-(j : ℤ)) : Laur) •
      lift (projectiveCycleClassTotal P (m - (j : ℤ)) (qrrTwistedEvaluationCycle F W hw V (s+1) β b j))
    ∀ (π : C(Y,ComplexPoint P)) (c : Fin (s+1) → C(Y,ComplexPoint F.over)),
    (∀ i, c i = (schemePowerProjTop F.over (s+1) i).hom.comp π) →
    let ev := fun x (a : Polynomial (OrdinaryCohomologyRing M ℂ)) =>
      test x (a.map (ordinaryCohomologyPullback ℂ π).toRingHom)
    (∀ (x : (stableMapDMRealization F (s+1) β).X.toSchPseudofunctor.CoGrothendieck), x.base →
      ∀ a, ev (ψ q) a = bigJFixed_componentScalar M z a) →
    let U : Fin n ↪ Fin (s+1) := u.trans Fin.castSuccEmb
    ∀ indices : Fin n → ν,
    let word := Function.extend U
      (fun j : Fin n => Option.elim (getElem? (List.ofFn indices) j.val) (xH j) (fun i =>
        Polynomial.C (ordinaryCohomologyPullback ℂ (c (U j)) (dualVectors F φ i))))
      (fun i => (src₀ i).map (ordinaryCohomologyPullback ℂ (c i)).toRingHom)
    (∀ y, scalar y = ((-1 : ℂ)^inv) • test y (List.ofFn word).prod) →
    Goal) → Goal := by rfl

/-- The only surviving descendant powers are the prescribed free exponents. -/
theorem centralTerm {s : ℕ} (k₀ : Fin s → ℕ) (j : ℕ)
    (H : FppfSliceStack S) (hH : IsSeparatedDMFiniteType (Base(H)))
    (q : LocalizedEquivariantChow (trivialEquivariantDMStack H hH 1))
    (psi : Fin (s+1) → Cap(trivialEquivariantDMStack H hH 1))
    (scalar : LocalizedEquivariantChow (trivialEquivariantDMStack H hH 1) →+ Laur)
    (raw : (Fin s → ℕ) → Laur)
    (inputs : CentralInputs k₀ j H hH q psi scalar raw) (t : Fin s → ℕ) :
    raw t = if t = k₀ then scalar ((List.ofFn fun i =>
      psi i ^ Fin.snoc (α := fun _ => ℕ) t j i).prod q) else 0 := by
    rw [centralInputs_iff] at inputs
    refine inputs t _ ?_
    intro inv F W hw V e he ν _ _ φ Γ _ N m δ src dual D w k σ d u β out src₀
      L f free coord b raw empty X ψ Y test xH hslot hk hfree hout
      P props M b' m' lift rank z π c hcomp ev real U indices word htest
    refine raw.trans ?_
    rcases bigJFixed_central_empty F hw V (s+1) β with ⟨x,x₀⟩ | ⟨hem,hzero⟩
    · let cap : Fin 0 → Cap(X) := fun i => Fin.elim0 i
      have hh := bigJFixed_central_endpoint F hw V e he φ δ src dual D w k σ d u k₀ j β out src₀
        (K := Λ) Y test cap (fun _ => True) (ψ q) trivial xH hslot hk hfree hout t π c hcomp
        (fun i => Fin.elim0 i) (real x x₀.some) indices
      simp only [Fin.prod_univ_zero,one_mul,List.ofFn_zero,List.prod_nil,one_apply_eq_self] at hh
      refine (congrArg (((-1 : ℂ)^inv) • ·) hh.symm).trans ?_
      have hu : free = Finset.univ := by simp [free]
      by_cases ht : t = k₀
      · rw [ite_eq_left ht]
        have hi : (∏ i ∈ free, if t i = k₀ i then (1 : Laur) else 0) = 1 :=
          Finset.prod_eq_one fun i _ => ite_eq_left (congrFun ht i)
        rw [hi,one_mul,htest]
        rfl

      · rw [ite_eq_right ht]
        obtain ⟨i,hi⟩ := Function.ne_iff.mp ht
        have hz' : (∏ i ∈ free, if t i = k₀ i then (1 : Laur) else 0) = 0 :=
          Finset.prod_eq_zero (show i ∈ free by rw [hu]; exact Finset.mem_univ _) (ite_eq_right hi)
        rw [hz',zero_mul,smul_zero]
    · have hv := empty (hem _)
      simp only [hzero,mul_zero,Finset.sum_const_zero,smul_zero,hv,map_zero,ite_self]

variable {r : Request}

theorem zeroInputs_iff (a : Tower r) (raw : (Fin r.s → ℕ) → Laur) :
    ZeroInputs a raw ↔
  r.free = Finset.univ ∧ CentralInputs r.k₀ r.j a.X a.hX (a.z a.V) a.ψ a.test raw := by rfl

/-- The matching cycle without arms contributes its central descendant integral. -/
theorem zeroValue (t₀ : r.T) (a : Tower r) (inputs : ZeroInputs a (r.ev t₀)) :
    a.value a.V = ∑ᶠ w, r.ev t₀ w := by
  rw [Tower.value_eq]
  obtain ⟨hf,h⟩ := (zeroInputs_iff ..).mp inputs
  rw [bigJFixed_zero_arms _ _ _ _ _ _ _ _ _ _ hf]
  symm
  have term := centralTerm r.k₀ r.j a.X a.hX (a.z a.V) a.ψ a.test (r.ev t₀) h
  rw [finsum_eq_single _ r.k₀]
  · rw [term,ite_eq_left rfl]
  · intro t ht
    rw [term,ite_eq_right ht]

end HodgeAtoms.BigJAssembly
