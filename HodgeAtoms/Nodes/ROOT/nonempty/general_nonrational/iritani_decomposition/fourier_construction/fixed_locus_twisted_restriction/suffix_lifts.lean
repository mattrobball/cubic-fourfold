module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.suffix_weights
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.corrected_lift
public import HodgeAtoms.Nodes.«def».chow.trivial_equivariant_chow_lift
public import HodgeAtoms.Nodes.Concepts.localized_homogeneous_chow_class.api
public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Base(" G ")" => StackOver.ofSlice (G).val (G).property.1 (G).property.2
local notation "Idx" => (Fin 1 →₀ ℤ)
local notation "Wts(" A ")" => Idx → StackFiniteLocallyFreeModule (Base(A)).X
local notation "PB(" π "," B ")" => stackFiniteLocallyFree_pullback π B
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

/-- On every suffix the additive corrected lift clears the Euler
denominator of its two projected pieces. The same lift works on every
larger common support, including at the empty suffix. -/
theorem bigJFixed_suffix_lifts {n : ℕ}
    (H : ∀ k : ℕ, (Fin k → Fin n) → FppfSliceStack S)
    (K : Fin n → FppfSliceStack S)
    (pD : ∀ k (e : Fin (k+1) → Fin n), StackInGroupoids.Hom (Base(H (k+1) e)).X
      (Base(H k (fun j => e j.succ))).X)
    (pK : ∀ k (e : Fin (k+1) → Fin n), StackInGroupoids.Hom (Base(H (k+1) e)).X
      (Base(K (e 0))).X)
    (hH : ∀ k e, IsSeparatedDMFiniteType (Base(H k e)))
    {δ : ∀ k e, (stackActionQuotientSlicePresentation Tgrp (H k e)
        ((trivialCoherentAction (yonedaGrp.obj Tgrp) (H k e).val).restrictGroup
          (yonedaGrp.map (𝟙 Tgrp)))).1 ⟶ (H k e).val}
    (hd : ∀ k e, IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) (H k e) (H k e)
      (trivialCoherentAction (yonedaGrp.obj Tgrp) (H k e).val) (𝟙 _) (δ k e))
    (C₁ C₀ : ∀ e, Wts(H 0 e)) (B₁ B₀ : ∀ j, Wts(K j))
    (s₁ s₀ : Idx → ℕ) (r₁ r₀ : Fin n → Idx → ℕ)
    (hC₁ : ∀ e i x, ∀ t : x.base, ((C₁ e i).pullback x).rank t = s₁ i)
    (hC₀ : ∀ e i x, ∀ t : x.base, ((C₀ e i).pullback x).rank t = s₀ i)
    (hB₁ : ∀ j i x, ∀ t : x.base, ((B₁ j i).pullback x).rank t = r₁ j i)
    (hB₀ : ∀ j i x, ∀ t : x.base, ((B₀ j i).pullback x).rank t = r₀ j i)
    (L : List Idx) (hL : 0 ∉ L)
    (hs₁ : ∀ i ∉ L, s₁ i = 0) (hs₀ : ∀ i ∉ L, s₀ i = 0)
    (hr₁ : ∀ j i, i ∉ L → r₁ j i = 0) (hr₀ : ∀ j i, i ∉ L → r₀ j i = 0) :
    let Z := fun k e => trivialEquivariantDMStack (H k e) (hH k e) 1
    let π := fun k e => (trivialActionQuotientProjection Tgrp (H k e) (δ k e) (hd k e)).left
    let p := fun k e (list : List Idx) (V : Wts(H k e)) (ρ : Idx → ℕ) =>
      (list.map fun i => localizedEquivariantChowCap (Z k e)
        (characterWeightEulerFactor (Z k e) (PB(π k e,V i)) (ρ i)
          (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding) (-i)))).prod
    let lift := fun k e l x => localizedHomogeneousChowClass (Z k e) l
      (trivialEquivariantChowLift 1 (H k e) (hH k e) (hd k e) l x)
    ∃ (W₁ W₀ : ∀ k e, Wts(H k e)) (d₁ d₀ : ∀ k : ℕ, (Fin k → Fin n) → Idx → ℕ)
      (z : ∀ k e l, rationalChowGroup (Base(H k e)).X l →+ LocalizedEquivariantChow (Z k e)),
      (∀ e, W₁ 0 e = C₁ e ∧ W₀ 0 e = C₀ e ∧ d₁ 0 e = s₁ ∧ d₀ 0 e = s₀) ∧
      (∀ k e i x, ∀ t : x.base, ((W₁ k e i).pullback x).rank t = d₁ k e i) ∧
      (∀ k e i x, ∀ t : x.base, ((W₀ k e i).pullback x).rank t = d₀ k e i) ∧
      (∀ k e i, i ∉ L → d₁ k e i = 0) ∧ (∀ k e i, i ∉ L → d₀ k e i = 0) ∧
      (∀ k e l (list : List Idx), list.Nodup → 0 ∉ list → L ⊆ list → ∀ x,
        p k e list (W₀ k e) (d₀ k e) (z k e l x) = p k e list (W₁ k e) (d₁ k e) (lift k e l x)) ∧
      ∀ k (e : Fin (k+1) → Fin n),
        let h := fun j : Fin k => e j.succ
        let pd := fun (W : Wts(H k h)) i => PB(pD k e,W i)
        let pk := fun (B : Wts(K (e 0))) i => PB(pK k e,B i)
        W₁ (k+1) e = (fun i => stackFiniteLocallyFree_biprod (pd (W₁ k h) i) (pk (B₁ (e 0)) i)) ∧
        W₀ (k+1) e = (fun i => stackFiniteLocallyFree_biprod (pd (W₀ k h) i) (pk (B₀ (e 0)) i)) ∧
        d₁ (k+1) e = (fun i => d₁ k h i + r₁ (e 0) i) ∧
        d₀ (k+1) e = (fun i => d₀ k h i + r₀ (e 0) i) ∧
        ∀ l (list : List Idx), list.Nodup → 0 ∉ list → L ⊆ list →
        let P := p (k+1) e list
        ∀ x, (P (pd (W₀ k h)) (d₀ k h) * P (pk (B₀ (e 0))) (r₀ (e 0))) (z (k+1) e l x) =
          (P (pd (W₁ k h)) (d₁ k h) * P (pk (B₁ (e 0))) (r₁ (e 0))) (lift (k+1) e l x) := by
  classical
  intro Z π p lift
  obtain ⟨W₁,d₁,base₁,rk₁,sup₁,step₁⟩ :=
    bigJFixed_suffix_weights H K pD pK C₁ B₁ s₁ r₁ hC₁ hB₁ L hs₁ hr₁
  obtain ⟨W₀,d₀,base₀,rk₀,sup₀,step₀⟩ :=
    bigJFixed_suffix_weights H K pD pK C₀ B₀ s₀ r₀ hC₀ hB₀ L hs₀ hr₀
  have corr (k : ℕ) (e : Fin k → Fin n) (l : ℤ) :
      ∃ z : rationalChowGroup (Base(H k e)).X l →+ LocalizedEquivariantChow (Z k e),
      ∀ list : List Idx, list.Nodup → 0 ∉ list → L ⊆ list → ∀ x,
        p k e list (W₀ k e) (d₀ k e) (z x) = p k e list (W₁ k e) (d₁ k e) (lift k e l x) := by
    let t : equivariantChowTotalModule (Z k e) →+ LocalizedEquivariantChow (Z k e) :=
      { toFun := LocalizedEquivariantChow.tmul (Z k e) 1
        map_zero' := LocalizedEquivariantChow.tmul_zero (Z k e) 1
        map_add' := LocalizedEquivariantChow.tmul_add (Z k e) 1 }
    let D := DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup (Z k e) j) l
    let f := trivialEquivariantChowLift 1 (H k e) (hH k e) (hd k e) l
    let y := t.comp (D.toAddMonoidHom.comp f.toAddMonoidHom)
    obtain ⟨z,hz,-⟩ := bigJFixed_corrected_lift (H k e) (hH k e) (hd k e)
      (W₁ k e) (W₀ k e) (d₁ k e) (d₀ k e) (rk₁ k e) (rk₀ k e)
      L hL (sup₁ k e) (sup₀ k e) y
    refine ⟨z,fun list nod nz sub x => (hz list nod nz sub x).trans ?_⟩
    exact congrArg (p k e list (W₁ k e) (d₁ k e)) (localizedHomogeneousChowClass_eq (Z k e) l (f x)).symm
  choose z hz using corr
  refine ⟨W₁,W₀,d₁,d₀,z,fun e => ⟨(base₁ e).1,(base₀ e).1,(base₁ e).2,(base₀ e).2⟩,
    rk₁,rk₀,sup₁,sup₀,hz,?_⟩
  intro k e h pd pk
  obtain ⟨b₁,d₁',eq₁⟩ := step₁ k e
  obtain ⟨b₀,d₀',eq₀⟩ := step₀ k e
  refine ⟨b₁,b₀,d₁',d₀',?_⟩
  intro l list nod nz sub P x
  have eq := hz (k+1) e l list nod nz sub x
  exact (congrArg (fun m : Module.End (Localization (equivariantChowDenominators.{0} 1))
    (LocalizedEquivariantChow (Z (k+1) e)) => m (z (k+1) e l x))
    ((eq₀ (hH _ _) (hd _ _)).2 list).symm).trans (eq.trans
      (congrArg (fun m : Module.End (Localization (equivariantChowDenominators.{0} 1))
        (LocalizedEquivariantChow (Z (k+1) e)) => m (lift (k+1) e l x))
        ((eq₁ (hH _ _) (hd _ _)).2 list)))
end HodgeAtoms
