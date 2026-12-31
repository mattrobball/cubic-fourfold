module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.matching_weights
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.twisted_sum
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_cap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.telescope_caps
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_euler_cap_independent.factor_commute
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap.carrier_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_top_chern_cap_biprod
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.base_bundle
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms
open HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

set_option quotPrecheck false

variable {k : Type} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "Quo[" F "]" => stackActionQuotient Tgrp (F).stack (F).action
local notation "FLF[" M "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor _))) M
local notation "EtaleOf" E:max =>
  (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
    (stackFiniteLocallyFree_toEtale E)
local notation "Eu[" X ", " π ", " E ", " n ", " χ "]" =>
  localizedEquivariantChowCap X
    (characterWeightEulerFactor X (stackFiniteLocallyFree_pullback π E) n χ)
local notation "EndCap[" X "]" => Module.End (Localization (equivariantChowDenominators r))
  (LocalizedEquivariantChow X)
local notation "Twist[" X ", " L ", " V ", " χ "]" =>
  (List.map (fun i => stackFiniteLocallyFree_tensor (V i)
    (stackFiniteLocallyFree_pullback (stackActionQuotientForget Tgrp (X).stack (X).action).left
      (torusCharacterLine (splitTorusOverSpecIso k (ULift (Fin r))).symm (χ i)))) L).foldr
        stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_zero _)

open CategoryTheory.Pretriangulated

/-- The product of the weight Euler caps of a bundle is the top Chern cap of any bundle
isomorphic to the sum of its twisted weight pieces. -/
theorem bigJFixed_weights_cap (X : AffineEquivariantDMStack k r) {I : Type} (L : List I)
    (χ : I → ULift (Fin r) →₀ ℤ) (V : I → StackFiniteLocallyFreeModule (Quo[X]).X) (d : I → ℕ)
    (hV : ∀ i x, ∀ t : x.base, ((V i).pullback x).rank t = d i)
    (M : StackFiniteLocallyFreeModule (Quo[X]).X) (e : ℕ)
    (hM : ∀ x, ∀ t : x.base, (M.pullback x).rank t = e) (hs : (L.map d).sum = e)
    (iso : Twist[X, L, V, χ].carrier ≅ M.carrier) :
    (L.map fun i => localizedEquivariantChowCap X
      (characterWeightEulerFactor X (V i) (d i) (χ i))).prod = localizedEquivariantChernCap X M e := by
  obtain ⟨ha, hcap⟩ := bigJFixed_twisted_sum X L V d hV χ
  subst hs
  have hp := localizedEquivariantChowCap_prod_list X
    (L.map fun i => characterWeightEulerFactor X (V i) (d i) (χ i))
  simp only [List.map_map, Function.comp_def] at hp
  rw [List.prod_eq_foldr, hp, ← hcap]
  exact localizedEquivariantChernCap_eq_of_carrierIso X _ M _ ha hM iso _

/-- Successive node cuts over any stack with a torus action. Stage `0` is the glued complex and the
last stage the fully cut one.
Each occupied slot gives its own pair of weight triangles between two successive stages. The Euler
caps of the first and last stages then differ by the ordered products of all smoothing and node
caps. No splitting across different cuts is used. -/
theorem bigJFixed_moving_stages {B : Scheme.{0}} (X : AffineEquivariantDMStack k r)
    {Y : StackOver B} (hY : IsDeligneMumford Y.X) (gp : GeometricPoint Y.X)
    (q : StackInGroupoids.Hom (Quo[X]).X Y.X) {I : Type} (L : List I)
    (χ : I → ULift (Fin r) →₀ ℤ)
    {m : ℕ} (free : Finset (Fin m))
    (W₁ W₀ : Fin (m + 1) → I → StackFiniteLocallyFreeModule Y.X)
    (w₁ w₀ : Fin (m + 1) → I → ℕ)
    (N S : Fin m → I → StackFiniteLocallyFreeModule Y.X)
    (n s : Fin m → I → ℕ)
    (rW₁ : ∀ j i x, ∀ t : x.base, ((W₁ j i).pullback x).rank t = w₁ j i)
    (rW₀ : ∀ j i x, ∀ t : x.base, ((W₀ j i).pullback x).rank t = w₀ j i)
    (rN : ∀ j i x, ∀ t : x.base, ((N j i).pullback x).rank t = n j i)
    (rS : ∀ j i x, ∀ t : x.base, ((S j i).pullback x).rank t = s j i)
    (stay : ∀ j ∈ free, W₁ j.succ = W₁ j.castSucc ∧ W₀ j.succ = W₀ j.castSucc ∧
      w₁ j.succ = w₁ j.castSucc ∧ w₀ j.succ = w₀ j.castSucc)
    (tri : ∀ j ∉ free, ∀ i ∈ L, ∃ (C D : CochainComplex (DifferentialStackModules Y.X) ℤ)
      (P Q : DifferentialStackModules Y.X)
      (A E : DerivedCategory (DifferentialStackModules Y.X))
      (_ : A ≅ DerivedCategory.Q.obj C) (_ : E ≅ DerivedCategory.Q.obj D),
      C.IsStrictlyGE (-1) ∧ C.IsStrictlyLE 0 ∧ D.IsStrictlyGE (-1) ∧ D.IsStrictlyLE 0 ∧
      FLF[P] ∧ FLF[Q] ∧ FLF[C.X (-1)] ∧ FLF[C.X 0] ∧ FLF[D.X (-1)] ∧ FLF[D.X 0] ∧
      Nonempty (EtaleOf (W₁ j.succ i) ≅ (C.X (-1)).dual) ∧
      Nonempty (EtaleOf (W₀ j.succ i) ≅ (C.X 0).dual) ∧
      Nonempty (EtaleOf (W₁ j.castSucc i) ≅ (D.X (-1)).dual) ∧
      Nonempty (EtaleOf (W₀ j.castSucc i) ≅ (D.X 0).dual) ∧
      Nonempty (EtaleOf (N j i) ≅ P.dual) ∧ Nonempty (EtaleOf (S j i) ≅ Q.dual) ∧
      ∃ (M : DerivedCategory (DifferentialStackModules Y.X))
      (a : (DerivedCategory.singleFunctor _ 0).obj P ⟶ A) (b : A ⟶ M)
      (δ : M ⟶ ((DerivedCategory.singleFunctor _ 0).obj P)⟦(1 : ℤ)⟧)
      (c : (DerivedCategory.singleFunctor _ 0).obj Q ⟶ E) (f : E ⟶ M)
      (ε : M ⟶ ((DerivedCategory.singleFunctor _ 0).obj Q)⟦(1 : ℤ)⟧),
      Triangle.mk a b δ ∈ distTriang _ ∧ Triangle.mk c f ε ∈ distTriang _) :
    let p := fun (V : I → StackFiniteLocallyFreeModule Y.X) (ρ : I → ℕ) =>
      (L.map fun i => Eu[X, q, V i, ρ i, χ i]).prod
    (∀ j : Fin m, Function.Injective ⇑(p (W₀ j.castSucc) (w₀ j.castSucc))) →
    ∀ (V : Fin (m + 1) → StackFiniteLocallyFreeModule (Quo[X]).X)
      (U R : Fin m → StackFiniteLocallyFreeModule (Quo[X]).X) (e : Fin m → ℕ)
      (u : Fin m → (EndCap[X])ˣ),
    (∀ i x, ∀ t : x.base, ((V i).pullback x).rank t = 1) →
    (∀ i ∉ free, ∀ x, ∀ t : x.base, ((U i).pullback x).rank t = 1) →
    (∀ i ∉ free, ∀ x, ∀ t : x.base, ((R i).pullback x).rank t = e i) →
    (∀ i ∉ free, (u i : EndCap[X]) = localizedEquivariantChernCap X (U i) 1) →
    (∀ j ∉ free, (L.map (n j)).sum = e j ∧
      Nonempty (Twist[X, L, (fun i => stackFiniteLocallyFree_pullback q (N j i)), χ].carrier ≅
        (R j).carrier)) →
    (∀ j ∉ free, (L.map (s j)).sum = 1 ∧
      Nonempty (Twist[X, L, (fun i => stackFiniteLocallyFree_pullback q (S j i)), χ].carrier ≅
        (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_tensor (V j.castSucc) (U j))).carrier)) →
    let ψ := fun i => localizedEquivariantChernCap X (V i) 1
    let E := fun i => if i ∈ free then (1 : EndCap[X]) else localizedEquivariantChernCap X (R i) (e i)
    let δ := fun i => if i ∈ free then (1 : EndCap[X]) else -ψ i.castSucc - (u i : EndCap[X])
    let A := (List.ofFn E).prod
    let D := (List.ofFn δ).prod
    let a₀ := p (W₀ (Fin.last m)) (w₀ (Fin.last m))
    let a₁ := p (W₁ (Fin.last m)) (w₁ (Fin.last m))
    let g₀ := p (W₀ 0) (w₀ 0)
    let g₁ := p (W₁ 0) (w₁ 0)
    a₀ * D * g₁ = g₀ * A * a₁ ∧ Commute D g₀ ∧ Commute a₀ (g₀ * A) := by
  intro p reg V U R e u hv hu hr he hN hS ψ E δ A D a₀ a₁ g₀ g₁
  have hc {V W : I → StackFiniteLocallyFreeModule Y.X}
      {v t : I → ℕ}
      (hv : ∀ i x, ∀ a : x.base, ((V i).pullback x).rank a = v i)
      (ht : ∀ i x, ∀ a : x.base, ((W i).pullback x).rank a = t i) :
      Commute (p V v) (p W t) := by
    refine Commute.list_prod_left _ _ fun a ha => Commute.list_prod_right _ _ fun b hb => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hb
    exact commute_localizedEquivariantChowCap_characterWeightEulerFactor X _ _
      (stackFiniteLocallyFree_pullback_rank q (V i) (v i) (hv i))
      (stackFiniteLocallyFree_pullback_rank q (W j) (t j) (ht j)) _ _ _ _
  have eE (j) (h : j ∉ free) : E j = p (N j) (n j) := by
    obtain ⟨hs, ⟨iso⟩⟩ := hN j h
    simp only [E, ite_eq_right h]
    exact (bigJFixed_weights_cap X L χ (fun i => stackFiniteLocallyFree_pullback q (N j i)) (n j)
      (fun i => stackFiniteLocallyFree_pullback_rank q _ _ (rN j i)) (R j) (e j) (hr j h) hs iso).symm
  have eS (j) (h : j ∉ free) : δ j = p (S j) (s j) := by
    obtain ⟨hs, ⟨iso⟩⟩ := hS j h
    have hsm := stackFiniteLocallyFree_dual_rank _ 1
      (stackFiniteLocallyFree_tensor_rank_one _ _ 1 (hv j.castSucc) (hu j h))
    simp only [δ, ite_eq_right h, he j h]
    exact (bigJFixed_smoothing_cap X (V j.castSucc) (U j) _ (hv _) (hu j h) hsm (Iso.refl _)).symm.trans
      (bigJFixed_weights_cap X L χ (fun i => stackFiniteLocallyFree_pullback q (S j i)) (s j)
        (fun i => stackFiniteLocallyFree_pullback_rank q _ _ (rS j i)) _ 1 hsm hs iso).symm
  have cE {x : EndCap[X]} (j) (h : j ∉ free → Commute x (p (N j) (n j))) : Commute x (E j) := by
    by_cases a : j ∈ free
    · simp only [E, ite_eq_left a]
      exact Commute.one_right x
    · rw [eE j a]
      exact h a
  have cS {x : EndCap[X]} (j) (h : j ∉ free → Commute x (p (S j) (s j))) : Commute x (δ j) := by
    by_cases a : j ∈ free
    · simp only [δ, ite_eq_left a]
      exact Commute.one_right x
    · rw [eS j a]
      exact h a
  have hGS (i j) : Commute (p (W₀ i) (w₀ i)) (δ j) := cS j fun _ => hc (rW₀ i) (rS j)
  have hGN (i j) : Commute (p (W₀ i) (w₀ i)) (E j) := cE j fun _ => hc (rW₀ i) (rN j)
  have hSS (i j) : Commute (δ i) (δ j) :=
    cS j fun _ => (cS i fun _ => hc (rS j) (rS i)).symm
  have hSN (i j) : Commute (δ i) (E j) :=
    cE j fun _ => (cS i fun _ => hc (rN j) (rS i)).symm
  refine ⟨bigJFixed_telescope_caps (fun j => p (W₀ j) (w₀ j)) (fun j => p (W₁ j) (w₁ j)) δ E
    ?_ ?_ (fun i j => hc (rW₀ i) (rW₀ j)) hGS hGN hSS hSN, ?_, ?_⟩
  · intro j
    by_cases h : j ∈ free
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := stay j h
      simp only [E, δ, ite_eq_left h, h₁, h₂, h₃, h₄]
    · rw [eE j h, eS j h]
      exact (bigJFixed_matching_weights X hY gp q L χ (W₁ j.succ) (W₀ j.succ)
        (W₁ j.castSucc) (W₀ j.castSucc) (N j) (S j) _ _ _ _ _ _ (rW₁ _) (rW₀ _) (rW₁ _) (rW₀ _)
        (rN j) (rS j) (tri j h)).1
  · intro j x y hxy
    exact LinearMap.ext fun z => reg j (LinearMap.congr_fun hxy z)
  · refine Commute.list_prod_left _ _ fun y hy => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
    exact (hGS 0 i).symm
  · refine (hc (rW₀ _) (rW₀ 0)).mul_right (Commute.list_prod_right _ _ fun y hy => ?_)
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
    exact hGN _ i

end HodgeAtoms
