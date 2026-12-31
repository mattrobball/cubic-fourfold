module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.split_weights
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_euler_cap_independent.foundations
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_top_chern_cap_biprod
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.base_bundle
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option autoImplicit false
variable {k : Type} [Field k] {r : ℕ}

set_option quotPrecheck false
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "Quo[" F "]" => stackActionQuotient Tgrp (F).stack (F).action
local notation "Eu[" X ", " E ", " n ", " χ "]" =>
  localizedEquivariantChowCap X (characterWeightEulerFactor X E n χ)

/-- The ranks add and the ordered Euler caps multiply for a finite family
of weight bundles, including the empty family. -/
theorem bigJFixed_sum_euler (X : AffineEquivariantDMStack k r) {Y : StackInGroupoids.{0}}
    (q : StackInGroupoids.Hom (Quo[X]).X Y) {I : Type} (L : List I)
    (χ : I → ULift (Fin r) →₀ ℤ) {m : ℕ}
    (N : Fin m → I → StackFiniteLocallyFreeModule Y) (n : Fin m → I → ℕ)
    (hr : ∀ j i x, ∀ t : x.base, ((N j i).pullback x).rank t = n j i) :
    let p := fun (V : I → StackFiniteLocallyFreeModule Y) (d : I → ℕ) =>
      (L.map fun i => Eu[X, stackFiniteLocallyFree_pullback q (V i), d i, χ i]).prod
    let B := fun i => (List.ofFn fun j => N j i).foldr stackFiniteLocallyFree_biprod
      (stackFiniteLocallyFree_zero Y)
    let b := fun i => (List.ofFn fun j => n j i).sum
    (∀ i x, ∀ t : x.base, ((B i).pullback x).rank t = b i) ∧
      p B b = (List.ofFn fun j => p (N j) (n j)).prod := by
  intro p
  induction m with
  | zero =>
    simp only [List.ofFn_zero, List.foldr_nil, List.sum_nil, List.prod_nil]
    have hz : ∀ x, ∀ t : x.base, ((stackFiniteLocallyFree_zero Y).pullback x).rank t = 0 :=
      fun x t => (FiniteLocallyFreeSheaf.isZero_obj_iff_forall_rank_eq_zero _).mp
        (stackFiniteLocallyFree_zero_pullback_obj_isZero x) t
    refine ⟨fun _ => hz, List.prod_eq_one fun a ha => ?_⟩
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
    exact localizedEquivariantChowCap_characterWeightEulerFactor_zero X _ (χ i)
      (stackFiniteLocallyFree_pullback_rank q _ 0 hz)
  | succ m ih =>
    obtain ⟨rt, et⟩ := ih (fun j => N j.succ) (fun j => n j.succ) (fun j => hr j.succ)
    simp only [List.ofFn_succ, List.foldr_cons, List.sum_cons, List.prod_cons]
    exact ⟨fun i => stackFiniteLocallyFree_biprod_rank _ _ _ _ (hr 0 i) (rt i),
      (bigJFixed_split_product X q (N 0) _ (n 0) _ (hr 0) rt χ L).trans
        (congrArg (p (N 0) (n 0) * ·) et)⟩

end HodgeAtoms
