module

public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_setup
public import HodgeAtoms.Nodes.«def».chow.trivial_equivariant_chow_lift
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_relation.monomial
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_relation.tower
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_relation.iterate
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.proj_product_chern_pow_iter

public noncomputable section

open TauCeti.AlgebraicGeometry AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry.Spaces
open scoped TensorProduct Bicategory MonObj Pseudofunctor.StrongTrans BigOperators

namespace HodgeAtoms.Stack

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Base(" F ")" => StackOver.ofSlice (F).val (F).property.1 (F).property.2

variable (r : ℕ) (G : FppfSliceStack S) (hG : IsSeparatedDMFiniteType (Base(G)))
variable (hproper : dmFiniteTypeProperStacks.IsProperStack (Base(G)))
local notation "Xtriv" => trivialEquivariantDMStack G hG r
local notation "Rpol" => EquivariantChowCoefficients.{0} r
local notation "inclLift" => (fun p : LocalizedTrivialActionBettiIndex r G =>
  DirectSum.lof ℚ ℤ (fun i => EquivariantChowGroup Xtriv i) (p.2.1 : ℤ)
    (trivialEquivariantChowLift r G hG p.1.2 p.2.1 p.2.2))

local notation "Ch" => (fun d : ℕ => Rpol ⊗[ℚ] rationalChowGroup (Base(G)).X (d : ℤ))

local notation "inc" => DirectSum.lof ℚ ℤ (fun i => EquivariantChowGroup Xtriv i)

theorem trivialActionChow_degree_retraction (v : ℤ) (n t : ℕ) (ht : t = r*n) :
    let D := projProductIter ℂ (List.replicate r n) (Base(G))
    let hD := projProductIter_dm ℂ (List.replicate r n) (Base(G)) hG
    let f := projProductIter_proj ℂ (List.replicate r n) (Base(G))
    let H := fun j : Fin r => stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback
      (projProductIter_coordinate ℂ n r (Base(G)) j.rev).left (stackProjSpaceO1 ℂ n))
    letI : ∀ j, TauCeti.SheafOfModules.IsInvertible (R := structureSheaf D.X.toSchPseudofunctor)
        (H j) := fun j => projProductIter_coordinate_invertible n r (Base(G)) hG j.rev
    ∀ (hf : IsFlatMorphismDMStacks f.left) (df : IsPureRelativeDimensionDMStacks f.left t)
      (E : ∀ u : ℤ, v ≤ u → EquivariantChowGroup Xtriv u →ₗ[ℚ] rationalChowGroup D.X (u+t)),
      (∀ (p : LocalizedTrivialActionBettiIndex r G) (hp : v ≤ (p.2.1 : ℤ)),
        E p.2.1 hp (trivialEquivariantChowLift r G hG p.1.2 p.2.1 p.2.2) =
          rationalChowFlatPullback hD hG f hf t df p.2.1 p.2.2) →
      (∀ (u : ℤ) (hu : v ≤ u-1) (j : Fin r) (y : EquivariantChowGroup Xtriv u),
        ∃ z : EquivariantChowGroup Xtriv (u-1),
          equivariantOpCap Xtriv (equivariantChowCoefficientMap Xtriv
            (equivariantChowCharacterGenerator (r := r) (Finsupp.single (ULift.up j.rev) 1)))
            (inc u y) = inc (u-1) z ∧
          E (u-1) hu z = rationalChowReindex (by omega)
            (firstChernChowOperation D hD (H j) (u+t) (E u (by omega) y))) →
      ∃ f : EquivariantChowGroup Xtriv v →ₗ[ℚ] DirectSum ℕ Ch,
        ∀ (p : LocalizedTrivialActionBettiIndex r G) (k : Fin r → ℕ),
          (∀ j, k j ≤ n) → (p.2.1 : ℤ) = v + ∑ j, (k j : ℤ) →
          ∃ y : EquivariantChowGroup Xtriv v,
            equivariantOpCap Xtriv (equivariantChowCoefficientMap Xtriv
              (characterTowerMonomial k)) (inclLift p) =
                DirectSum.lof ℚ ℤ (fun i => EquivariantChowGroup Xtriv i) v y ∧
            f y = DirectSum.lof ℚ ℕ Ch p.2.1 (characterTowerMonomial k ⊗ₜ[ℚ] p.2.2) := by
  subst t
  intro D hD f H hf df E base step
  obtain ⟨B, hB⟩ := projProductIter_monomial_recovery n r (Base(G)) hG v
  refine ⟨B.comp (E v le_rfl), ?_⟩
  intro p k hk hd
  have hp : v ≤ (p.2.1 : ℤ) := by
    rw [hd]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _)
  let x := trivialEquivariantChowLift r G hG p.1.2 p.2.1 p.2.2
  obtain ⟨y, hy, he⟩ := @equivariantOpCap_monomial_eval r Xtriv D hD H
    (fun j => projProductIter_coordinate_invertible n r (Base(G)) hG j.rev) v (r*n : ℕ)
    E step p.2.1 hp x k v le_rfl hd
  refine ⟨y, hy, ?_⟩
  have hx : E p.2.1 hp x = _ := base p hp
  rw [hx] at he
  exact (congrArg B he).trans (hB k hk p.2.1 hd p.2.2)

end HodgeAtoms.Stack
