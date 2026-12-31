module

public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.standard_pair_charts
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.stage_cycle_comparison

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory

namespace HodgeAtoms

attribute [local instance high] Pi.mulAction SubMulAction.mulAction
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- The scalar action on standard coordinates is independent of the chosen labelling. -/
theorem contact_coordinate_smul (v d : ℤ) (s : ℕ) (hc : d - v < ((s + 1 : ℕ) : ℤ)) :
  let a := mkStandardStablePair (k := ℂ) (r := 1) v d (s + 1) hc
  let U := a.pair.torsorObject.E
  letI := a.pair.action
  letI := a.pair.torsorObject.act
  ∀ (coordinates : ComplexPoint U ≃ₜ Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))
    (labels : ULift.{0} (Fin a.pair.dimension) ≃ ULift.{0} (Fin 1) × ULift.{0} (Fin (s + 1))),
    (∀ (u : ComplexPoint U) (j : Fin (s + 1)),
      (coordinates u).val j = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
        ((u ≫ a.pair.openTorsor.eps).left.appTop (AffineSpace.coord S (labels.symm (⟨0⟩, ⟨j⟩))))) →
    ∀ (g : 𝟙_ (Over S) ⟶ (T).X) (u : ComplexPoint U),
      coordinates (lift g u ≫ γ[(T).X, U]) =
        TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
          (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩ • coordinates u := by
  intro a U coordinates labels hcoord
  let _ := a.pair.action
  let _ := a.pair.torsorObject.act
  obtain ⟨labels₀, coords₀, hcoord₀, hEquiv₀⟩ := mkStandardStablePair_rankOne_coordinates v d s hc
  obtain ⟨σ, hσ⟩ := exists_perm_of_coordinate_labels
    (fun (u : ComplexPoint U) k => (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
      ((u ≫ a.pair.openTorsor.eps).left.appTop (AffineSpace.coord S k)))
    labels₀ labels (fun u => (coords₀ u).val) (fun u => (coordinates u).val) hcoord₀ hcoord
  intro g u
  apply Subtype.ext
  funext j
  rw [hσ (lift g u ≫ γ[(T).X, U]) j]
  have h0 := congrFun (congrArg Subtype.val (hEquiv₀ g u)) (σ j)
  refine h0.trans ?_
  change ((TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
      (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩ : ℂˣ) : ℂ) * (coords₀ u).val (σ j) =
    ((TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
      (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩ : ℂˣ) : ℂ) * (coordinates u).val j
  rw [hσ u j]

end HodgeAtoms
