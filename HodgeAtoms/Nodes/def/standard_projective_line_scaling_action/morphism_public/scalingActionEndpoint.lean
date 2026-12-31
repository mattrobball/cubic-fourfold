module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Hironaka.Algebra.Proj.BaseChange

/-!
# The standard scaling action on the projective line

The construction uses the two standard Proj charts, pulled back to the product with
the rank-one split torus on a singleton index type. The normalized homogeneous
coordinates are `[1:a t]` and `[a⁻¹ s:1]`. Projective space is the existing base change of Proj.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open MonoidalCategory CartesianMonoidalCategory

namespace HodgeAtoms

set_option quotPrecheck false

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

variable {k index : Type u} [CommRing k] [Subsingleton index] [Inhabited index]

local notation "S" => Spec (CommRingCat.of k)
local notation "T" => Grp.X (TauCeti.SplitTorus.groupScheme k index)
local notation "P" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
set_option hygiene false in
local notation "ℤᵘ" => ULift.{u} ℤ
local notation "𝒜" => homogeneousSubmodule (Fin 2) ℤᵘ
local notation "A" => MvPolynomial (Fin 2) ℤᵘ

local notation "q" => (pullback.snd (T).hom (P).hom ≫
  pullback.snd (terminal.from S) (terminal.from (Proj 𝒜)))







/-- The coordinate endpoint `i`: `i=0` is `[1:0]` and `i=1` is `[0:1]`. -/
@[blueprint "def.standard_projective_line_scaling_action.endpoint"]
noncomputable def scalingActionEndpoint {B : Scheme.{u}} (i : Fin 2) :
    𝟙_ (Over B) ⟶ Over.mk (ProjectiveSpace.toBase (Fin 2) B) := by
  classical
  let grading := homogeneousSubmodule (Fin 2) (ULift.{u} ℤ)
  let f : MvPolynomial (Fin 2) (ULift.{u} ℤ) →+* Γ(B, ⊤) :=
    eval₂Hom ((Int.castRingHom _).comp ULift.ringEquiv.toRingHom)
      (fun j => if j = i then 1 else 0)
  have hf : Ideal.map f (HomogeneousIdeal.irrelevant grading).toIdeal = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    rw [← show f (X i) = 1 by simp [f]]
    exact Ideal.mem_map_of_mem f
      (HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.zero_lt_one (isHomogeneous_X _ i))
  let g : B ⟶ Proj grading := AlgebraicGeometry.Proj.fromOfGlobalSections grading f hf
  exact Over.homMk (pullback.lift (𝟙 B) g (terminal.hom_ext _ _))
    (by exact pullback.lift_fst _ _ _)

end HodgeAtoms
