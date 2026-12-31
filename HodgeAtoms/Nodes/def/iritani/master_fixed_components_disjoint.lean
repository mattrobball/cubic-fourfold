module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Action.Concrete
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "φ[" X "," I "]" => (Over.homMk (I).blowUpπ rfl : Bl[X,I] ⟶ X)

/-- The two coordinate endpoints of the complex projective line are different. -/
private theorem scalingActionEndpoint_zero_ne_one :
    scalingActionEndpoint (B := S) (0 : Fin 2) ≠ scalingActionEndpoint (B := S) (1 : Fin 2) := by
  intro hclose
  have h0 : ((scalingActionEndpoint (B := S) (0 : Fin 2)).left ≫
        Limits.pullback.snd (Limits.terminal.from S)
          (Limits.terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))))) ⁻¹ᵁ
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
          (MvPolynomial.X 1) = ⊥ := by
    rw [scalingActionEndpoint_preimage_basicOpen 0 1]
    rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), Scheme.basicOpen_zero]
  have h1 : ((scalingActionEndpoint (B := S) (1 : Fin 2)).left ≫
        Limits.pullback.snd (Limits.terminal.from S)
          (Limits.terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))))) ⁻¹ᵁ
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
          (MvPolynomial.X 1) = ⊤ := by
    rw [scalingActionEndpoint_preimage_basicOpen 1 1]
    rw [ite_eq_left rfl, Scheme.basicOpen_one]
  rw [hclose, h1] at h0
  obtain ⟨p⟩ : Nonempty (Spec (CommRingCat.of ℂ)) := inferInstance
  have hp : p ∈ (⊤ : (Spec (CommRingCat.of ℂ)).Opens) := trivial
  rw [h0] at hp
  simp at hp

/-- The projection to `ℙ¹` of a complex point of a slice `Y × {e}` is `e`. -/
private theorem slice_snd {X Y : Over S} (f : Y ⟶ X) (e : 𝟙_ (Over S) ⟶ Pline)
    (y : ComplexPoint Y) :
    (y ≫ f ≫ lift (𝟙 X) (toUnit X ≫ e)) ≫ snd X Pline = e := by
  rw [Category.assoc, Category.assoc, lift_snd, ← Category.assoc, ← Category.assoc,
    toUnit_unique ((y ≫ f) ≫ toUnit X) (𝟙 _), Category.id_comp]

variable {X : Over S} {I : X.left.IdealSheafData}
  (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

/-- The blowdown sends the center component to the zero slice over the center. -/
private theorem centerComponent_blowdown :
    g.centerComponent ≫ masterBlowupBlowdown X I =
      (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) ≫
        lift (𝟙 X) (toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2)) :=
  Over.OverMorphism.ext g.center_over

/-- A complex point of the component at infinity is not on the center component. -/
@[blueprint "master_infinity_center_disjoint"]
theorem masterInfinity_ne_center (x : ComplexPoint X) (z : ComplexPoint Z[X,I]) :
    x ≫ g.infinityComponent ≠ z ≫ g.centerComponent := by
  intro h
  have h1 := congrArg (fun q => (q ≫ masterBlowupBlowdown X I) ≫ snd X Pline) h
  rw [Category.assoc x, Category.assoc z, g.infinity_over, centerComponent_blowdown g,
    slice_snd, ← Category.id_comp (lift (𝟙 X) _), slice_snd] at h1
  exact scalingActionEndpoint_zero_ne_one h1.symm

/-- A complex point of the special component is not on the component at infinity. -/
@[blueprint "master_infinity_special_disjoint"]
theorem masterInfinity_ne_special (x : ComplexPoint X) (b : ComplexPoint Bl[X,I]) :
    x ≫ g.infinityComponent ≠ b ≫ g.special := by
  intro h
  have h1 := congrArg (fun q => (q ≫ masterBlowupBlowdown X I) ≫ snd X Pline) h
  rw [Category.assoc x, Category.assoc b, g.infinity_over, g.special_over,
    slice_snd, ← Category.id_comp (lift (𝟙 X) _), slice_snd] at h1
  exact scalingActionEndpoint_zero_ne_one h1.symm

/-- A complex point of the special component lying over a point outside the center is not on the
center component. -/
@[blueprint "master_center_special_disjoint"]
theorem masterCenter_ne_special (z : ComplexPoint Z[X,I]) (b : ComplexPoint Bl[X,I])
    (hb : (b ≫ φ[X,I]).left (IsLocalRing.closedPoint ℂ) ∉ Set.range I.subschemeι) :
    z ≫ g.centerComponent ≠ b ≫ g.special := by
  intro h
  have h1 := congrArg (fun q => (q ≫ masterBlowupBlowdown X I) ≫ fst X Pline) h
  rw [Category.assoc z, Category.assoc b, centerComponent_blowdown g, g.special_over,
    Category.assoc, Category.assoc, Category.assoc, Category.assoc, lift_fst,
    Category.comp_id, Category.comp_id] at h1
  apply hb
  rw [← h1]
  exact ⟨z.left (IsLocalRing.closedPoint ℂ), rfl⟩

end HodgeAtoms
