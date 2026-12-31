module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«6e340bac98ba7253a5cf4982».graded_loop_novikov_public.gradedLoopNovikovMonomial
public import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

variable (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    {model : Σ G : Grp (Over S), ModObj G.X Pline}
    (g : degenerationGeometry X I model)

/-- The effective equivariant Novikov monoid `NEN^T(W) = C_{X,ℕ}^∨ ∩ C_{X̃,ℕ}^∨` in the equivariant
curve lattice `N₁(X) × ℤ³` of `W = Bl_{Z × {0}}(X × ℙ¹)`. -/
def masterEquivariantEffectiveMonoid : AddSubmonoid (N₁[X] × (Fin 3 → ℤ)) :=
  let cones := (equivariantCurveLattice (K := ℂ) ℂ X I r hr hcodim model g).2.1
  cones.2.1 ⊓ cones.2.2


/-- The energy of an equivariant curve class for an ample real divisor class `ω` of `W`: the
ample energy of the ordinary part, and half of the energy of `x` for `S`. It is positive on
`NEN(W)`, on `S` and on `x S⁻¹`. -/
def masterEquivariantEnergy (ω : AmpleRealDivisorClass C[X,I].blowUp) :
    N₁[X] × (Fin 3 → ℤ) →+ ℝ :=
  let E := masterOrdinaryEnergy X I r hr hcodim g
    (masterOrdinaryCurveCoord_surjective X I r hr hcodim model g) ω
  let ordinary : N₁[X] × (Fin 3 → ℤ) →+ masterOrdinaryCoordinateSubgroup N₁[X] :=
    { toFun := fun v => ⟨(v.1, ![v.2 0, v.2 1, 0]), rfl⟩
      map_zero' := by
        apply Subtype.ext
        refine Prod.ext rfl ?_
        funext i
        fin_cases i <;> rfl
      map_add' := fun v w => by
        apply Subtype.ext
        refine Prod.ext rfl ?_
        funext i
        fin_cases i
        · rfl
        · rfl
        · exact (add_zero (0 : ℤ)).symm }
  let shift : N₁[X] × (Fin 3 → ℤ) →+ ℝ :=
    ((AddMonoidHom.mulRight (E ⟨(0, ![1, 0, 0]), rfl⟩ / 2)).comp (Int.castAddHom ℝ)).comp
      ((Pi.evalAddMonoidHom (fun _ : Fin 3 => ℤ) 2).comp (AddMonoidHom.snd N₁[X] (Fin 3 → ℤ)))
  E.comp ordinary + shift

/-- The graded completion `ℂ[z][[NEN^T(W)]]` of the monoid algebra of `NEN^T(W)` over `ℂ[z]`, with
`deg z = 2` and monomials of the degree of the equivariant curve lattice. -/
abbrev masterEquivariantNovikovAlgebra (ω : AmpleRealDivisorClass C[X,I].blowUp) : Type :=
  GradedLoopNovikov ℂ
    ((masterEquivariantEnergy X I r hr hcodim g ω).comp
      (masterEquivariantEffectiveMonoid X I r hr hcodim g).subtype)
    ((equivariantCurveLattice (K := ℂ) ℂ X I r hr hcodim model g).1.2.2.2.comp
      (masterEquivariantEffectiveMonoid X I r hr hcodim g).subtype)

end HodgeAtoms
