module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.tangent_determinant
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.grading_of_curve_monomials
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

/-- The degree of the equivariant curve lattice in coordinates: twice the first Chern degree of
the class on `X`, plus four times the first exponent, `2 r` times the second exponent and twice
the third exponent. -/
theorem equivariantCurveLattice_degree_apply
    (X : Over S) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] [IsProper X.hom]
    (I : X.left.IdealSheafData) [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (model : Σ T : Grp (Over S), ModObj T.X Pline)
    (g : degenerationGeometry X I model)
    (n : ℕ) [hn : SmoothOfRelativeDimension n X.hom]
    (x : oneCycleGroup X.left ⧸ (⨅ L : InvertibleSheaf X.left, (oneCyclePairing X.hom L).ker))
    (v : Fin 3 → ℤ) :
    letI : X.left.Over (Spec (.of ℂ)) := ⟨X.hom⟩
    letI : SmoothOfRelativeDimension n (X.left ↘ Spec (.of ℂ)) := hn
    (equivariantCurveLattice ℂ X I r hr hcodim model g).1.2.2.2 (x, v) =
      2 * degreeOnNumericalQuotient X.hom (tangentDeterminant (R := ℂ) (X := X.left) n) x +
        4 * v 0 + 2 * (r : ℤ) * v 1 + 2 * v 2 := by
  let : X.left.Over (Spec (.of ℂ)) := ⟨X.hom⟩
  let : IsProper (X.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper X.hom)
  let : SmoothOfRelativeDimension n (X.left ↘ Spec (.of ℂ)) := hn
  let : Smooth (X.left ↘ Spec (.of ℂ)) := inferInstanceAs (Smooth X.hom)
  have grading_eq (m : ℕ) [SmoothOfRelativeDimension m (X.left ↘ Spec (.of ℂ))] :
      gradingOfCurveMonomials (k := ℂ) (X := X.left) m (r : ℤ) =
        gradingOfCurveMonomials (k := ℂ) (X := X.left) n (r : ℤ) := by
    have hmn : m = n :=
      (SmoothOfRelativeDimension.dim_eq (X.left ↘ Spec (.of ℂ)) m).symm.trans
        (SmoothOfRelativeDimension.dim_eq (X.left ↘ Spec (.of ℂ)) n)
    subst m
    rfl
  have hdegree : (equivariantCurveLattice ℂ X I r hr hcodim model g).1.2.2.2 =
      gradingOfCurveMonomials (k := ℂ) (X := X.left) n (r : ℤ) := by
    refine @grading_eq _ ?_
    apply smoothOfRelativeDimension_of_topologicalKrullDim_eq X.hom
    change topologicalKrullDim X.left = WithBot.some (WithTop.some _)
    have decode (a : WithBot ℕ∞) (ha : a ≠ ⊥) (hb : a.unbot ha ≠ ⊤) :
        a = WithBot.some (WithTop.some ((a.unbot ha).untop hb)) :=
      (WithBot.coe_unbot a ha).symm.trans (congrArg WithBot.some (WithTop.coe_untop _ hb).symm)
    generalize_proofs
    exact decode _ (by assumption) (by assumption)
  rw [hdegree]
  rfl

end HodgeAtoms
