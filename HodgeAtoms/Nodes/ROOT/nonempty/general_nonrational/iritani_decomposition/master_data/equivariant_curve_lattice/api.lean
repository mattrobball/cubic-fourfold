module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.actual_effective_monoid_and_cones.api
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open coordinates_and_curve_monomials

universe v

set_option quotPrecheck false

local notation "S[" K "]" => Spec (CommRingCat.of K)
local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I

/-- The lattice uses the ordinary coordinate map and its image of the effective monoid. -/
theorem equivariantCurveLattice_coordinates
    {K : Type} [Field K] (R : Type v) [Semiring R]
    (X : Over S[K]) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (model : Σ T : Grp (Over S[K]), ModObj T.X Pline[S[K]] :=
      standardProjectiveLineScalingAction S[K])
    (g : degenerationGeometry X I model) :
    let XP1 : Over S[K] := X ⊗ Pline[S[K]]
    let pr1 := (fst X Pline[S[K]]).left
    let hpr1 : IsProper pr1 := by
      change IsProper (pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S[K]))
      infer_instance
    let hXP1 : IsProper XP1.hom := by
      rw [← Over.w (fst X Pline[S[K]])]
      infer_instance
    let phiHat := C[X,I].blowUpπ
    let hphiHat : IsProper phiHat := by
      let := LocallyOfFiniteType.isLocallyNoetherian XP1.hom
      exact Scheme.IdealSheafData.blowUp.isProper_π _
    let w := phiHat ≫ XP1.hom
    let hw : IsProper w := inferInstance
    let lat := equivariantCurveLattice (K := K) R X I r hr hcodim model g
    lat.1.2.1 = (coordinatesAndCurveMonomials (K := K) R X I r hr hcodim model g).2.1 ∧
      lat.2.1.1 = (effectiveNumericalCurveClasses w).map lat.1.2.1 := by
  intro XP1 pr1 hpr1 hXP1 phiHat hphiHat w hw lat
  constructor
  · rfl
  · exact actualEffectiveMonoidAndCones_fst lat.1.2.1 (effectiveNumericalCurveClasses w)

/-- The two cones in the equivariant curve lattice are obtained from its effective monoid by
adjoining the two chamber generators on each side. -/
theorem equivariantCurveLattice_cones
    {K : Type} [Field K] (R : Type v) [Semiring R]
    (X : Over S[K]) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (model : Σ T : Grp (Over S[K]), ModObj T.X Pline[S[K]] :=
      standardProjectiveLineScalingAction S[K])
    (g : degenerationGeometry X I model) :
    let lat := equivariantCurveLattice (K := K) R X I r hr hcodim model g
    lat.2.1.2.1 = lat.2.1.1 ⊔ AddSubmonoid.closure {(0, ![1, 0, -1])} ⊔
        AddSubmonoid.closure {(0, ![0, -1, 1])} ∧
      lat.2.1.2.2 = lat.2.1.1 ⊔ AddSubmonoid.closure {(0, ![0, 1, -1])} ⊔
        AddSubmonoid.closure {(0, ![0, 0, 1])} := by
  intro lat
  exact ⟨rfl, rfl⟩

/-- The lattice degree map is the curve-monomial grading in dimension `n`. -/
theorem equivariantCurveLattice_weight
    (X : Over S[ℂ]) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (model : Σ T : Grp (Over S[ℂ]), ModObj T.X Pline[S[ℂ]])
    (g : degenerationGeometry X I model)
    (n : ℕ) [SmoothOfRelativeDimension n X.hom] [IsProper (X.left ↘ S[ℂ])]
    [SmoothOfRelativeDimension n (X.left ↘ S[ℂ])] :
    let lat := equivariantCurveLattice ℂ X I r hr hcodim model g
    lat.1.2.2.2 = grading_of_curve_monomials.gradingOfCurveMonomials (k := ℂ) (X := X.left) n (r : ℤ) := by
  intro lat
  haveI : Smooth (X.left ↘ S[ℂ]) := inferInstanceAs (Smooth X.hom)
  have grading_eq (m : ℕ) [SmoothOfRelativeDimension m (X.left ↘ S[ℂ])] :
      grading_of_curve_monomials.gradingOfCurveMonomials (k := ℂ) (X := X.left) m (r : ℤ) =
        grading_of_curve_monomials.gradingOfCurveMonomials (k := ℂ) (X := X.left) n (r : ℤ) := by
    have hmn : m = n :=
      (SmoothOfRelativeDimension.dim_eq (X.left ↘ S[ℂ]) m).symm.trans
        (SmoothOfRelativeDimension.dim_eq (X.left ↘ S[ℂ]) n)
    subst m
    rfl
  refine @grading_eq _ ?_
  apply TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_of_topologicalKrullDim_eq X.hom
  change topologicalKrullDim X.left = WithBot.some (WithTop.some _)
  have decode (a : WithBot ℕ∞) (ha : a ≠ ⊥) (hb : a.unbot ha ≠ ⊤) :
      a = WithBot.some (WithTop.some ((a.unbot ha).untop hb)) :=
    (WithBot.coe_unbot a ha).symm.trans (congrArg WithBot.some (WithTop.coe_untop _ hb).symm)
  generalize_proofs
  exact decode _ (by assumption) (by assumption)

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
