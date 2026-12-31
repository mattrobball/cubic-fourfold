module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.substitution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.clause_helpers

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped BigOperators Classical TensorProduct DirectSum

namespace HodgeAtoms

open BlowupCoefficientRings
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

set_option quotPrecheck false

section

variable (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A)
    (L : ℕ) (φ : Module.Basis (Fin (L + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)))
    (e : Fin (L + 1) → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (e i) a)
    (hunit : φ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Y.over))))
    (d : {a : ℕ // 0 < a} → ℕ)
    (j : Fin (L + 1) → {a : ℕ // 0 < a}) (hj : Function.Injective j)
    (hdegree : ∀ i, d (j i) = e i)
    (NX : Type) [AddCommGroup NX]
    (C : AddSubmonoid (NX × (Fin 3 → ℤ))) (degC : C →+ ℤ) (wt : C →+ ℝ)
    (hwt : ∀ c, 0 ≤ wt c)
    (κ : effectiveNumericalCurveClasses Y.over.hom →+ C) (hκ : Function.Injective κ)
    (hfinite : ∀ B : ℝ, {m | wt (κ m) ≤ B}.Finite)
    (hdeg : ∀ m, degC (κ m) = novikov_ring.actualNovikovGrading Y.over
      (TopologicalSpace.dim Y.over.left) m)
    (T : AlgCat ℂ)

local notation "MY" => effectiveNumericalCurveClasses Y.over.hom

local notation "PolyTgt" => coneBulkGradedCompletion ℂ (Polynomial ℂ)
  (AddMonoidAlgebra.gradeBy ℂ (multiplesHom ℤ 2))
  (AddMonoidAlgebra.gradeBy.isInternal (multiplesHom ℤ 2))
  (SetLike.one_mem_graded (AddMonoidAlgebra.gradeBy ℂ (multiplesHom ℤ 2)))
  (fun _ _ p q => SetLike.mul_mem_graded p.2 q.2)
  C degC wt hwt d

attribute [local irreducible] zBulkSeriesRing in
set_option cleanup.letToHave false in
/-- A target number read along the substitution of the `S`-variable from the completed Novikov
bulk substitution of a Novikov series is the sum of the coefficients of the series over all curve
classes substituted to the target monomial. No geometry of the target enters. -/
theorem coefficient_clause_of_novikov_substitution
    (hT : (PolyTgt).algebra = T)
    (f : novikovRing ℂ Y.over (TopologicalSpace.dim Y.over.left) A hA)
    (x : T)
    (hx : x = (novikovBulkSubstitution_exists Y A hA L φ e hφ hunit d j hj hdegree C degC wt
      hwt κ hκ hfinite hdeg T hT).exists.choose
        ((actualNovikovToBulk Y A hA L φ e hφ hunit).hom f))
    {s : ℕ} (hs : s ≠ 0) (q : NX × (Fin 3 → ℤ)) (k : ℤ)
    (mb : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
      Finset {a : {n : ℕ // 0 < n} // Odd (d a)}) (m : ℕ) (V : ℂ)
    (hbase : ∀ y : _, HEq x y →
      (∀ c0 : C, (blowupSubstitutionCoordinates NX s).1 c0.1 = q →
          (blowupSubstitutionCoordinates NX s).2 c0.1 = k →
        V = (coneBulkCoefficient (PolyTgt) c0 mb y).coeff m) ∧
      ((∀ c0 : C, (blowupSubstitutionCoordinates NX s).1 c0.1 = q →
          (blowupSubstitutionCoordinates NX s).2 c0.1 ≠ k) → V = 0))
    (push : MY → NX × (Fin 3 → ℤ)) (laur : MY → ℤ)
    (h1 : ∀ δ, (blowupSubstitutionCoordinates NX s).1 (κ δ).1 = push δ)
    (h2 : ∀ δ, (blowupSubstitutionCoordinates NX s).2 (κ δ).1 = laur δ)
    {P : MY → Prop} {iP : ∀ δ, Decidable (P δ)}
    (hP : ∀ δ, P δ ↔ q = push δ ∧ mb = (0, ∅) ∧ m = 0 ∧ k = laur δ) :
    (Function.support fun δ : MY => @ite ℂ (P δ) (iP δ) (f.val.coeff δ) 0).Finite ∧
      V = ∑ᶠ δ : MY, @ite ℂ (P δ) (iP δ) (f.val.coeff δ) 0 := by
  classical
  let y : degreewiseBulkCoordinateCompletion (PolyTgt).quotData :=
    cast (congrArg (fun A : AlgCat ℂ => (A : Type)) (hT.symm.trans (PolyTgt).algebra_eq)) x
  have hxy : HEq x y := (cast_heq _ _).symm
  have hR (c0 : C) := novikovBulkSubstitution_central_coefficient Y A hA L φ e hφ hunit d j hj
    hdegree C degC wt hwt κ hκ hfinite hdeg T hT f y ((heq_of_eq hx.symm).trans hxy) c0 mb m
  have hbase' := hbase y hxy
  clear_value y
  refine coefficient_clause_of_substitution (κ := ⇑κ) (Q := mb = (0, ∅) ∧ m = 0)
    (R := fun c0 : C => (coneBulkCoefficient (PolyTgt) c0 mb y).coeff m) (g := fun δ => f.val.coeff δ)
    hs hbase' (iR := fun _ _ => Classical.propDecidable _) (fun δ => ?_) (fun c0 => by convert hR c0)
  rw [h1 δ, h2 δ, hP δ]
  exact ⟨fun h => ⟨⟨h.1.symm, h.2.2.2.symm⟩, h.2.1, h.2.2.1⟩,
    fun h => ⟨h.1.1.symm, h.2.1, h.2.2, h.1.2.symm⟩⟩

end

end HodgeAtoms
