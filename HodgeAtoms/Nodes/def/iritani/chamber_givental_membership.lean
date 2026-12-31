module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.chamber_bulk_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology
public import Mathlib.Algebra.Algebra.Equiv
import HodgeAtoms.Blueprint.Attr

public noncomputable section

open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped DirectSum
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse

namespace HodgeAtoms

-- Preserve the dependent lets in the chamber cone test.
set_option cleanup.letToHave false in
/-- Chamber Givental membership is the conjunction of two groups of
conditions, not a consequence of the first group alone. Structural
conditions: the Kirwan exponent map has range contained in `C`, sends `0`
to `0`, and is additive, injective and grade preserving; the chamber
admits a strictly positive interior dual weight; and the weight sublevels
are finite for every positive interior dual weight. Realization and cone
conditions: for every such weight and every homogeneous unit-adapted
basis, the Fourier coefficients of a primary map, a regular factor and a
scaled loop are realized over the actual completed chamber algebra, the
regular factor has finitely many nonzero modes at each filtration stage,
a continuous graded Novikov extension with the prescribed coefficients
exists, and the scaled loop is on the ordinary Givental cone after the
dual Kirwan extension, for every such extension. Arbitrary data
satisfying only the structural conditions need not satisfy these
realization and cone conditions.
The coefficient field is fixed to `ℂ` for the scalar complex case of
Iritani section 4.3 and Corollary 4.11, specialising the general cone-bulk
completion through `iritani_chamber_bulk_completion`. The ordinary
Novikov map is specified by its coefficients on the Kirwan image
and by zero coefficients away from that image and in positive bulk order. -/
@[blueprint "iritani_chamber_givental_membership"]
def ChamberGiventalMembership (Y : SmoothProjectiveComplexVariety)
    {Λ J : Type} [AddCommMonoid Λ] [LinearOrder J]
    (C : AddSubmonoid Λ) (curveDegree : Λ →+ ℤ)
    (e : J ≃ {a : ℕ // 0 < a}) (d : J → ℕ)
    (kirwanExponent : effectiveNumericalCurveClasses Y.structureMap → Λ)
    (primary : Λ → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (regular : Λ → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (scaled : Λ → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) : Prop :=
  open scoped Classical in
  Set.range kirwanExponent ⊆ (C : Set Λ) ∧
  kirwanExponent 0 = 0 ∧
  (∀ a b, kirwanExponent (a + b) = kirwanExponent a + kirwanExponent b) ∧
  Function.Injective kirwanExponent ∧
  (letI := smoothOfRelativeDimension_dim Y
   ∀ a, curveDegree (kirwanExponent a) =
     novikov_ring.actualNovikovGrading Y.over (TopologicalSpace.dim Y.over.left) a) ∧
  (∃ weight : Λ →+ ℝ, (∀ l ∈ C, l ≠ 0 → 0 < weight l) ∧
    weight ∈ @interior _
        (TopologicalSpace.induced (fun f : Λ →+ ℝ => (f : Λ → ℝ)) inferInstance)
        {f | ∀ c : C, 0 ≤ f c.val}) ∧
  (∀ (weight : Λ →+ ℝ) (hpos : ∀ l ∈ C, l ≠ 0 → 0 < weight l),
    weight ∈ @interior _
        (TopologicalSpace.induced (fun f : Λ →+ ℝ => (f : Λ → ℝ)) inferInstance)
        {f | ∀ c : C, 0 ≤ f c.val} →
    ∀ B : ℝ, {a | weight (kirwanExponent a) ≤ B}.Finite) ∧
  ∀ (weight : Λ →+ ℝ) (hpos : ∀ l ∈ C, l ≠ 0 → 0 < weight l),
    weight ∈ @interior _
        (TopologicalSpace.induced (fun f : Λ →+ ℝ => (f : Λ → ℝ)) inferInstance)
        {f | ∀ c : C, 0 ≤ f c.val} →
    let hweight (c : C) : 0 ≤ weight c.val := by
      rcases eq_or_ne c.val 0 with hc | hc
      · rw [hc, map_zero]
      · exact (hpos c.val c.property hc).le
    let deg := curveDegree.comp C.subtype
    let wt := weight.comp C.subtype
    let data := chamberBulkCompletion C deg wt hweight (d ∘ e.symm)
    let A := ↥(coneBulkCompletedAlgebra data)
    let q := data.quotData
    let coeff (x : A) (l : Λ) (m : J →₀ ℕ) : ℂ :=
      if hl : l ∈ C then
        chamberBulkCoefficient e d data x ⟨l, hl⟩ m
      else 0
    ∀ (ample : InvertibleSheaf Y.scheme) (hample : IsAmple Y.scheme ample)
      (L : ℕ) [NeZero L]
      (φ : Module.Basis (Fin L) ℂ (⨁ j, OrdinaryPiece (ComplexPoint Y.over) j))
      (degree : Fin L → ℕ) (cls : ∀ i, OrdinaryPiece (ComplexPoint Y.over) (degree i))
      (hcls : ∀ i, φ i = DirectSum.lof ℂ ℕ (OrdinaryPiece (ComplexPoint Y.over)) (degree i) (cls i))
      (unitIndex : Fin L) (hunit : degree unitIndex = 0)
      (hone : φ unitIndex = (1 : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
      [g : SupercommutativeRing A] [u : UniformSpace A]
      [IsUniformAddGroup A] [IsTopologicalRing A] [T2Space A]
      (grading : ℤ × ZMod 2 → Submodule ℂ A) (parity : ZMod 2 → Submodule ℂ A)
      (F : ℕ → Ideal A),
      (∀ w, (grading w).toAddSubgroup = g.grading w) →
      IsActualConeBulkStructure data (AlgEquiv.refl : A ≃ₐ[ℂ] A) grading parity F →
      u.toTopologicalSpace = degreewiseCompletionTopology q →
      ∀ (hF : (∀ w, IsComplete (g.grading w : Set A)) ∧
          ∀ U ∈ nhds (0 : A), ∃ n, (F n : Set A) ⊆ U),
      ∃ (τ : Fin L → A) (v : ℕ → Fin L → A) (point : ℤ → Fin L → A),
        (∀ i l m, coeff (τ i) l m = φ.repr (primary l m) i) ∧
        (∀ n i l m, coeff (v n i) l m = φ.repr ((regular l m).coeff n) i) ∧
        (∀ j, {ni : ℕ × Fin L | v ni.1 ni.2 ∉ F j}.Finite) ∧
        (∀ n i l m, coeff (point n i) l m = φ.repr (scaled l m n) i) ∧
        (letI := smoothOfRelativeDimension_dim Y
         let R := ↥(novikovRing ℂ Y.over (TopologicalSpace.dim Y.over.left) ample hample)
         (∃ (κ : R →A[ℂ] A) (hκcont : Continuous κ)
           (hκgraded : ∀ w r, (∀ a, r.val.coeff a ≠ 0 →
              novikov_ring.actualNovikovGrading Y.over (TopologicalSpace.dim Y.over.left) a = w) →
             κ r ∈ g.grading (w, 0)),
           ∀ r (c : C) m, coeff (κ r) c.val m =
             if m = 0 then ∑ᶠ a, if kirwanExponent a = c.val then r.val.coeff a else 0 else 0) ∧
         ∀ (κ : R →A[ℂ] A) (hκcont : Continuous κ)
           (hκgraded : ∀ w r, (∀ a, r.val.coeff a ≠ 0 →
              novikov_ring.actualNovikovGrading Y.over (TopologicalSpace.dim Y.over.left) a = w) →
             κ r ∈ g.grading (w, 0)),
           (∀ r (c : C) m, coeff (κ r) c.val m =
             if m = 0 then ∑ᶠ a, if kirwanExponent a = c.val then r.val.coeff a else 0 else 0) →
           point ∈ (actualGenusZeroGiventalCone Y ample hample φ degree cls hcls
             unitIndex hunit hone).2 A F hF κ hκcont hκgraded)

end HodgeAtoms
