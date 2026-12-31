module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.hodge_realization_low_degrees.hodge_number_table
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.complex_points_projective_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.hodge_type_range
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison
public import Other.AlgebraicGeometry.Hodge.FiltrationDegreeZero
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hodge_decomposition
public import Mathlib.Algebra.Field.ULift
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.Topology.Category.TopCat.Monoidal
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import TauCeti.Topology.Algebra.Module.FiniteDimension

public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ComplexPoint
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Let `X` be an integral smooth projective scheme over `ℂ` of relative dimension `d`. If every
Hodge piece of degree `k` other than the one of type `(a,b)`, where `a + b = k`, is zero, then the
piece of type `(a,b)` is all of `H_dR^k(X)`. -/
theorem hodgePiece_eq_top_of_forall_ne
    (X : Over (Spec ↧ℂ)) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (d : ℕ) [SmoothOfRelativeDimension d X.hom] (a b k : ℕ) (hab : a + b = k)
    (h : ∀ p q : ℕ, p + q = k → (p ≠ a ∨ q ≠ b) → hodgePiece X (p : ℤ) (q : ℤ) (k : ℤ) = ⊥) :
    hodgePiece X (a : ℤ) (b : ℤ) (k : ℤ) = ⊤ := by
  letI : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (ComplexPoint X) :=
    IsManifold.restrictScalars_of_ne_zero ∞ (m := ω) (by norm_num) inferInstance
  obtain ⟨Φ, hΦ⟩ := hodgeComponent_hodgePiece_comparison X d
  have hint := (hodgeDecomposition (E := Fin d → ℂ) (ComplexPoint X) k
    (complexPoint_projective_embedding X d)).1
  have htop := hint.submodule_iSup_eq_top
  have hle : ∀ i : ↥(Finset.antidiagonal k),
      ((Finset.mem_antidiagonal.mp i.property) ▸
        (deRhamClass (E := Fin d → ℂ) (ComplexPoint X)).2 i.val.1 i.val.2) ≤
      (hodgePiece X (a : ℤ) (b : ℤ) (k : ℤ)).comap (Φ k).toLinearMap := by
    rintro ⟨⟨p, q⟩, hi⟩
    have hpq : p + q = k := Finset.mem_antidiagonal.mp hi
    subst hpq
    intro x hx
    have hxp : Φ (p + q) x ∈ hodgePiece X (p : ℤ) (q : ℤ) ((p + q : ℕ) : ℤ) := by
      rw [← hΦ p q]
      exact Submodule.mem_map_of_mem hx
    by_cases hc : p = a ∧ q = b
    · obtain ⟨rfl, rfl⟩ := hc
      exact hxp
    · rw [h p q rfl (by tauto)] at hxp
      have hzero : Φ (p + q) x = 0 := by simpa using hxp
      simp [hzero]
  refine eq_top_iff.2 fun y _ => ?_
  have hy : (Φ k).symm y ∈ (hodgePiece X (a : ℤ) (b : ℤ) (k : ℤ)).comap (Φ k).toLinearMap :=
    (iSup_le hle) (htop ▸ Submodule.mem_top)
  simpa using hy

/-- In degrees 0, 2, 6 and 8 the Hodge decomposition is the single diagonal piece. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.hodge_realization_low_degrees"]
theorem hodge_realization_low_degrees
    (X : Over (Spec ↧ℂ)) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [SmoothOfRelativeDimension 4 X.hom]
    (h0 : ∀ q : ℕ, q ≤ 4 →
      letI : X.left.Over (Spec ↧ℂ) := ⟨X.hom⟩
      letI : Module ℂ (Cohomology (SheafOfModules.unit X.left.ringCatSheaf) q) :=
        AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ X.left
          (SheafOfModules.unit X.left.ringCatSheaf) q
      if q = 0 then
        Module.finrank ℂ
          (Cohomology (SheafOfModules.unit X.left.ringCatSheaf) q) = 1
      else
        Subsingleton (Cohomology (SheafOfModules.unit X.left.ringCatSheaf) q))
    (e0 : ∀ q : ℕ, q ≤ 4 →
      letI : X.left.Over (Spec ↧ℂ) := ⟨X.hom⟩
      letI : Module ℂ (Cohomology (SheafOfModules.unit X.left.ringCatSheaf) q) :=
        AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ X.left
          (SheafOfModules.unit X.left.ringCatSheaf) q
      Cohomology (SheafOfModules.unit X.left.ringCatSheaf) q ≃ₗ[ℂ]
        hodgePiece X 0 q q)
    (h1 : ∀ q : ℕ, q ≤ 4 →
      letI : X.left.Over (Spec ↧ℂ) := ⟨X.hom⟩
      letI : Module ℂ (Cohomology
        (letI : (X.left).Over (Spec (CommRingCat.of ℂ)) := ⟨X.hom⟩;
          (X.left).relativeDifferentials ℂ) q) :=
        AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ X.left
          (letI : (X.left).Over (Spec (CommRingCat.of ℂ)) := ⟨X.hom⟩;
            (X.left).relativeDifferentials ℂ) q
      if q = 1 ∨ q = 3 then
        Module.finrank ℂ (Cohomology
          (letI : (X.left).Over (Spec (CommRingCat.of ℂ)) := ⟨X.hom⟩;
            (X.left).relativeDifferentials ℂ) q) = 1
      else
        Subsingleton (Cohomology
          (letI : (X.left).Over (Spec (CommRingCat.of ℂ)) := ⟨X.hom⟩;
            (X.left).relativeDifferentials ℂ) q))
    (e1 : ∀ q : ℕ, q ≤ 4 →
      letI : X.left.Over (Spec ↧ℂ) := ⟨X.hom⟩
      letI : Module ℂ (Cohomology
        (letI : (X.left).Over (Spec (CommRingCat.of ℂ)) := ⟨X.hom⟩;
          (X.left).relativeDifferentials ℂ) q) :=
        AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ X.left
          (letI : (X.left).Over (Spec (CommRingCat.of ℂ)) := ⟨X.hom⟩;
            (X.left).relativeDifferentials ℂ) q
      Cohomology
        (letI : (X.left).Over (Spec (CommRingCat.of ℂ)) := ⟨X.hom⟩;
          (X.left).relativeDifferentials ℂ) q ≃ₗ[ℂ] hodgePiece X 1 q (1 + q))
    (conj : ∀ p q : ℤ, 0 ≤ p → p ≤ 4 → 0 ≤ q → q ≤ 4 →
      hodgePiece X p q (p + q) ≃ₛₗ[starRingEnd ℂ] hodgePiece X q p (p + q))
    (dual : ∀ p q : ℤ, 0 ≤ p → p ≤ 4 → 0 ≤ q → q ≤ 4 →
      hodgePiece X p q (p + q) ≃ₗ[ℂ]
        hodgePiece X (4 - p) (4 - q) (8 - p - q)) :
    (Module.finrank ℂ (hodgePiece X 0 0 0) = 1 ∧ hodgePiece X 0 0 0 = ⊤) ∧
      (Module.finrank ℂ (hodgePiece X 1 1 2) = 1 ∧ hodgePiece X 1 1 2 = ⊤) ∧
      (Module.finrank ℂ (hodgePiece X 3 3 6) = 1 ∧ hodgePiece X 3 3 6 = ⊤) ∧
      (Module.finrank ℂ (hodgePiece X 4 4 8) = 1 ∧ hodgePiece X 4 4 8 = ⊤) := by
  obtain ⟨⟨r0, r1, r3, r4⟩, v02, v20, v24, v42⟩ :=
    hodge_number_table X h0 e0 h1 e1 conj dual
  have hdim : (TopologicalSpace.dim X.left : ℤ) = 4 := by
    exact_mod_cast SmoothOfRelativeDimension.dim_eq (f := X.hom) 4
  have big : ∀ p q n : ℤ, 4 < p ∨ 4 < q → hodgePiece X p q n = ⊥ := fun p q n hpq =>
    hodgeTypeRange X p q n (by rw [hdim]; exact hpq)
  refine ⟨⟨r0, hodgePiece_zero_eq_top X 0⟩, ⟨r1, ?_⟩, ⟨r3, ?_⟩, ⟨r4, ?_⟩⟩
  · refine hodgePiece_eq_top_of_forall_ne X 4 1 1 2 rfl fun p q hpq hne => ?_
    have hq : q = 2 - p := by omega
    have hp : p ≤ 2 := by omega
    subst hq
    interval_cases p
    · exact v02
    · exact absurd hne (by simp)
    · exact v20
  · refine hodgePiece_eq_top_of_forall_ne X 4 3 3 6 rfl fun p q hpq hne => ?_
    have hq : q = 6 - p := by omega
    have hp : p ≤ 6 := by omega
    subst hq
    interval_cases p
    · exact big _ _ _ (Or.inr (by norm_num))
    · exact big _ _ _ (Or.inr (by norm_num))
    · exact v24
    · exact absurd hne (by simp)
    · exact v42
    · exact big _ _ _ (Or.inl (by norm_num))
    · exact big _ _ _ (Or.inl (by norm_num))
  · refine hodgePiece_eq_top_of_forall_ne X 4 4 4 8 rfl fun p q hpq hne => ?_
    by_cases hp : 4 < p
    · exact big _ _ _ (Or.inl (by exact_mod_cast hp))
    · by_cases hq' : 4 < q
      · exact big _ _ _ (Or.inr (by exact_mod_cast hq'))
      · omega

end HodgeAtoms
