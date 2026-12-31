module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_rings
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_entries_restricted.homogeneous_euler_entries.restricted_series_weighted

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum Classical

namespace HodgeAtoms
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- The three-point series on homogeneous basis vectors belongs to the domain
of the translated Euler coefficient map. -/
theorem restrictedCorrelatorSeries_finiteHomogeneous
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A) (s m : ℕ) (hms : m ≤ s)
    (φ : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces Y).1.1)
    (deg : Fin (s + 1) → ℕ)
    (hφ : ∀ j, ∃ (p : ℕ)
      (a : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree Y p)),
      deg j = 2 * p ∧
        (φ j).val = DirectSum.of _ (2 * p) ((complexCoefficients Y.analyticPoint (2 * p)).1.1 a))
    (hdeg : ∀ i : Fin (s + 1), m < i.val → ∃ k : ℕ, 2 ≤ k ∧ deg i = 2 * k)
    (L : ℕ)
    (e : Module.Basis (Fin (L + 1)) ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n))
    (cohomDegree : Fin (L + 1) → ℕ)
    (hcoh : ∀ i, ∃ x : Singular.Cohomology ℂ
      (TopCat.of (ComplexPoint Y.over)) (cohomDegree i),
      e i = DirectSum.of _ (cohomDegree i) x) :
    let d := TopologicalSpace.dim Y.scheme
    letI : SmoothOfRelativeDimension d Y.structureMap :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.scheme) Y.structureMap)
    letI : IsProper (Y.over.left ↘ Spec (.of ℂ)) := by
      change IsProper Y.structureMap
      exact IsProjective.isProper (f := Y.structureMap)
    letI : SmoothOfRelativeDimension d (Y.over.left ↘ Spec (.of ℂ)) := by
      change SmoothOfRelativeDimension d Y.structureMap
      infer_instance
    let k : {i : Fin (s + 1) // m < i.val} → ℕ := fun i => Classical.choose (hdeg i.val i.property)
    let hk : ∀ i, 2 ≤ k i := fun i => (Classical.choose_spec (hdeg i.val i.property)).1
    ∀ i j l, restrictedCorrelatorSeries Y A hA s m φ (e i) (e j) (e l) ∈
      (coefficientRings (F := ℂ) Y.over.left d A hA ℂ m s hms k hk).finiteHomogeneous := by
  intro d k hk i j l
  let : SmoothOfRelativeDimension d Y.structureMap :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.scheme) Y.structureMap)
  let : IsProper (Y.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper Y.structureMap)
  let : Smooth (Y.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (Smooth Y.structureMap)
  let : SmoothOfRelativeDimension d (Y.over.left ↘ Spec (.of ℂ)) :=
    inferInstanceAs (SmoothOfRelativeDimension d Y.structureMap)
  let T : TopCat := TopCat.of (ComplexPoint Y.over)
  have hkdeg : ∀ r, deg r.1 = 2 * k r := fun r => (Classical.choose_spec (hdeg r.1 r.2)).2
  have hψ : ∀ j, ∃ x, complexBettiToTauCeti T (restrictedBulkInsertion Y s φ j) = DirectSum.of
      (fun r => ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (deg j) x := by
    intro j
    obtain ⟨p, a, hp, hval⟩ := hφ j
    rw [hp]
    let c := (complexCoefficients Y.analyticPoint (2 * p)).1.1 a
    let c' := ((actualComplexPointSingularCohomologyULiftIso Y.over ℂ (2 * p)).toLinearEquiv.trans
      (complexBettiCompare T (2 * p))) c
    have hU : complexPointULiftToBetti Y.over (φ j).val = DirectSum.of _ (2 * p) c' := by
      rw [hval]
      change DirectSum.congrLinearEquiv _ _ = _
      rw [DirectSum.coe_congrLinearEquiv]
      exact DirectSum.lmap_of _ _ _
    refine ⟨(complexBettiCompare T (2 * p)).symm c', ?_⟩
    change complexBettiToTauCeti T (complexPointULiftToBetti Y.over (φ j).val) = _
    rw [hU]
    change DirectSum.congrLinearEquiv _ _ = _
    rw [DirectSum.coe_congrLinearEquiv]
    exact DirectSum.lmap_of _ _ _
  obtain ⟨x, hx⟩ := hcoh i
  obtain ⟨y, hy⟩ := hcoh j
  obtain ⟨z, hz⟩ := hcoh l
  have hw := restrictedCorrelatorSeries_weighted Y d A hA s m hms φ deg hψ hdeg k hkdeg
    (cohomDegree i) (cohomDegree j) (cohomDegree l) x y z
  dsimp only at hw
  rw [← hx, ← hy, ← hz] at hw
  let S := restrictedCorrelatorSeries Y A hA s m φ (e i) (e j) (e l)
  let W : ℤ := (cohomDegree i : ℤ) + cohomDegree j + cohomDegree l - 2 * d
  let rings := coefficientRings (F := ℂ) Y.over.left d A hA ℂ m s hms k hk
  refine (rings.finiteHomogeneous_mem_iff S).mpr
    ⟨1, fun _ => S, fun _ => W, fun _ => ⟨hw.1, ?_⟩, ?_⟩
  · intro β J hne
    change (2 : ℕ) • numericalTangentFirstChernDegree (k := ℂ) (X := Y.over.left) d β + _ = W
    rw [Finsupp.sum_fintype _ _ (by simp), Fintype.sum_option, nsmul_eq_mul]
    have hcomm (v : Option {i : Fin (s + 1) // m < i.val}) (z : ℤ) :
        (J v : ℤ) * z = z * (J v : ℤ) := mul_comm _ _
    simpa only [W, Nat.cast_ofNat, hcomm, add_assoc] using hw.2 β J hne
  · exact (Fin.sum_univ_one (fun _ : Fin 1 => S)).symm

end HodgeAtoms
