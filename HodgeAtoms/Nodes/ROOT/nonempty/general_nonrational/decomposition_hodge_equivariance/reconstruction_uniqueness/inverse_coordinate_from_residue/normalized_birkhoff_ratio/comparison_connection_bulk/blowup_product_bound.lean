module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.quantum
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finsupp.Multiset
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.transport
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.product_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fourier_connection_intertwining.base_fourier_maps.child1.lattice_independent_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.tangent_grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterDegenerationGeometryStandard
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading.api
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Multiset.Sort

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open scoped BigOperators Classical

namespace HodgeAtoms

local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- Lower bound on the loop exponent `(exY dd).2` of the blowup Novikov exponent map when a
basis coefficient of the ordinary bulk quantum product `bulkProdOrd` is nonzero, given a lower
bound `Wmin` on the lattice grading of `(exY dd).1` and an upper bound `Lmax` on the length of
the sorted primary insertion word of `P₁`. -/
theorem slice_bulk_blowup_product_bound
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    {nY : ℕ}
    (cY : Module.Basis (Fin nY) ℂ
      (OrdinaryCohomologyRing
        (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ))
    (dY : Fin nY → ℕ)
    (hcY : ∀ i, ∃ x, cY i = DirectSum.of _ (dY i) x)
    (BY : OrdinaryCohomologyRing
        (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing
        (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ))
    (corY : effectiveNumericalCurveClasses
        (smoothCenterBlowupVariety X I r hr codimension).structureMap → ℕ →
      List (OrdinaryCohomologyRing
        (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ) →
      Module.Dual ℂ (OrdinaryCohomologyRing
        (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ))
    (hInY : OrdinaryFundamentalSolutionInputs
      (smoothCenterBlowupVariety X I r hr codimension) BY corY) :
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let stride : ℕ := if Even r then 1 else 2
    let ex := masterFourierNovikovExponents X I r hr codimension g
    let exY (d : effectiveNumericalCurveClasses Xt.structureMap) :
        ((oneCycleGroup X.over.left ⧸
          (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
            (Fin 3 → ℤ)) × ℤ :=
      (((ex.2.1 d).1, (0 : Fin 3 → ℤ)), (stride : ℤ) * ((r : ℤ) - 1) * (ex.2.1 d).2 2)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let Dmax : ℕ := (Finset.univ : Finset (Fin nY)).sup dY
    ∀ (dd : effectiveNumericalCurveClasses Xt.structureMap)
      (P₁ : Fin nY →₀ ℕ) (i₀ α o : Fin nY) (Wmin : ℤ) (Lmax : ℕ),
      Wmin ≤ lat.1.2.2.2 (exY dd).1 →
      (P₁.toMultiset.sort (· ≤ ·)).length ≤ Lmax →
      cY.repr (bulkProdOrd Xt cY (fun j => decide (dY j % 2 = 1)) BY corY
        (cY i₀) (decide (dY i₀ % 2 = 1)) (cY α) dd P₁) o ≠ 0 →
      Wmin - (2 * (Dmax : ℤ) + (Lmax : ℤ) * (Dmax : ℤ)) ≤
        (exY dd).2 * (if Even (r : ℤ) then (2 : ℤ) else 1) := by
  intro Xt stride ex exY lat Dmax dd P₁ i₀ α o Wmin Lmax hW hL hrep
  have : IsProper (Xt.over.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (IsProper Xt.over.hom)
  have : SmoothOfRelativeDimension (TopologicalSpace.dim Xt.over.left)
      (Xt.over.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Xt.over.left) Xt.over.hom)
  have hsRam_eq : (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ) =
      (stride : ℤ) * ((r : ℤ) - 1) := by
    dsimp only [stride]
    rw [ramificationIndex_natCast (r : ℤ) (by exact_mod_cast hr)]
    by_cases he : Even r
    · have heZ : Even (r : ℤ) := by
        rcases he with ⟨k, hk⟩
        exact ⟨k, by omega⟩
      simp [he, heZ]
    · have heZ : ¬ Even (r : ℤ) := by
        rintro ⟨k, hk⟩
        apply he
        exact ⟨k.toNat, by omega⟩
      simp [he, heZ]
  have hlat_c1 :
      lat.1.2.2.2 (ex.2.1 dd) =
        2 * numericalTangentFirstChernDegree (k := ℂ) (X := Xt.over.left)
          (TopologicalSpace.dim Xt.over.left) dd := by
    have hdimX : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) X.over.hom :=
      inferInstance
    have hdimXt_X : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) Xt.over.hom :=
      smoothOfRelativeDimension_blowUpπ_comp_of_smooth X.over.hom (TopologicalSpace.dim X.over.left) I
    have : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left)
        (Xt.over.left ↘ Spec (CommRingCat.of ℂ)) := hdimXt_X
    have : IsProper (Over.mk (I.blowUpπ ≫ X.over.hom)).hom :=
      inferInstanceAs (IsProper Xt.over.hom)
    have : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left)
        (Over.mk (I.blowUpπ ≫ X.over.hom)).hom := hdimXt_X
    have hdim_eq : TopologicalSpace.dim Xt.over.left = TopologicalSpace.dim X.over.left :=
      SmoothOfRelativeDimension.dim_eq Xt.over.hom (TopologicalSpace.dim X.over.left)
    let gStd := masterDegenerationGeometryStandard g
    have hlat_indep := (equivariantCurveLattice_independent X I r hr codimension g gStd).2.2.2.2
    have hktg :=
      (kirwanTangentGrading X.over I r hr codimension gStd (TopologicalSpace.dim X.over.left)).2 dd
    have hbd := masterFourierNovikovExponents_blowup_apply X I r hr codimension g dd
    have heq1 : lat.1.2.2.2 (ex.2.1 dd) =
        HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actualNovikovGrading
          (Over.mk (I.blowUpπ ≫ X.over.hom)) (TopologicalSpace.dim X.over.left) dd := by
      dsimp only [lat, ex]
      rw [hlat_indep, hbd]
      exact hktg
    have htrans := actualNovikovGrading_transport
      (A := I.blowUp) (fA := I.blowUpπ ≫ X.over.hom)
      (B := Xt.over.left) (fB := Xt.over.hom)
      rfl (TopologicalSpace.dim X.over.left) (TopologicalSpace.dim Xt.over.left)
      hdim_eq.symm (hAd := hdimXt_X) (hBd := inferInstance) dd dd rfl
    exact heq1.trans (htrans.trans
      (actualNovikovGrading_eq_two_mul_numericalTangentFirstChernDegree
        Xt.over (TopologicalSpace.dim Xt.over.left) dd))
  have hexY_k_eq :
      (exY dd).2 * (if Even (r : ℤ) then (2 : ℤ) else 1) =
        lat.1.2.2.2 (exY dd).1 -
          2 * numericalTangentFirstChernDegree (k := ℂ) (X := Xt.over.left)
            (TopologicalSpace.dim Xt.over.left) dd := by
    have hw := weight_blowupSubstitution X I r hr codimension g (ex.2.1 dd)
    dsimp only at hw
    change lat.1.2.2.2 _ + _ * _ = lat.1.2.2.2 _ at hw
    have hsub1 : (blowupSubstitutionCoordinates
        (oneCycleGroup X.over.left ⧸
          (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker))
        (ramificationIndex (r : ℤ) (by exact_mod_cast hr))).1 (ex.2.1 dd) = (exY dd).1 := by
      rw [blowupSubstitution_fst_apply]
      have hbd := masterFourierNovikovExponents_blowup_apply X I r hr codimension g dd
      dsimp only [ex, exY]
      rw [hbd]
      refine Prod.ext rfl ?_
      funext j
      fin_cases j <;> simp
    have hsub2 : (blowupSubstitutionCoordinates
        (oneCycleGroup X.over.left ⧸
          (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker))
        (ramificationIndex (r : ℤ) (by exact_mod_cast hr))).2 (ex.2.1 dd) = (exY dd).2 := by
      rw [blowupSubstitution_snd_apply]
      dsimp only [exY]
      rw [hsRam_eq]
    rw [hsub1, hsub2, hlat_c1] at hw
    by_cases he : Even (r : ℤ) <;> simp [he] at hw ⊢ <;> linarith
  have hDmax : ∀ j : Fin nY, dY j ≤ Dmax := fun j => Finset.le_sup (Finset.mem_univ j)
  have hwt := bulkProdOrd_weight Xt cY dY hcY BY corY hInY i₀ α dd P₁ o hrep
  have hPsum : P₁.sum (fun j n => (n : ℤ) * ((dY j : ℤ) - 2)) ≤ (Lmax : ℤ) * (Dmax : ℤ) := by
    calc P₁.sum (fun j n => (n : ℤ) * ((dY j : ℤ) - 2))
        ≤ P₁.sum (fun _ n => (n : ℤ) * (Dmax : ℤ)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hd := hDmax j
          exact mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _)
      _ = ((Finsupp.degree P₁ : ℕ) : ℤ) * (Dmax : ℤ) := by
          rw [Finsupp.sum, ← Finset.sum_mul, Finsupp.degree_apply]
          push_cast
          rfl
      _ ≤ (Lmax : ℤ) * (Dmax : ℤ) := by
          have hdegL : Finsupp.degree P₁ = (P₁.toMultiset.sort (· ≤ ·)).length := by
            rw [Multiset.length_sort, Finsupp.card_toMultiset]
            rfl
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (hdegL ▸ hL)) (Int.natCast_nonneg _)
  have hi0 : (dY i₀ : ℤ) ≤ (Dmax : ℤ) := Int.ofNat_le.mpr (hDmax i₀)
  have hα : (dY α : ℤ) ≤ (Dmax : ℤ) := Int.ofNat_le.mpr (hDmax α)
  have ho : (0 : ℤ) ≤ (dY o : ℤ) := Int.natCast_nonneg (dY o)
  rw [hexY_k_eq]
  linarith

end HodgeAtoms
