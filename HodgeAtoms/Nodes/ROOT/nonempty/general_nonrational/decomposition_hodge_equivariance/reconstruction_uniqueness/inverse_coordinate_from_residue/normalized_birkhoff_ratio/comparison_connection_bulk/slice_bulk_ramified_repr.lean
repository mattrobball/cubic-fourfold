module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
public import HodgeAtoms.Nodes.«def».iritani.coordinate_inverse
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_connection_data
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_blowup_map
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_base_map
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_master_coordinates
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.quantum
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
import HodgeAtoms.Nodes.«def».iritani.finite_slice_blowup_map.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_base_map.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_center_map.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.degrees
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.initial
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.energy_extension
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.product_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.tangent_grading
public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj DirectSum BigOperators Classical AlgebraicGeometry ContDiff Manifold TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward
open TauCeti

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))

local notation "Idx(" a "," b "," r ")" => (Σ q, a q) ⊕ (Σ q, Fin (r - 1) × b q)
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- The two successive divisibility tests are equivalent to the full ramification test. -/
@[blueprint "HodgeAtoms.slice_bulk_ramified_repr"]
theorem slice_bulk_ramified_repr
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ampleW : AmpleRealDivisorClass C[X.over,I].blowUp)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i = unitClass (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i = unitClass (TopCat.of (ComplexPoint Z[X.over,I])))
    {N : ℕ} (frame : MasterEquivariantFrame X I g N)
    (P : MasterFourierParameterSpace X I r hr codimension g
      (fun (a : Fin N ×ₗ ℕ) => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)))
    (one : Fin N) (hOne : frame.basis one = 1)
    (hP : GeometricFourierUnitFactorization X I r hr codimension g N frame.basis one frame.degree P)
    [Fintype (Idx(ιX,ιZ,r))] [LinearOrder (Idx(ιX,ιZ,r))]
    [Fintype (Σ q, ιX q)] [Fintype (Σ q, ιZ q)]
    (bXt : Module.Basis (Idx(ιX,ιZ,r)) ℂ (OrdinaryCohomologyRing
      (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ)) :
    let K := Idx(ιX,ιZ,r)
    let IX := Σ d, ιX d
    let uX := hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let uZ := hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let maps := finiteSliceNormalizedSeries X I r hr codimension g h bX bZ uX uZ N
      frame.basis one frame.degree hOne frame.homogeneous P hP bXt ampleW
    let Wdeg := (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1
    let stride : ℕ := if Even r then 1 else 2
    let sRam : ℤ := (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ)
    let L := (N₁[X.over] × (Fin 3 → ℤ)) × ℤ
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let HY := OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ
    let aExp : N₁[X.over] × (Fin 3 → ℤ) := (0, ![0, -1, 1])
    let τY_slice (l : L) (m : K →₀ ℕ) : HY :=
      if l.1 ∈ Wdeg ∧ sRam ∣ l.2 then
        finiteSliceBlowupMap X I r hr codimension g h bX bZ uX uZ N frame.basis frame.degree P
          inferInstance inferInstance (l.1 + (l.2 / sRam) • aExp) m
      else 0
    let τX_slice (l : L) (m : K →₀ ℕ) : HX :=
      if l.1 ∈ Wdeg ∧ sRam ∣ l.2 then
        finiteSliceBaseMap X I r hr codimension g h bX bZ uX uZ N frame.basis frame.degree P
          inferInstance inferInstance (l.1 + (l.2 / sRam) • aExp) m
      else 0
    (∀ (i : K) (d : Wdeg) (m : K →₀ ℕ) (k : ℤ),
      (if (stride : ℤ) ∣ k then (((maps.1 i).coeff d).coeff m).coeff (k / stride) else 0) =
        bXt.repr (τY_slice (d.val, k) m) i) ∧
    (∀ (i : IX) (d : Wdeg) (m : K →₀ ℕ) (k : ℤ),
      (if (stride : ℤ) ∣ k then (((maps.2.1 i).coeff d).coeff m).coeff (k / stride) else 0) =
        (bX i.1).repr ((τX_slice (d.val, k) m) i.1) i.2) := by
  intro K IX uX uZ Xt maps Wdeg stride sRam L HX HY aExp τY_slice τX_slice
  have hstride_pos_nat : 0 < stride := by
    by_cases h : Even r <;> simp [stride, h]
  have hstride_pos : (0 : ℤ) < (stride : ℤ) := by exact_mod_cast hstride_pos_nat
  have hr1_pos : (0 : ℤ) < (r : ℤ) - 1 := by omega
  have hr1_nat_cast : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hsRam_eq : sRam = (stride : ℤ) * ((r : ℤ) - 1) := by
    dsimp only [sRam, stride]
    rw [ramificationIndex_natCast (r : ℤ) (by exact_mod_cast hr)]
    by_cases he : Even r
    · have heZ : Even (r : ℤ) := by rcases he with ⟨k, hk⟩; exact ⟨k, by omega⟩
      rw [ite_eq_left he, ite_eq_left heZ]; simp
    · have heZ : ¬ Even (r : ℤ) := by
        rintro ⟨k, hk⟩; apply he
        have hk0 : 0 ≤ k := by omega
        exact ⟨k.toNat, by omega⟩
      rw [ite_eq_right he, ite_eq_right heZ]; simp
  have hsRam_pos : (0 : ℤ) < sRam := by rw [hsRam_eq]; exact mul_pos hstride_pos hr1_pos
  have hdiv_sRam : ∀ k : ℤ, sRam ∣ k ↔ (stride : ℤ) ∣ k ∧ ((r - 1 : ℕ) : ℤ) ∣ (k / (stride : ℤ)) := by
    intro k
    rw [hsRam_eq, ← hr1_nat_cast]
    constructor
    · rintro ⟨q, rfl⟩
      refine ⟨⟨((r - 1 : ℕ) : ℤ) * q, by ring⟩, ⟨q, ?_⟩⟩
      rw [mul_assoc, Int.mul_ediv_cancel_left _ (ne_of_gt hstride_pos)]
    · rintro ⟨⟨a, rfl⟩, ⟨q, hq⟩⟩
      rw [Int.mul_ediv_cancel_left _ (ne_of_gt hstride_pos)] at hq
      exact ⟨q, by rw [hq]; ring⟩
  have hdiv_ediv : ∀ k : ℤ, sRam ∣ k → (k / (stride : ℤ)) / ((r - 1 : ℕ) : ℤ) = k / sRam := by
    intro k hk
    obtain ⟨q, rfl⟩ := hk
    rw [Int.mul_ediv_cancel_left _ (ne_of_gt hsRam_pos), hsRam_eq, ← hr1_nat_cast, mul_assoc,
      Int.mul_ediv_cancel_left _ (ne_of_gt hstride_pos),
      Int.mul_ediv_cancel_left _ (by rw [hr1_nat_cast]; exact ne_of_gt hr1_pos)]
  have hcoeff := finiteSliceNormalizedSeries_coeff X I r hr codimension g h bX bZ uX uZ N
    frame.basis one frame.degree hOne frame.homogeneous P hP bXt ampleW
  constructor
  · intro i d m k
    rw [hcoeff.1 i d m (k / stride)]
    dsimp only [τY_slice]
    by_cases hdiv : sRam ∣ k
    · have h1 := (hdiv_sRam k).mp hdiv
      rw [ite_eq_left h1.1, ite_eq_left h1.2, ite_eq_left ⟨d.property, hdiv⟩, hdiv_ediv k hdiv]
    · rw [ite_eq_right (fun h : d.val ∈ Wdeg ∧ sRam ∣ k => hdiv h.2), map_zero, Finsupp.zero_apply]
      by_cases h1 : (stride : ℤ) ∣ k
      · have h2 : ¬ ((r - 1 : ℕ) : ℤ) ∣ (k / (stride : ℤ)) := fun h2 => hdiv ((hdiv_sRam k).mpr ⟨h1, h2⟩)
        rw [ite_eq_left h1, ite_eq_right h2]
      · rw [ite_eq_right h1]
  · intro i d m k
    dsimp only [τX_slice]
    by_cases hdiv : sRam ∣ k
    · have h1 := (hdiv_sRam k).mp hdiv
      rw [ite_eq_left h1.1, hcoeff.2.1 i d m (k / stride), ite_eq_left h1.2,
        ite_eq_left ⟨d.property, hdiv⟩, hdiv_ediv k hdiv]
    · rw [ite_eq_right (fun h : d.val ∈ Wdeg ∧ sRam ∣ k => hdiv h.2), DirectSum.zero_apply, map_zero, Finsupp.zero_apply]
      by_cases h1 : (stride : ℤ) ∣ k
      · have h2 : ¬ ((r - 1 : ℕ) : ℤ) ∣ (k / (stride : ℤ)) := fun h2 => hdiv ((hdiv_sRam k).mpr ⟨h1, h2⟩)
        rw [ite_eq_left h1, hcoeff.2.1 i d m (k / stride), ite_eq_right h2]
      · rw [ite_eq_right h1]

end HodgeAtoms
