module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_rings
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import HodgeAtoms.Nodes.«def».iritani.laurent_fourier_comparison
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_flat_equations
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.center_fourier_connection_intertwining
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.ordinary_loop_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension
public import HodgeAtoms.Nodes.Concepts.PiGradedDecomposition
public import HodgeAtoms.Nodes.change.e7a1281afbb0d1e7e51d724a
public import HodgeAtoms.Nodes.Concepts.HomogeneousUnitInverse

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_order_filtration_public.laurentOrderFiltration
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion_public.coneBulkGradedCompletion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.h_scalar
public import HodgeAtoms.Nodes.«def».iritani.center_ramified_reindex_public.centerAmplitudePower
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.basis_families
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.chamber_columns
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.enumeration_exponent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.coefficient_mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.coefficient_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.finite_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.laurent_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.chamber_substitution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.iritani_blowup_initial_classes_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.matrix_homogeneous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.class_zero_columns
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.blowup_initial_columns
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.full_phi_inverse.unit_of_reduction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.full_phi_inverse.positive_block
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.scalar_linear.lattice
import HodgeAtoms.Nodes.«def».iritani.master_borel_kirwan_evaluation_public.masterKirwanMapTotal.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.full_phi_inverse.v1_generic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.full_phi_inverse.native_filtration.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers
import HodgeAtoms.Nodes.«def».iritani.z_poincare_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.initial_coefficients

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring (AmpleRealDivisorClass)
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators Classical DirectSum TensorProduct
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.Concepts.PiGradedDecomposition
open HodgeAtoms.Nodes.Concepts.CompleteSeparatedFilteredGradedRing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

namespace HodgeAtoms

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option tactic.hygienic false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))

/-- The matrix of the completed projection to the blowup, after the chamber substitution, on the
geometric columns: it is homogeneous of degree zero and invertible, and its reduction at curve class
zero and bulk exponent zero is the identity. In particular no geometric column vanishes. -/
theorem chamber_matrix_block :
    ∀
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    [Fintype (Σ d, ιX d)] [Fintype (Σ d, ιZ d)]
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i = unitClass (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i = unitClass (TopCat.of (ComplexPoint Z[X.over,I])))
    {N : ℕ},
    letI : IsProjective (W[X.over,I]).hom :=
      (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (Torus).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
      complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let H := BorelCohomologyRing F ℂ
    letI : Module (Polynomial ℂ) H :=
      Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let J := Fin N ×ₗ ℕ
    let NX := oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)
    let Λ := NX × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let QW := lat.2.1.1
    let sub := blowupSubstitutionCoordinates NX (ramificationIndex (r : ℤ) (by exact_mod_cast hr))
    let curveDegree : QW →+ ℤ := lat.1.2.2.2.comp QW.subtype
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let cn := masterCenterNormalData X I r hr codimension
    let HT := OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ
    let c := actualSliceFamily X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension
      g h bX bZ hUnitX hUnitZ
    let IX := Σ d, ιX d
    let IZ := Σ d, ιZ d
    let K := IX ⊕ (Fin (r - 1) × IZ)
    ∀ (columnDegree : K → ℕ) (column : K → H) (basisParity : K → ZMod 2),
    (∀ i : IX, columnDegree (.inl i) = i.1) →
    (∀ (l : Fin (r - 1)) (i : IZ), columnDegree (.inr (l, i)) = 2 * l.val + i.1 + 2) →
    (∀ i : IX, column (.inl i) = DirectSum.of _ i.1 (c.1 i.1 i.2)) →
    (∀ (l : Fin (r - 1)) (i : IZ),
      column (.inr (l, i)) = DirectSum.of _ (2 * l.val + i.1 + 2) (c.2.1 i.1 l i.2)) →
    (∀ i : IX, basisParity (.inl i) = ((i.1 : ℤ) : ZMod 2)) →
    (∀ (l : Fin (r - 1)) (i : IZ), basisParity (.inr (l, i)) = ((i.1 : ℤ) : ZMod 2)) →
    let du : ℤ := if Even (r : ℤ) then -2 else -1
    let laur := blowupLaurent ℂ (r : ℤ)
    letI : CommRing laur.carrier := laur.commRing
    letI : Algebra ℂ laur.carrier := laur.algebra
    let R₀ := laur.carrier
    let coeff₀ := laur.presentation.coefficient
    ∀ (frame : MasterEquivariantFrame X I g N) (one : Fin N),
      frame.basis one = 1 →
      let weight (j : J) : ℤ := 2 - (frame.degree j.1 : ℤ) - 2 * j.2
      ∀ (P : MasterFourierParameterSpace X I r hr codimension g weight),
        let chamber (l : Λ × ℤ) := l.1 ∈ lat.2.1.2.2 ∧ l.2 = 0
        let laurent (l : Λ × ℤ) := l.1 ∈ QW
        let chamberDegree (l : Λ × ℤ) := lat.1.2.2.2 l.1
        let laurentDegree (l : Λ × ℤ) := lat.1.2.2.2 l.1 + l.2 * du
        let G := masterFourierSourceFiltration X I r hr codimension g ω N frame.basis frame.degree
        let tower (w : ℤ) : TauCeti.ModuleTower ℂ :=
          TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)
        let embed (w : ℤ) : G.1 w →ₗ[ℂ] (tower w).lim :=
          TauCeti.ModuleTower.toLimQuotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)
        ∀ (maps : FourierProjectionMaps G
          (fourierTargetPositivePiece (ComplexPoint Xt.over) Λ J chamber chamberDegree weight)
          (fourierTargetPositivePiece (ComplexPoint X.over) Λ J laurent laurentDegree weight)
          (fourierTargetPositivePiece (ComplexPoint cn.1.over) Λ J laurent laurentDegree weight) r),
          CompletedFourierProjections X I r hr codimension g ω h N frame.basis frame.degree P maps →
          ∀ (word : ∀ d : ℕ, ↥(borelCohomology (ModuleCat.of ℂ ℂ) F d) → G.1 d),
            (∀ d v, ∃ R : (J →₀ ℕ) → localizedRationalGiventalSpace X.over I r hr codimension g ω,
              let p (β : effectiveNumericalCurveClasses (W[X.over,I]).hom) (ν : J →₀ ℕ) :=
                if β = 0 ∧ ν = 0 then
                  Finsupp.mapDomain (fun i => (i, (0 : ℕ))) (frame.basis.repr (DirectSum.of _ d v))
                else 0
              MasterFourierHomogeneousInput X I r hr codimension g ω N frame.basis frame.degree d p R ∧
                (word d v).val = masterShiftedFourierWord X I r hr codimension g ω 0 0 R) →
            ∀ (enumeration : {n : ℕ // 0 < n} ≃ J),
              let d (n : {n : ℕ // 0 < n}) : ℕ :=
                frame.degree (enumeration n).1 + 2 * (enumeration n).2
              let EvenIndex := {n : {n : ℕ // 0 < n} // Even (d n)}
              let OddIndex := {n : {n : ℕ // 0 < n} // Odd (d n)}
              let Bulk := (EvenIndex →₀ ℕ) × Finset OddIndex
              let exponent (ν : Bulk) : J →₀ ℕ :=
                ν.1.sum (fun n m => Finsupp.single (enumeration n.val) m) +
                  ∑ n ∈ ν.2, Finsupp.single (enumeration n.val) 1
              let enumerationSign (ν : Bulk) : ℤ :=
                let word := (ν.2.sort).map (fun n => enumeration n.val)
                bulkKoszulSign weight word.get
              let bulkOrder (ν : Bulk) : ℕ :=
                ν.1.sum (fun n m => n.val.val * m) + ∑ n ∈ ν.2, n.val.val
              let bulkDegree (ν : Bulk) : ℤ :=
                ν.1.sum (fun n m => (m : ℤ) * (2 - (d n.val : ℤ))) +
                  ∑ n ∈ ν.2, (2 - (d n.val : ℤ))
              let bulkParity (ν : Bulk) : ZMod 2 := ν.2.card
              ∀ (βT : Module.Basis K ℂ HT),
                (∀ i, βT i = DirectSum.of _ (columnDegree i)
                  (ConcreteCategory.hom (kirwanMapXTilde h (columnDegree i))
                    ((column i) (columnDegree i)))) →
                ∀ (𝓡 : Type) [Ring 𝓡] [Algebra ℂ 𝓡] (coeff : QW → Bulk → 𝓡 →ₗ[ℂ] R₀),
                    ∀ (π : 𝓡 →+* R₀),
                      (∀ x, π x = coeff 0 (0, ∅) x) →
                      ∀ (Ipos : ℕ → Ideal 𝓡),
                        ∀ (grading : ℤ × ZMod 2 → Submodule ℤ 𝓡) [GradedRing grading],
                          (∀ w x, x ∈ grading w ↔
                            ∀ β ν z k, coeff₀ z k (coeff β ν x) ≠ 0 →
                              curveDegree β + bulkDegree ν + 2 * (z : ℤ) + k * du = w.1 ∧
                                bulkParity ν = w.2) →
                          completeSeparatedFilteredGradedRing 𝓡 grading Ipos →
                          (∀ p, (Ipos p).IsTwoSided) →
                          RingHom.ker π = Ipos 1 →
                          let P₀ := K → R₀
                          let P𝓡 := K → 𝓡
                          let b₀ := Pi.basisFun R₀ K
                          let b𝓡 := Pi.basisFun 𝓡 K
                          let grSource (w : ℤ × ZMod 2) :=
                            (Submodule.pi Set.univ (fun i : K =>
                              grading (w.1 - (columnDegree i : ℤ), w.2 - basisParity i))).toAddSubgroup
                          let reduce (f : Module.End 𝓡 P𝓡) : Module.End R₀ P₀ :=
                            b₀.constr R₀ (fun j i => π (f (b𝓡 j) i))
                          let leftValue (v : P𝓡) β ν z k : HT :=
                            enumerationSign ν •
                              (∑ i : K, coeff₀ z k (coeff β ν (v i)) • βT i)
                          ∀ (A : Module.End 𝓡 P𝓡),
                            (∀ inp, ∀ aT : (Λ × ℤ) → (J →₀ ℕ) → Polynomial HT,
                              let w : ℤ := columnDegree inp
                              let v := (column inp) (columnDegree inp)
                              let t := embed w (word (columnDegree inp) v)
                              FourierCoefficientReindex (fun l : Λ × ℤ => (sub.1 l.1, sub.2 l.1))
                                (maps.blowup w t).val aT →
                              ∀ β ν z k, (aT (β.val, k) (exponent ν)).coeff z =
                                leftValue (A (b𝓡 inp)) β ν z k) →
                            LinearMap.IsHomogeneous A grSource grSource 0 ∧ IsUnit A ∧
                            reduce A = 1 ∧ ∀ j, (column j) (columnDegree j) ≠ 0 := by
  intro X I _ _ r hr codimension g ω h ιX ιZ _ _ bX bZ hUnitX hUnitZ N F H J NX Λ lat QW sub
    curveDegree Xt cn HT c IX IZ K columnDegree column basisParity hdX hdZ hcX hcZ hpX hpZ du laur
    R₀ coeff₀ frame one hone weight P chamber laurent chamberDegree laurentDegree G tower embed
    maps hmaps word hword enumeration d EvenIndex OddIndex Bulk exponent enumerationSign bulkOrder
    bulkDegree bulkParity βT hβT 𝓡 instR instA coeff π hπ Ipos grading instG hgrading hcompl htwo
    hker P₀ P𝓡 b₀ b𝓡 grSource reduce leftValue A hA
  let E₀ : Bulk := (0, ∅)
  have hs0 : ramificationIndex (r : ℤ) (by exact_mod_cast hr) ≠ 0 :=
    ramificationIndex_ne_zero (r : ℤ) (by exact_mod_cast hr)
  have hθ : ∀ n, weight (enumeration n) = 2 - (d n : ℤ) := by
    intro n
    change (2 - (frame.degree (enumeration n).1 : ℤ) - 2 * (enumeration n).2 : ℤ) =
      2 - ((frame.degree (enumeration n).1 + 2 * (enumeration n).2 : ℕ) : ℤ)
    push_cast
    ring
  have hgT : ∀ w f, f ∈ grSource w ↔
      ∀ i, f i ∈ grading (w.1 - (columnDegree i : ℤ), w.2 - basisParity i) :=
    fun _ _ => ⟨fun h i => h i (Set.mem_univ i), fun h i _ => h i⟩
  have hsgn : ∀ ν, enumerationSign ν ≠ 0 := fun ν => bulkKoszulSign_ne_zero _ _
  have hblow : ∀ (inp : K) (l : Λ × ℤ) (m : J →₀ ℕ), (maps.blowup (columnDegree inp : ℤ)
      (embed (columnDegree inp : ℤ) (word (columnDegree inp) ((column inp) (columnDegree inp))))).val l m =
        blowupColumn maps embed (columnDegree inp : ℤ) (word (columnDegree inp) ((column inp) (columnDegree inp))) l m := by
    intro inp l m
    rw [blowupColumn_def]
  have hHomA := chamber_matrix_homogeneous (r := r) (𝓡 := 𝓡)
    (fun z k β ν x => coeff₀ z k (coeff β ν x)) curveDegree du grading hgrading
    (fun β => equivariantCurveLattice_degree_even ℂ X.over I r hr codimension _ g β.val)
    (Subtype.val : QW → Λ) enumeration weight hθ exponent (fun _ => rfl) enumerationSign hsgn
    (Ct := (lat.2.1.2.2 : Set Λ)) (chamber := chamber)
    (fun _ => Iff.rfl) chamberDegree (fun l : Λ => (sub.1 l, sub.2 l))
    (blowupSubstitutionCoordinates_injective NX _ hs0)
    (fun x β k hx => by
      have h1 := masterFourierSubstitution_weight X I r hr codimension g x
      refine h1.symm.trans ?_
      exact congrArg₂ (fun a b => lat.1.2.2.2 a + b * du) (congrArg Prod.fst hx)
        (congrArg Prod.snd hx))
    (fun x => equivariantCurveLattice_degree_even ℂ X.over I r hr codimension _ g x)
    βT columnDegree (fun i => ⟨_, hβT i⟩) βT.linearIndependent basisParity
    (fun i => by
      rcases i with i | ⟨l, i⟩
      · rw [hpX, hdX]
      · rw [hpZ, hdZ]
        push_cast
        have h2 : (2 : ZMod 2) = 0 := rfl
        rw [h2]
        ring)
    (fun inp => maps.blowup (columnDegree inp : ℤ) (embed (columnDegree inp : ℤ)
      (word (columnDegree inp) ((column inp) (columnDegree inp)))))
    b𝓡 rfl A hgT (by with_reducible exact hA)
  -- the reduction of `A` at the zero curve class and zero bulk monomial
  have hE0 : exponent E₀ = 0 := by simp [exponent, E₀]
  have hs0' : enumerationSign E₀ = 1 := by
    have hnil : ∀ l : List J, l = [] → bulkKoszulSign weight l.get = 1 := by
      rintro _ rfl
      exact bulkKoszulSign_empty _ _
    exact hnil _ (by simp [E₀])
  have hcol0 := blowup_initial_columns X I r hr codimension g h bX bZ hUnitX hUnitZ frame one hone
    P ω maps hmaps word hword embed (fun _ => rfl) columnDegree column hdX hdZ hcX
    hcZ
  have hval : ∀ (j : K) (k : ℤ), (maps.blowup (columnDegree j : ℤ) (embed (columnDegree j : ℤ)
      (word (columnDegree j) ((column j) (columnDegree j))))).val (k • qExponent NX, 0) 0 =
        if k = 0 then Polynomial.C (βT j) else 0 := by
    intro j k
    have e := hcol0 j k
    rw [masterKirwanMapTotal_apply_of] at e
    rw [hβT j]
    exact (hblow j _ _).trans e
  have hRed : reduce A = 1 := by
    refine reduce_eq_one_of_columns π (fun z k => coeff₀ z k) (laurent_eq_of_coefficient laur)
      (laurentCoefficient_one laur.presentation) βT.linearIndependent A fun j => ?_
    refine chamber_column_class_zero hs0 (C := (lat.2.1.2.2 : Set Λ))
      (v := (maps.blowup (columnDegree j : ℤ) (embed (columnDegree j : ℤ)
        (word (columnDegree j) ((column j) (columnDegree j))))).val)
      (fun l n hne => (support_of_mem_fourierTargetPositivePiece
        (maps.blowup (columnDegree j : ℤ) (embed (columnDegree j : ℤ)
          (word (columnDegree j) ((column j) (columnDegree j))))).2 l n hne).1)
      (hval j) fun a ha z k => ?_
    have e := hA j a ha 0 E₀ z k
    rw [hE0] at e
    refine e.trans ?_
    change enumerationSign E₀ • _ = _
    rw [hs0', one_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [hπ]
  have hUnitA : IsUnit A := by
    refine isUnit_of_sub_one_mem grading Ipos hcompl htwo
      (fun i => ((columnDegree i : ℤ), basisParity i)) grSource (fun _ => rfl) A hHomA fun i j => ?_
    rw [← hker, RingHom.mem_ker, LinearMap.sub_apply, Pi.sub_apply, map_sub, sub_eq_zero]
    have h1 := congrFun (congrArg (fun f : Module.End R₀ P₀ => f (b₀ j)) hRed) i
    change b₀.constr R₀ (fun j i => π (A (b𝓡 j) i)) (b₀ j) i = b₀ j i at h1
    rw [Module.Basis.constr_basis] at h1
    refine h1.trans ?_
    rw [Module.End.one_apply, Pi.basisFun_apply, Pi.basisFun_apply, Pi.single_apply, Pi.single_apply]
    split_ifs <;> simp
  have hcne : ∀ j, (column j) (columnDegree j) ≠ 0 := fun j h0 => βT.ne_zero j (by
    rw [hβT j, h0, map_zero]
    exact (DirectSum.of _ _).map_zero)
  exact ⟨hHomA, hUnitA, hRed, hcne⟩

end HodgeAtoms
