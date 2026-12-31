module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_statement

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.regular_frame
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.degree_finish
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.integral_degrees
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.source_comparison.weight_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.source_comparison.integral_energy

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj BigOperators Classical DirectSum TensorProduct
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

namespace HodgeAtoms

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

/-- The regular comparison has degree zero on base rows and degree minus the
codimension on center rows. All rows preserve parity. -/
theorem iritaniFiniteSlice_regularDegrees :
    ∀ (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Z[X.over,I])))
    (N : ℕ)
    [Fintype (Σ q, ιX q)] [Fintype (Σ q, ιZ q)]
    [instK : Fintype ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))]
    [orderK : LinearOrder ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))],
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : Smooth X.over.hom := X.smooth
    letI : AlgebraicGeometry.IsProjective X.over.hom := X.projective
    letI : AlgebraicGeometry.IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : IsProper ((masterBlowupCentre X.over I).blowUpπ ≫
        (X.over ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom) :=
      masterBlowup_blowUpπ_comp_hom_isProper X.over I
    letI : ModObj (Torus).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let A := Polynomial ℂ
    let H := BorelCohomologyRing F ℂ
    letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let J := Fin N ×ₗ ℕ
    let bulk (degree : Fin N → ℕ) (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
    let NX := oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)
    let Λ := NX × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let D := lat.2.1.1
    let Ct := lat.2.1.2.2
    let s := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
    let sub := blowupSubstitutionCoordinates NX s
    let du : ℤ := if Even (r : ℤ) then -2 else -1
    let laur := blowupLaurent ℂ (r : ℤ)
    letI : CommRing laur.carrier := laur.commRing
    letI : Algebra ℂ laur.carrier := laur.algebra
    let IX := Σ q, ιX q
    let IZ := Σ q, ιZ q
    let K := IX ⊕ (Σ q, Fin (r - 1) × ιZ q)
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let cn := masterCenterNormalData X I r hr codimension
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let HT := OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ
    let HC := OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ
    let HZ := OrdinaryCohomologyRing (ComplexPoint Z[X.over,I]) ℂ
    let toCenter : HZ →ₐ[ℂ] HC := ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
    let φX (i : IX) : HX := DirectSum.of _ i.1 (bX i.1 i.2)
    let φZ (i : IZ) : HC := toCenter (DirectSum.of _ i.1 (bZ i.1 i.2))
    let c := actualSliceFamily X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension
      g h bX bZ
      (hUnitX.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _))
      (hUnitZ.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _))
    ∀ (columnDegree : K → ℕ) (column : K → H),
      (∀ i : IX, columnDegree (.inl i) = i.1) →
      (∀ (j : Fin (r - 1)) (i : IZ), columnDegree (.inr ⟨i.1, (j, i.2)⟩) = 2 * j.val + i.1 + 2) →
      (∀ i : IX, column (.inl i) = DirectSum.of _ i.1 (c.1 i.1 i.2)) →
      (∀ (j : Fin (r - 1)) (i : IZ), column (.inr ⟨i.1, (j, i.2)⟩) =
        DirectSum.of _ (2 * j.val + i.1 + 2) (c.2.1 i.1 j i.2)) →
    ∀ (b : Module.Basis (Fin N) A H) (one : Fin N) (degree : Fin N → ℕ),
      (hb1 : b one = 1) → (hbdeg : ∀ i k, k ≠ degree i → (b i) k = 0) →
      ∀ (P : MasterFourierParameterSpace X I r hr codimension g (bulk degree)),
        (hP : GeometricFourierUnitFactorization X I r hr codimension g N b one degree P) →
        ∀ (bXt : Module.Basis K ℂ HT),
          (∀ i, bXt i = DirectSum.of _ (columnDegree i)
            (ConcreteCategory.hom (kirwanMapXTilde h (columnDegree i))
              ((column i) (columnDegree i)))) →
          ∀ (ω : AmpleRealDivisorClass C[X.over,I].blowUp)
            (enum : {n : ℕ // 0 < n} ≃ J),
              let d (n : {n : ℕ // 0 < n}) : ℕ := degree (enum n).1 + 2 * (enum n).2
              let source := blowupTargetCompletion ℂ X.over I r hr codimension _ g ω d
              let data := source.2.2.2
              let R := coneBulkCompletedAlgebra data
              let B := Pi.basisFun R K
              let EvenIndex := {n : {n : ℕ // 0 < n} // Even (d n)}
              let OddIndex := {n : {n : ℕ // 0 < n} // Odd (d n)}
              let Bulk := (EvenIndex →₀ ℕ) × Finset OddIndex
              let exponent (ν : Bulk) : J →₀ ℕ :=
                ν.1.sum (fun n m => Finsupp.single (enum n.val) m) +
                  ∑ n ∈ ν.2, Finsupp.single (enum n.val) 1
              let sign (ν : Bulk) : ℤ :=
                let word := (ν.2.sort).map (fun n => enum n.val)
                bulkKoszulSign (bulk degree) word.get
              let coeff (x : R) (β : D) (ν : Bulk) (z : ℕ) (k : ℤ) : ℂ :=
                laur.presentation.coefficient z k (coneBulkCoefficient data β ν x)
                let chamber (l : Λ × ℤ) := l.1 ∈ Ct ∧ l.2 = 0
                let laurent (l : Λ × ℤ) := l.1 ∈ D
                let chamberDegree (l : Λ × ℤ) := lat.1.2.2.2 l.1
                let laurentDegree (l : Λ × ℤ) := lat.1.2.2.2 l.1 + l.2 * du
                let G := masterFourierSourceFiltration X I r hr codimension g ω N b degree
                ∀ (maps : FourierProjectionMaps G
                  (fourierTargetPositivePiece (ComplexPoint Xt.over) Λ J chamber chamberDegree (bulk degree))
                  (fourierTargetPositivePiece (ComplexPoint X.over) Λ J laurent laurentDegree (bulk degree))
                  (fourierTargetPositivePiece (ComplexPoint cn.1.over) Λ J laurent laurentDegree (bulk degree)) r),
                  CompletedFourierProjections X I r hr codimension g ω h N b degree P maps →
                  ∀ (Ψ : (K → R) ≃ₗ[R] (K → R)),
                    (∀ inp : K,
                      ∃ (vT : (Λ × ℤ) → (J →₀ ℕ) → Polynomial HT)
                        (vX : (Λ × ℤ) → (J →₀ ℕ) → Polynomial HX)
                        (vZ : Fin (r - 1) → (Λ × ℤ) → (J →₀ ℕ) → Polynomial HC),
                        let f := B inp
                        let out := Ψ f
                        (∀ (β : D) ν z k, (vT (β.val, k) (exponent ν)).coeff z =
                          sign ν • ∑ i : K, coeff (f i) β ν z k • bXt i) ∧
                        (∀ (β : D) ν z k, (vX (β.val, k) (exponent ν)).coeff z =
                          sign ν • ∑ i : IX, coeff (out (.inl i)) β ν z k • φX i) ∧
                        (∀ j (β : D) ν z k, (vZ j (β.val, k) (exponent ν)).coeff z =
                          sign ν • ∑ i : IZ, coeff (out (.inr ⟨i.1, (j, i.2)⟩)) β ν z k • φZ i) ∧
                        LaurentFourierComparison maps
                          (fun l : Λ × ℤ => (sub.1 l.1, sub.2 l.1)) {l | laurent l}
                          laurentDegree (bulk degree) (columnDegree inp) vT vX vZ) →
                    let weight (ν : Bulk) : ℤ :=
                      ν.1.sum (fun n m => (m : ℤ) * (2 - (d n.val : ℤ))) +
                        ∑ n ∈ ν.2, (2 - (d n.val : ℤ))
                    (∀ (inp : K) (β : D) (ν : Bulk) (z : ℕ) (k : ℤ) (i : IX),
                      coeff (Ψ (B inp) (Sum.inl i)) β ν z k ≠ 0 →
                      laurentDegree (β.val, k) + weight ν + 2 * (z : ℤ) + (i.1 : ℤ) =
                          (columnDegree inp : ℤ) ∧
                        (ν.2.card : ZMod 2) + (i.1 : ZMod 2) = (columnDegree inp : ZMod 2)) ∧
                    ∀ (inp : K) (j : Fin (r - 1)) (β : D) (ν : Bulk) (z : ℕ) (k : ℤ) (i : IZ),
                      coeff (Ψ (B inp) (Sum.inr ⟨i.1, (j, i.2)⟩)) β ν z k ≠ 0 →
                      laurentDegree (β.val, k) + weight ν + 2 * (z : ℤ) + (i.1 : ℤ) =
                          (columnDegree inp : ℤ) - (r : ℤ) ∧
                        (ν.2.card : ZMod 2) + (i.1 : ZMod 2) = (columnDegree inp : ZMod 2) := by
  intro X I _ _ r hr codimension g h ιX ιZ bX bZ hUnitX hUnitZ N _ _ instK orderK
    F A H J bulk NX Λ lat D Ct s sub du laur IX IZ K Xt cn HX HT HC HZ toCenter φX φZ c
    columnDegree column hcl hcr hvl hvr b one degree hb1 hbdeg P hP bXt hbXt ω enum d
  unfold blowupTargetCompletion
  intro source data R B EvenIndex OddIndex Bulk exponent sign coeff chamber laurent chamberDegree
    laurentDegree G maps hmaps Ψ hread weight
  let _ : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  let _ : Smooth X.over.hom := X.smooth
  let _ : AlgebraicGeometry.IsProjective X.over.hom := X.projective
  let _ : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  let _ : ModObj (Torus).X W[X.over,I] := g.action
  let _ : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let _ : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let _ : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  let _ : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
  let frame : MasterEquivariantFrame X I g N := ⟨b, degree, hbdeg⟩
  let _ : CommRing laur.carrier := laur.commRing
  let _ : Algebra ℂ laur.carrier := laur.algebra
  obtain ⟨ample, hample, energy, henergy, hen0, henfin⟩ :=
    exists_master_integralEnergy X I r hr codimension g
  let K₀ := IX ⊕ (Fin (r - 1) × IZ)
  let ι₀ : K₀ ≃ K := Equiv.sumCongr (Equiv.refl _)
    { toFun := fun p => ⟨p.2.1, (p.1, p.2.2)⟩
      invFun := fun q => (q.2.1, ⟨q.1, q.2.2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let βT := bXt.reindex ι₀.symm
  let deg (i : K₀) := columnDegree (ι₀ i)
  let lifts (i : K₀) := column (ι₀ i)
  let M := fun i => ↥(borelCohomology (ModuleCat.of ℂ ℂ) F i)
  have hcol : ∀ i : K, column i = DirectSum.of _ (columnDegree i) ((column i) (columnDegree i)) := by
    rintro (i | ⟨q,l,j⟩)
    · rw [hcl i, hvl i]
      exact (congrArg (DirectSum.of M i.1) (DirectSum.of_eq_same (β := M) i.1 (c.1 i.1 i.2))).symm
    · rw [hcr l ⟨q,j⟩, hvr l ⟨q,j⟩]
      exact (congrArg (DirectSum.of M _) (DirectSum.of_eq_same (β := M) _ (c.2.1 q l j))).symm
  have hl := fun i => hcol (ι₀ i)
  have hβ : ∀ i, βT i = DirectSum.of _ (deg i)
      (ConcreteCategory.hom (kirwanMapXTilde h (deg i)) ((lifts i) (deg i))) :=
    fun i => (Module.Basis.reindex_apply _ _ _).trans (hbXt (ι₀ i))
  have hf := finiteSlice_regular_frame X I r hr codimension g ω h N b degree P maps
    hmaps hbdeg K₀ βT lifts deg hl hβ
  refine hf.elim fun word hfr => ?_
  have H0 := @exists_integral_regularDegrees X I _ _ r hr codimension g ω h ιX ιZ _ _ bX bZ
    (hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _))
    (hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _)) N
  extract_lets +merge +useContext -descend at H0
  have H01 := H0 sub rfl
  extract_lets +merge +useContext -descend at H01
  have H02 := H01 φX (fun i => DirectSum.of _ i.1 (bZ i.1 i.2)) deg lifts
    (fun _ => rfl) (fun _ => rfl) hcl hcr hvl hvr
  extract_lets +merge +useContext -descend at H02
  have H1 := H02 frame one hb1
  extract_lets +merge +useContext -descend at H1
  have H2 := H1 P hP
  extract_lets +merge +useContext -descend at H2
  have H3 := H2 maps hmaps word hfr.1 enum
  dsimp -zeta only [frame] at H3
  extract_lets +merge +useContext -descend at H3
  have H31 := H3 exponent (fun _ => rfl)
  extract_lets +merge +useContext -descend at H31
  have H4 := H31 βT hβ ample hample energy henergy hen0 henfin
  extract_lets -descend at H4
  rename_i data₀ R₀ cf₀ B₀ root₀ point₀
  have hw := exists_blowupTarget_weightChange X I r hr codimension g ω d energy henfin
  unfold blowupTargetCompletion at hw
  with_reducible_and_instances
    have f0 := @finiteSlice_regular_degree_finish X I _ _ r hr codimension g h ιX ιZ bX bZ N _ _ instK orderK
    extract_lets +merge +useContext -descend at f0
    have f1 := f0 columnDegree b degree P bXt (fun i => ⟨_, hbXt i⟩) ω enum
    unfold blowupTargetCompletion at f1
    have fm := f1 maps hmaps
    have f2 := fm Ψ hread
    extract_lets +merge +useContext -descend at f2
    have f3 := f2 point₀ hfr.2 energy henfin data₀
    extract_lets +merge +useContext -descend at f3
    have f4 := f3 hw
    exact f4 H4

end HodgeAtoms
