module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings
public import Mathlib.RingTheory.MvPolynomial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsConeBulkCoefficientLimit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupLaurentZFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped DirectSum TensorProduct

namespace HodgeAtoms.BlowupCoefficientRings

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.CurveEnergyAndConeFiltrations

set_option quotPrecheck false

local notation "S[" K "]" => Spec (CommRingCat.of K)
local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I











set_option cleanup.letToHave false in
/-- The cone-bulk completion package whose completed algebra is the target `A(b)`. -/
noncomputable def blowupTargetCompletion
    {K : Type} [Field K] [IsAlgClosed K]
    (R : Type) [CommRing R]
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
    (g : degenerationGeometry X I model)
    (ω : AmpleRealDivisorClass C[X,I].blowUp)
    (d : {a : ℕ // 0 < a} → ℕ) :
    Σ (QW : AddSubmonoid ((oneCycleGroup X.left ⧸
        (⨅ L : InvertibleSheaf X.left, (oneCyclePairing X.hom L).ker)) × (Fin 3 → ℤ)))
      (degQ : QW →+ ℤ) (eQ : QW →+ ℝ),
      let laur := blowupLaurent R (r : ℤ)
      @ConeBulkCompletionData R inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
        QW inferInstance degQ eQ d := by
  classical
  let XP1 : Over S[K] := X ⊗ Pline[S[K]]
  have hpr1 : IsProper (fst X Pline[S[K]]).left := by
    change IsProper (pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S[K]))
    infer_instance
  have hXP1 : IsProper XP1.hom := by
    rw [← Over.w (fst X Pline[S[K]])]
    infer_instance
  let phiHat := C[X,I].blowUpπ
  have hphiHat : IsProper phiHat := by
    let := LocallyOfFiniteType.isLocallyNoetherian XP1.hom
    exact Scheme.IdealSheafData.blowUp.isProper_π _
  let w := phiHat ≫ XP1.hom
  have hw : IsProper w := inferInstance
  let NW := oneCycleGroup (C[X,I].blowUp) ⧸
    (⨅ L : InvertibleSheaf (C[X,I].blowUp), (oneCyclePairing w L).ker)
  let MW : AddSubmonoid NW := effectiveNumericalCurveClasses w
  let lat := equivariantCurveLattice (K := K) R X I r hr hcodim model g
  let coord : NW →+ _ := lat.1.2.1
  let degL := lat.1.2.2.2
  let QW := lat.2.1.1
  have hcoord_inj : Function.Injective coord :=
    blowupCurveCoordinate_injective (K := K) R X I r hr hcodim model g
  let eMW : MW →+ ℝ := (ampleCurveEnergy w ω).comp MW.subtype
  let coordinateEquiv : MW ≃+ QW := AddSubmonoid.equivMapOfInjective MW coord hcoord_inj
  let eQW : QW →+ ℝ := eMW.comp coordinateEquiv.symm.toAddMonoidHom
  have hMW := ampleCurveEnergy_pos_and_finite w ω
  have heQW_nonneg (q : QW) : 0 ≤ eQW q := by
    by_cases h : q = 0
    · rw [h, map_zero]
    · refine (hMW.1 _ fun h0 => h ?_).le
      exact coordinateEquiv.symm.injective (h0.trans coordinateEquiv.symm.map_zero.symm)
  let laur := blowupLaurent R (r : ℤ)
  exact ⟨QW, degL.comp QW.subtype, eQW,
    @coneBulkGradedCompletion R inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
      laur.2.2.2.2.2.1 laur.2.2.2.2.2.2.1 laur.2.2.2.2.2.2.2.2.1
      QW inferInstance (degL.comp QW.subtype) eQW heQW_nonneg d⟩

/-- The target `A(b)` of `blowupCoefficientRings` is the degreewise completion of the package
`blowupTargetCompletion`. -/
theorem blowupTargetCompletion_eq
    {K : Type} [Field K] [IsAlgClosed K]
    (R : Type) [CommRing R]
    (X : Over S[K]) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (model : Σ T : Grp (Over S[K]), ModObj T.X Pline[S[K]])
    (g : degenerationGeometry X I model)
    (ω : AmpleRealDivisorClass C[X,I].blowUp)
    (φX : ((oneCycleGroup X.left ⧸
      (⨅ L : InvertibleSheaf X.left, (oneCyclePairing X.hom L).ker)) × (Fin 3 → ℤ)) →+ ℝ)
    (hφX : ∀ x ∈ (equivariantCurveLattice (K := K) R X I r hr hcodim model g).2.1.2.1,
      x ≠ 0 → 0 < φX x)
    (φXt : ((oneCycleGroup X.left ⧸
      (⨅ L : InvertibleSheaf X.left, (oneCyclePairing X.hom L).ker)) × (Fin 3 → ℤ)) →+ ℝ)
    (hφXt : ∀ x ∈ (equivariantCurveLattice (K := K) R X I r hr hcodim model g).2.1.2.2,
      x ≠ 0 → 0 < φXt x)
    (d : {a : ℕ // 0 < a} → ℕ) :
    (blowupCoefficientRings (K := K) R X I r hr hcodim model g ω φX hφX φXt hφXt d).2.2.2.1 =
      coneBulkCompletedAlgebra
        (blowupTargetCompletion (K := K) R X I r hr hcodim model g ω d).2.2.2 :=
  (rfl : (blowupCoefficientRings (K := K) R X I r hr hcodim model g ω φX hφX φXt hφXt d).2.2.2.1 =
    (blowupTargetCompletion (K := K) R X I r hr hcodim model g ω d).2.2.2.algebra).trans
    (blowupTargetCompletion (K := K) R X I r hr hcodim model g ω d).2.2.2.algebra_eq

private noncomputable def algCatIsoToAlgEquiv {R : Type} [CommRing R] {X Y : AlgCat R} (i : X ≅ Y) :
    X ≃ₐ[R] Y :=
  i.toAlgEquiv

/-- The supplied bigrading, parity grading and filtration on `A(b)` are its actual ones, and
every coordinate of `u` lies in the completed `z`-free subalgebra `R((𝔮^{-1/𝔰}))[[Q_W, b]]`. -/
@[no_expose] def IsBlowupTargetStructure
    {K : Type} [Field K] [IsAlgClosed K]
    (R : Type) [CommRing R]
    (X : Over S[K]) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (model : Σ T : Grp (Over S[K]), ModObj T.X Pline[S[K]])
    (g : degenerationGeometry X I model)
    (ω : AmpleRealDivisorClass C[X,I].blowUp)
    (φX : ((oneCycleGroup X.left ⧸
      (⨅ L : InvertibleSheaf X.left, (oneCyclePairing X.hom L).ker)) × (Fin 3 → ℤ)) →+ ℝ)
    (hφX : ∀ x ∈ (equivariantCurveLattice (K := K) R X I r hr hcodim model g).2.1.2.1,
      x ≠ 0 → 0 < φX x)
    (φXt : ((oneCycleGroup X.left ⧸
      (⨅ L : InvertibleSheaf X.left, (oneCyclePairing X.hom L).ker)) × (Fin 3 → ℤ)) →+ ℝ)
    (hφXt : ∀ x ∈ (equivariantCurveLattice (K := K) R X I r hr hcodim model g).2.1.2.2,
      x ≠ 0 → 0 < φXt x)
    (d : {a : ℕ // 0 < a} → ℕ)
    (grading : ℤ × ZMod 2 → Submodule R
      (blowupCoefficientRings (K := K) R X I r hr hcodim model g ω φX hφX φXt hφXt d).2.2.2.1)
    (𝒜 : ZMod 2 → Submodule R
      (blowupCoefficientRings (K := K) R X I r hr hcodim model g ω φX hφX φXt hφXt d).2.2.2.1)
    (F : ℕ → Ideal
      (blowupCoefficientRings (K := K) R X I r hr hcodim model g ω φX hφX φXt hφXt d).2.2.2.1)
    {ι : Type*}
    (u : ι → (blowupCoefficientRings (K := K) R X I r hr hcodim model g ω
      φX hφX φXt hφXt d).2.2.2.1) : Prop :=
  let e : (blowupCoefficientRings (K := K) R X I r hr hcodim model g ω φX hφX φXt hφXt d).2.2.2.1 ≃ₐ[R]
      coneBulkCompletedAlgebra (blowupTargetCompletion (K := K) R X I r hr hcodim model g ω d).2.2.2 :=
    algCatIsoToAlgEquiv (eqToIso (blowupTargetCompletion_eq (K := K) R X I r hr hcodim model g ω
      φX hφX φXt hφXt d))
  IsActualConeBulkStructure (blowupTargetCompletion (K := K) R X I r hr hcodim model g ω d).2.2.2
      e grading 𝒜 F ∧
    ∀ l, IsConeBulkCoefficientLimit
      (blowupTargetCompletion (K := K) R X I r hr hcodim model g ω d).2.2.2 e
      (blowupLaurentZFree R (r : ℤ)) (u l)

end HodgeAtoms.BlowupCoefficientRings
