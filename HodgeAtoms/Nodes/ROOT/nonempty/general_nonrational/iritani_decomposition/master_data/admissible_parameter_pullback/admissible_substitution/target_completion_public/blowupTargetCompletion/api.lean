module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite

public section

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

/-- The weight on the Laurent target has positive nonzero energies and
finite strict sublevels, independently of the bulk degrees. -/
@[blueprint "blowup_target_completion_weight_bounds"]
theorem blowupTargetCompletion_weight_bounds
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
    (d : {a : ℕ // 0 < a} → ℕ) :
    let tc := blowupTargetCompletion R X I r hr hcodim model g ω d
    (∀ β : tc.1, β ≠ 0 → 0 < tc.2.2.1 β) ∧
    (∀ B : ℝ, {β : tc.1 | tc.2.2.1 β < B}.Finite) := by
  intro tc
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
  let MW := effectiveNumericalCurveClasses w
  let lat := equivariantCurveLattice R X I r hr hcodim model g
  have hinj : Function.Injective lat.1.2.1 :=
    blowupCurveCoordinate_injective R X I r hr hcodim model g
  let e : MW ≃+ lat.2.1.1 := AddSubmonoid.equivMapOfInjective MW lat.1.2.1 hinj
  have h := ampleCurveEnergy_pos_and_finite w ω
  constructor
  · intro β hβ
    refine h.1 (e.symm β) fun he => hβ ?_
    exact e.symm.injective (he.trans e.symm.map_zero.symm)
  · intro B
    exact (h.2 B).preimage e.symm.injective.injOn

/-- Component form of `IsBlowupTargetStructure`: the bigrading, parity grading and filtration on
the common coefficient algebra are the actual cone-bulk structure of the blowup target
completion, and every coordinate of `u` lies in the `z`-free coefficient limit. -/
theorem isBlowupTargetStructure_iff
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
      φX hφX φXt hφXt d).2.2.2.1) :
    IsBlowupTargetStructure (K := K) R X I r hr hcodim model g ω φX hφX φXt hφXt d grading 𝒜 F u ↔
      (IsActualConeBulkStructure (blowupTargetCompletion (K := K) R X I r hr hcodim model g ω d).2.2.2
        ((fun {A B : AlgCat R} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[R] B))
          (eqToIso (blowupTargetCompletion_eq (K := K) R X I r hr hcodim model g ω
            φX hφX φXt hφXt d)))
        grading 𝒜 F ∧
      ∀ l, IsConeBulkCoefficientLimit (blowupTargetCompletion (K := K) R X I r hr hcodim model g ω d).2.2.2
        ((fun {A B : AlgCat R} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[R] B))
          (eqToIso (blowupTargetCompletion_eq (K := K) R X I r hr hcodim model g ω
            φX hφX φXt hφXt d)))
        (blowupLaurentZFree R (r : ℤ)) (u l)) := by
  rfl

/-- The chosen completion data are the graded completion for the nonnegative
weight carried by the target package itself. -/
theorem blowupTargetCompletion_canonicalData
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
    (d : {a : ℕ // 0 < a} → ℕ) :
    let tc := blowupTargetCompletion R X I r hr hcodim model g ω d
    let L := blowupLaurent R (r : ℤ)
    ∃ hn : ∀ β : tc.1, 0 ≤ tc.2.2.1 β,
      tc.2.2.2 = @coneBulkGradedCompletion R _ L.1 L.2.1 L.2.2.1 L.2.2.2.1
        L.2.2.2.2.2.1 L.2.2.2.2.2.2.1 L.2.2.2.2.2.2.2.2.1 tc.1 _ tc.2.1 tc.2.2.1 hn d := by
  intro tc L
  refine ⟨?_, ?_⟩
  · intro β
    by_cases h : β = 0
    · rw [h, map_zero]
    exact ((blowupTargetCompletion_weight_bounds R X I r hr hcodim model g ω d).1 β h).le
  · rfl

/-- Display the monoid and degree of a target completion together, retaining
its dependent pair of weight and completion data. -/
@[backward_defeq]
theorem blowupTargetCompletion_eq_sigma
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
    (d : {a : ℕ // 0 < a} → ℕ) :
    blowupTargetCompletion R X I r hr hcodim model g ω d =
      (by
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
        have heQW_nonneg (q : QW) : 0 ≤ eQW q := by
          by_cases h : q = 0
          · rw [h, map_zero]
          exact ((blowupTargetCompletion_weight_bounds R X I r hr hcodim model g ω d).1 q h).le
        let laur := blowupLaurent R (r : ℤ)
        exact ⟨QW, degL.comp QW.subtype, eQW,
          @coneBulkGradedCompletion R inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
            laur.2.2.2.2.2.1 laur.2.2.2.2.2.2.1 laur.2.2.2.2.2.2.2.2.1
            QW inferInstance (degL.comp QW.subtype) eQW heQW_nonneg d⟩) := by
  rfl

end HodgeAtoms.BlowupCoefficientRings
