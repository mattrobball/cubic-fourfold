module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.canonical_slice_matrices
public import HodgeAtoms.Nodes.«def».iritani.kirwan_slice_series
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes
public import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections
public import HodgeAtoms.Nodes.«def».iritani.laurent_fourier_comparison
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series
public import HodgeAtoms.Nodes.«def».iritani.master_blowup_ample_divisor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_master_coordinates
public import HodgeAtoms.Nodes.«def».iritani.finite_cone_bulk_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators
public import HodgeAtoms.Nodes.«def».iritani.cone_bulk_truncation_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_flat_equations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.actual_pullback_intertwining_along

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.source_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.source_comparison.kirwan_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.source_comparison.slice_columns
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.canonical_restriction
import HodgeAtoms.Nodes.«def».iritani.admissible_coordinate_inverse.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.exists_matrices.restricted_comparison_columns

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.slice_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.ramified_slice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.finite_slice_master_coordinate_degree

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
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

attribute [local irreducible] blowupTargetCompletion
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

local notation "Idx(" a "," b "," r ")" => (Σ q, a q) ⊕ (Σ q, Fin (r - 1) × b q)
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

private theorem normIntegral (X : SmoothProjectiveComplexVariety) :
    X.isIntegral = SmoothProjectiveComplexVariety.instIsIntegralLeftSchemeOver X := rfl

private theorem normSmooth (X : SmoothProjectiveComplexVariety) :
    X.smooth = SmoothProjectiveComplexVariety.instSmoothHomSchemeOver X := rfl

private theorem normProjective (X : SmoothProjectiveComplexVariety) :
    X.projective = SmoothProjectiveComplexVariety.instIsProjectiveHomSchemeOver X := rfl

private theorem normTorus (h : Finite (Fin 1)) :
    @TauCeti.SplitTorus.groupScheme ℂ (Fin 1) _ h =
      @TauCeti.SplitTorus.groupScheme ℂ (Fin 1) _ (Finite.of_fintype _) := rfl

private theorem normFin (h : NeZero 1) :
    @Fin.instInhabited 1 h = @Fin.instInhabited 1 (@Nat.instNeZeroSucc 0) := rfl

private theorem normPair (X : SmoothProjectiveComplexVariety) (h : IsProper X.over.hom)
    (L : InvertibleSheaf X.over.left) :
    @oneCyclePairing ℂ _ _ X.over.hom h L =
      @oneCyclePairing ℂ _ _ X.over.hom (@IsProjective.isProper _ _ _
        (SmoothProjectiveComplexVariety.instIsProjectiveHomSchemeOver X)) L := rfl

private theorem normGroup (V : Scheme)
    (h : AddSubgroupClass (AddSubgroup (AlgebraicCycle V ℤ)) (AlgebraicCycle V ℤ)) :
    @AddSubgroupClass.toAddCommGroup _ (oneCycleGroup V) _ _ _ h =
      @AddSubgroupClass.toAddCommGroup _ (oneCycleGroup V) _ _ _ AddSubgroup.instAddSubgroupClass := rfl

private theorem normQuot {G : Type} [AddGroup G] [IsAddCommutative G]
    (N : AddSubgroup G) (h : N.Normal) :
    @QuotientAddGroup.Quotient.addGroup G _ N h =
      @QuotientAddGroup.Quotient.addGroup G _ N (AddSubgroup.normal_of_isAddCommutative N) := rfl

private theorem normEquiv (R M M' : Type) [Semiring R] [AddCommMonoid M] [AddCommMonoid M']
    [Module R M] [Module R M'] (p q : RingHomInvPair (RingHom.id R) (RingHom.id R)) :
    @LinearEquiv R R _ _ (RingHom.id R) (RingHom.id R) p q M M' _ _ _ _ =
      @LinearEquiv R R _ _ (RingHom.id R) (RingHom.id R) RingHomInvPair.ids RingHomInvPair.ids
        M M' _ _ _ _ := rfl

private theorem normEquivLike (R M M' : Type) [Semiring R] [AddCommMonoid M] [AddCommMonoid M']
    [Module R M] [Module R M'] (p q : RingHomInvPair (RingHom.id R) (RingHom.id R)) :
    @DFinsupp.instEquivLikeLinearEquiv R R _ _ (RingHom.id R) (RingHom.id R) p q M M' _ _ _ _ =
      @DFinsupp.instEquivLikeLinearEquiv R R _ _ (RingHom.id R) (RingHom.id R) RingHomInvPair.ids RingHomInvPair.ids
        M M' _ _ _ _ := rfl

private theorem normSymm (R M M' : Type) [Semiring R] [AddCommMonoid M] [AddCommMonoid M']
    [m : Module R M] [m' : Module R M'] (p q : RingHomInvPair (RingHom.id R) (RingHom.id R))
    (e : M ≃ₗ[R] M') :
    @LinearEquiv.symm R R M M' _ _ _ _ m m' (RingHom.id R) (RingHom.id R) p q e =
      @LinearEquiv.symm R R M M' _ _ _ _ m m' (RingHom.id R) (RingHom.id R)
        RingHomInvPair.ids RingHomInvPair.ids e := rfl

/-- The finite slice evaluates the comparison matrix of the slice series in the completed
coefficient algebra, for every choice of bulk degrees that extends those of the Kirwan basis. -/
theorem exists_isCanonicalKirwanSliceMatrices
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hOneX : ∃ i, bX 0 i = TopCat.singularCohomologyZeroOne (k := ℂ)
      (TopCat.of (ComplexPoint X.over)))
    (hOneZ : ∃ i, bZ 0 i = TopCat.singularCohomologyZeroOne (k := ℂ)
      (TopCat.of (ComplexPoint Z[X.over,I])))
    [Fintype (Σ q, ιX q)] [Fintype (Σ q, ιZ q)]
    [Fintype (Idx(ιX,ιZ,r))] [LinearOrder (Idx(ιX,ιZ,r))]
    (bXt : Module.Basis (Idx(ιX,ιZ,r)) ℂ (OrdinaryCohomologyRing
      (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ))
    (hXt : ∀ i, bXt i = finiteSliceKirwanClasses X I r hr codimension g h bX bZ hOneX hOneZ i)
    {N : ℕ} (frame : MasterEquivariantFrame X I g N) (one : Fin N) (hOne : frame.basis one = 1)
    (P : MasterFourierParameterSpace X I r hr codimension g
      (fun (c : Fin N ×ₗ ℕ) => 2 - (frame.degree c.1 : ℤ) - 2 * (c.2 : ℤ)))
    (hP : GeometricFourierUnitFactorization X I r hr codimension g N frame.basis one frame.degree P)
    (V U : Idx(ιX,ιZ,r) → 𝒮((Sum.elim (fun i => (i.1 : ZMod 2)) (fun i => (i.1 : ZMod 2)) :
        Idx(ιX,ιZ,r) → ZMod 2),(masterEffectiveEnergy X.over I r hr codimension g
        (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ω),LaurentSeries ℂ))
    (ΨW : Matrix (Idx(ιX,ιZ,r)) (Idx(ιX,ιZ,r)) 𝒮((Sum.elim (fun i => (i.1 : ZMod 2)) (fun i => (i.1 : ZMod 2)) :
        Idx(ιX,ιZ,r) → ZMod 2),(masterEffectiveEnergy X.over I r hr codimension g
        (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ω),
        LaurentSeries (LaurentPolynomial ℂ)))
    (hS : IsKirwanSliceSeries X I r hr codimension g ω h bX bZ
      (hOneX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _))
      (hOneZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _))
      frame P one hOne hP bXt V U ΨW)
    (dτ : {n : ℕ // 0 < n} → ℕ)
    (τIndex : Idx(ιX,ιZ,r) ↪ {n : ℕ // 0 < n}) (hmono : StrictMono τIndex)
    (hdeg : ∀ i, dτ (τIndex i) = Sum.elim (fun a => a.1) (fun a => 2 * a.2.1.val + a.1 + 2) i) :
    ∃ E E', IsCanonicalKirwanSliceMatrices X I r hr codimension g h ω bX bZ bXt dτ τIndex U ΨW E E' := by
  have : Infinite (Fin N ×ₗ ℕ) :=
    Infinite.of_injective (fun n : ℕ => (⟨one, n⟩ : Fin N ×ₗ ℕ))
      (fun a b hab => congrArg (fun z : Fin N ×ₗ ℕ => z.2) hab)
  have : Infinite {a : ℕ // 0 < a} :=
    Infinite.of_injective (fun n : ℕ => (⟨n + 1, Nat.succ_pos n⟩ : {a : ℕ // 0 < a}))
      (fun a b hab => Nat.succ_injective (congrArg Subtype.val hab))
  have : Countable (Fin N ×ₗ ℕ) := inferInstanceAs (Countable (Fin N × ℕ))
  obtain ⟨enum⟩ : Nonempty ({a : ℕ // 0 < a} ≃ (Fin N ×ₗ ℕ)) := nonempty_equiv_of_countable
  have ux := hOneX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _)
  have uz := hOneZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _)
  have hc := hS.comparison
  refine hc.elim fun A₀ hc => hc.elim fun B₀ hc => hc.elim fun C₀ hc => hc.elim fun Aθ hc => hc.elim fun Φθ hc => hc.elim fun Tθ hc => hc.elim fun Vθ hc => ?_
  have hcols := hc.1
  have hT := hc.2.1
  have hV := hc.2.2.1
  have hA := hc.2.2.2.1
  have hX := hc.2.2.2.2.1
  have hZ := hc.2.2.2.2.2.1
  have hunit := hc.2.2.2.2.2.2.1
  have hloop := hc.2.2.2.2.2.2.2
  have hw := exists_kirwanSourceColumns X I r hr codimension g h ω bX bZ ux uz bXt hXt
    frame P A₀ B₀ C₀ hcols
  refine hw.elim fun maps hw => hw.elim fun word hw => ?_
  have hproj := hw.1
  have hword := hw.2.1
  have hres := hw.2.2
  have hs := exists_kirwanSourceComparison X I r hr codimension g h ω bX bZ ux uz bXt hXt
    frame one hOne P hP enum
  have hs' := hs maps word hproj hword
  have hrst := iritaniFiniteSlice_canonicalRestriction X I r hr codimension g h bX bZ hOneX hOneZ N
  have hstep := hrst frame.basis one frame.degree hOne frame.homogeneous P hP bXt
  have hstep' := hstep (by
    rintro (i | ⟨q, l, i⟩)
    · refine (hXt _).trans ?_
      have he := finiteSliceKirwanClasses_inl X I r hr codimension g h bX bZ hOneX hOneZ i
      dsimp only at he
      refine he.trans ?_
      rw [DirectSum.of_eq_same]
    · refine (hXt _).trans ?_
      have he := finiteSliceKirwanClasses_inr X I r hr codimension g h bX bZ hOneX hOneZ ⟨q,l,i⟩
      dsimp only at he
      refine he.trans ?_
      rw [DirectSum.of_eq_same]) ω enum τIndex hmono dτ (by
        rintro (i | ⟨q,l,i⟩) <;> exact hdeg _)
  have hinv := (isAdmissibleCoordinateInverse_iff _ _ _ _).mp hS.inverse
  have hz := fun i => (hinv i).1
  have hvT := fun i => (hinv i).2.1
  have hTv := fun i => (hinv i).2.2
  have hmaps := hstep' V (fun i k =>
    (congrArg (fun x : LaurentSeries ℂ => x.coeff k) (hz i)).trans (by simp)) hvT hTv
  have hmap := hmaps maps hproj
  -- Use identical proof arguments for the two presentations of the completed
  -- ring. This keeps unification of the two graph predicates local.
  set_option backward.dsimp.proofs true in
    dsimp +instances -proj -iota only [normIntegral, normSmooth, normProjective,
      normTorus, normFin, normPair X, normGroup, normQuot, normEquiv, normEquivLike, normSymm, inferInstance] at hs' hmap hres
  have both := exists_restrictedComparisonColumns hmap hs'
  refine both.elim fun Ψ hb => hb.elim fun a hb => hb.elim fun φ hb =>
    hb.elim fun v hb => hb.elim fun σ hb => ?_
  have ha := hb.1.1
  have hφX := hb.1.2.1
  have hφZ := hb.1.2.2.1
  have hact := hb.1.2.2.2.1
  have hpar := hb.1.2.2.2.2
  have hout := hb.2
  have hv := hout.1
  have hσs := hout.2.1
  have hσQ := hout.2.2.1
  have hσb := hout.2.2.2.1
  have htr := hout.2.2.2.2.1
  have hall := hout.2.2.2.2.2.1
  have hmem := hout.2.2.2.2.2.2.1
  have hright := hout.2.2.2.2.2.2.2.1
  have hleft := hout.2.2.2.2.2.2.2.2.1
  have hconn := @hout.2.2.2.2.2.2.2.2.2.1
  have hbase := hout.2.2.2.2.2.2.2.2.2.2.1
  have hcenter := hout.2.2.2.2.2.2.2.2.2.2.2
  -- Ramification on the normalized inverse is measured in units of r − 1.
  have hstride : ((ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℕ) : ℤ) / ((r : ℤ) - 1) =
      if Even r then 1 else 2 := by
    rw [ramificationIndex_natCast]
    by_cases hE : Even r
    · have hEZ : Even (r : ℤ) := by obtain ⟨k, hk⟩ := hE; exact ⟨k, by omega⟩
      rw [ite_eq_left hEZ, ite_eq_left hE]
      exact Int.ediv_self (by omega)
    · have hEZ : ¬ Even (r : ℤ) := by
        intro ⟨k, hk⟩
        have hkn : k = (k.natAbs : ℤ) := by omega
        have hre : r = k.natAbs + k.natAbs := by omega
        exact hE ⟨k.natAbs, hre⟩
      rw [ite_eq_right hEZ, ite_eq_right hE]
      rw [mul_comm 2 ((r : ℤ) - 1)]
      exact Int.mul_ediv_cancel_left 2 (by omega)
  let K := Idx(ιX,ιZ,r)
  let p : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
  let deg : K → ℕ := Sum.elim (fun a => a.1) (fun a => 2 * a.2.1.val + a.1 + 2)
  have hp : ∀ i, p i = (deg i : ZMod 2) := by
    rintro (i | ⟨q,l,i⟩) <;> simp [p, deg, show (2 : ZMod 2) = 0 from by decide]
  have hinvθ := kirwanRamifiedInverse X I r hr codimension g h ω bX bZ hOneX hOneZ bXt hXt frame one hOne P hP V Tθ Vθ hS.inverse hT hV
  let coords := finiteSliceMasterCoordinates X I r hr codimension g h bX bZ hOneX hOneZ N frame.basis
  have hcoords := finiteSliceMasterCoordinateDegree X I r hr codimension g h bX bZ hOneX hOneZ N
    frame.basis frame.degree frame.homogeneous
  have hcoorddeg : ∀ i a, coords i a ≠ 0 → frame.degree a.1 + 2 * a.2 = deg i := by
    intro i a ha
    have hcoord := hcoords i a ha
    with_reducible refine hcoord.trans ?_
    rcases i with i|⟨q,l,i⟩ <;> rfl
  have hentry0 := kirwanFiniteSliceCoefficient X I r hr codimension g ω bX bZ bXt
    frame.degree enum coords dτ τIndex hmono hcoorddeg hdeg
  set_option backward.dsimp.proofs true in
    dsimp +instances -proj -iota only [normIntegral, normSmooth, normProjective,
      normTorus, normFin, normPair X, normGroup, normQuot, normEquiv, normEquivLike, normSymm, inferInstance] at hentry0
  have hentryV := hentry0 Vθ
  have hentryv := hentryV (fun i => by with_reducible exact (v i).val)
  have hentry1 := hentryv (by with_reducible exact σ)
  have hentry2 := hentry1 hinvθ.1 hinvθ.2.1
  have hentry3 := hentry2
    (fun i => by with_reducible exact (v i).property) (by
      intro i β n z k hn
      have hcoef := hv i β n z k (fun l hl => hn l (by
        rw [hdeg]
        rcases l with l|⟨q,l,i⟩ <;> exact hl))
      with_reducible refine hcoef.trans ?_
      rw [hinvθ.2.2, hstride]
      by_cases hz : z = 0
      · simp only [hz, true_and, ite_true]
        split <;> simp
      · simp only [hz, false_and, ite_false])
  have hentry := hentry3 (by with_reducible exact hσs) (by with_reducible exact hσQ) (by with_reducible exact hσb) (by with_reducible exact htr)
  have hentry4 := hentry (by with_reducible exact Ψ) (by with_reducible exact a)
    (by with_reducible exact φ) Aθ Φθ ΨW
  have hfull := hentry4 (by with_reducible exact hact) (by
    intro j i β ν z k hh
    have hh' := hpar j i β ν z k (by with_reducible exact hh)
    refine hh'.trans ?_
    clear hh' hh
    refine Eq.trans ?_ (congrArg₂ (· + ·) (hp j).symm (hp i).symm)
    rcases j with j|⟨q,l,j⟩ <;> rcases i with i|⟨u,t,i⟩ <;> rfl)
  -- Recover all three unrestricted column families from the restriction.
  have hc0 := hfull A₀ B₀ C₀ hres
  have hc1 := hc0
    (by
      refine Sum.forall.mpr ⟨?_, ?_⟩
      · intro j
        have hcol := ha (.inl j)
        dsimp only at hcol ⊢
        with_reducible exact hcol
      · rintro ⟨q, l, j⟩
        have hcol := ha (.inr ⟨q, l, j⟩)
        dsimp only at hcol ⊢
        with_reducible exact hcol)
    (by
      refine Sum.forall.mpr ⟨?_, ?_⟩
      · intro j
        have hcol := hφX (.inl j)
        dsimp only at hcol ⊢
        with_reducible exact hcol
      · rintro ⟨q, l, j⟩
        have hcol := hφX (.inr ⟨q, l, j⟩)
        dsimp only at hcol ⊢
        with_reducible exact hcol)
    (by
      refine Sum.forall.mpr ⟨?_, ?_⟩
      · intro j
        have hcol := hφZ (.inl j)
        dsimp only at hcol ⊢
        with_reducible exact hcol
      · rintro ⟨q, l, j⟩
        have hcol := hφZ (.inr ⟨q, l, j⟩)
        dsimp only at hcol ⊢
        with_reducible exact hcol)
  have hc2 := hc1 hA hX hZ hunit hloop
  refine ⟨(fun i j => σ (Ψ (Pi.basisFun _ _ j) i)), (fun i j => σ (Ψ.symm (Pi.basisFun _ _ j) i)),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    set_option backward.dsimp.proofs true in
      dsimp +instances -proj -iota only [normIntegral, normSmooth, normProjective,
        normTorus, normFin, normPair X, normGroup, normQuot, normEquiv, normEquivLike,
        normSymm, inferInstance]
  · exact hmem
  · with_reducible exact hc2
  · exact hright
  · exact hleft
  · intro top ops t ht
    have substU := hS.substitution
    set_option backward.dsimp.proofs true in
      dsimp +instances -proj -iota only [normIntegral, normSmooth, normProjective,
        normTorus, normFin, normPair X, normGroup, normQuot, normEquiv, normEquivLike,
        normSymm, inferInstance] at substU
    have c1 := @hconn top (by with_reducible exact ops)
    have c2 := c1 (fun i => by with_reducible exact U (.inl i))
      (fun j i => by with_reducible exact U (.inr ⟨i.1,j,i.2⟩))
      (fun i => by with_reducible exact t (.inl i))
      (fun j i => by with_reducible exact t (.inr ⟨i.1,j,i.2⟩))
    with_reducible refine c2 ?_ ?_ ?_ ?_
    · intro i
      have hsx := substU (.inl i)
      dsimp only [Sum.elim_inl] at hsx
      with_reducible exact hsx
    · intro j i
      have hsz := substU (.inr ⟨i.1,j,i.2⟩)
      dsimp only [Sum.elim_inr] at hsz
      with_reducible exact hsz
    · intro i
      with_reducible refine ⟨(ht (.inl i)).1, ?_⟩
      intro β n z k hn
      have eq := (ht (.inl i)).2 β n z k (fun l hl => hn l (by
        rw [hdeg] at hl
        rcases l with l|⟨q,l,i⟩ <;> exact hl))
      with_reducible refine eq.trans ?_
      rw [hstride]
    · intro j i
      with_reducible refine ⟨(ht (.inr ⟨i.1,j,i.2⟩)).1, ?_⟩
      intro β n z k hn
      have eq := (ht (.inr ⟨i.1,j,i.2⟩)).2 β n z k (fun l hl => hn l (by
        rw [hdeg] at hl
        rcases l with l|⟨q,l,i⟩ <;> exact hl))
      with_reducible refine eq.trans ?_
      rw [hstride]
  · intro inp β ν z k i hne
    have eq := hbase inp β ν z k i (by with_reducible exact hne)
    with_reducible refine eq.trans ?_
    rcases inp with inp|⟨q,l,inp⟩ <;> rfl
  · intro inp j β ν z k i hne
    have eq := hcenter inp j β ν z k i (by with_reducible exact hne)
    with_reducible refine eq.trans ?_
    rcases inp with inp|⟨q,l,inp⟩ <;> rfl

end HodgeAtoms
