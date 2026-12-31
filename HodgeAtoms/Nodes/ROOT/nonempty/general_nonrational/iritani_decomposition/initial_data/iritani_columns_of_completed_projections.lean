module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.normalized_fourier_columns
public import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projection_formula
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.normalized_fourier_columns.api
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projection_formula.api
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.api
import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight.api
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.api
import HodgeAtoms.Nodes.«def».iritani.master_shifted_fourier_word.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.api
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_fourier_image.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_polynomial
import HodgeAtoms.Nodes.«def».iritani.master_borel_kirwan_evaluation
import HodgeAtoms.Nodes.«def».iritani.master_borel_kirwan_evaluation_public.masterKirwanMapTotal.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.base_kirwan_images
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_A_initial_limit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series.api
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation.api
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.iritani_columns_of_completed_projections.slice_restrictions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.iritani_columns_of_completed_projections.cone_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.iritani_columns_of_completed_projections.kirwan_kernel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.iritani_columns_of_completed_projections.homogeneous_vanishing

public noncomputable section

open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj TensorProduct Manifold ContDiff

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
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

attribute [local irreducible] masterFourierSourceFiltration CompletedFourierProjections

/-- Specialize completed Fourier projections for a fixed normalized factorization. -/
@[blueprint "iritani_columns_of_completed_projections"]
theorem iritaniColumnsOfCompletedProjections
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i = (TopCat.of (ComplexPoint X.over)).singularCohomologyZeroOne (k := ℂ))
    (hUnitZ : ∃ i, bZ 0 i = (TopCat.of (ComplexPoint Z[X.over,I])).singularCohomologyZeroOne (k := ℂ))
    {N : ℕ} :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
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
    let weight (degree : Fin N → ℕ) (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
    let hUnitX' := hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _)
    let hUnitZ' := hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _)
    ∀ (frame : MasterEquivariantFrame X I g N) (one : Fin N),
      frame.basis one = 1 →
      ∀ P : MasterFourierParameterSpace X I r hr codimension g (weight frame.degree),
        GeometricFourierUnitFactorization X I r hr codimension g N frame.basis one frame.degree P →
        CompletedFourierProjectionFormula X I r hr codimension g h N frame.basis frame.degree P →
        IritaniNormalizedFourierColumns X I r hr codimension g h bX bZ hUnitX' hUnitZ' frame P := by
  dsimp only
  classical
  intro frame one hOne P hUnitFact hProj
  refine (iritaniNormalizedFourierColumns_iff X I r hr codimension g h bX bZ
    (hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _))
    (hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _)) frame P).mpr ?_
  intro ampleW
  haveI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (Torus).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
    complexPoint_continuousSMul W[X.over,I]
  haveI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  haveI : ConnectedSpace X.over.left := inferInstance
  haveI : Smooth X.over.hom := X.smooth
  haveI : IsProjective X.over.hom := X.projective
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  letI : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Bl[X.over,I])
  letI : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
  letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
  obtain ⟨maps, hMaps⟩ := completedFourierProjectionFormula_apply X I r hr codimension g h N
    frame.basis frame.degree P hProj ampleW
  refine ⟨maps, hMaps, ?_⟩
  -- Step 1: Build homogeneous dressed words `word d v` from `CompletedFourierProjections`.
  have hWordExists : ∀ (d : ℕ) (v : ↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) d)),
      ∃ w : (masterFourierSourceFiltration X I r hr codimension g ampleW N frame.basis frame.degree).1 d,
        ∃ R : ((Fin N ×ₗ ℕ) →₀ ℕ) → localizedRationalGiventalSpace X.over I r hr codimension g ampleW,
          let p (δ : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.effectiveNumericalCurveClasses (W[X.over,I]).hom)
              (m : (Fin N ×ₗ ℕ) →₀ ℕ) :=
            if δ = 0 ∧ m = 0 then
              Finsupp.mapDomain (fun i => (i, (0 : ℕ)))
                (frame.basis.repr (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) k : Type)) d v))
            else 0
          MasterFourierHomogeneousInput X I r hr codimension g ampleW N frame.basis frame.degree d p R ∧
            w.val = masterShiftedFourierWord X I r hr codimension g ampleW 0 0 R := by
    intro d v
    let F := ComplexPoint W[X.over,I]
    let H := BorelCohomologyRing F ℂ
    let D := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.effectiveNumericalCurveClasses (W[X.over,I]).hom
    let J := Fin N ×ₗ ℕ
    let bulk (a : J) : ℤ := 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)
    let lat := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.equivariantCurveLattice
      ℂ X.over I r hr codimension _ g
    let coord (δ : D) : lat.2.1.1 :=
      ⟨lat.1.2.1 (masterBlowupCurveEquiv X.over I δ.val),
        ⟨masterBlowupCurveEquiv X.over I δ.val,
          masterBlowupCurveEquiv_mem_effective X.over I δ.property, rfl⟩⟩
    let p (δ : D) (m : J →₀ ℕ) : (Fin N × ℕ) →₀ Polynomial ℂ :=
      if δ = 0 ∧ m = 0 then
        Finsupp.mapDomain (fun i => (i, (0 : ℕ)))
          (frame.basis.repr (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type)) d v))
      else 0
    have hpWt : FourierPositiveInputWeight (fun δ => lat.1.2.2.2 (coord δ)) bulk frame.degree d p := by
      rw [fourierPositiveInputWeight_iff]
      refine ⟨?_, ?_⟩
      · intro δ m ⟨j, _, hm⟩
        have hm0 : m ≠ 0 := by
          intro h0
          simp [h0] at hm
        simp [p, hm0]
      · intro δ m a z k hcoeff
        have hdm : δ = 0 ∧ m = 0 := by
          by_contra hne
          simp [p, hne] at hcoeff
        rcases hdm with ⟨rfl, rfl⟩
        have hz : z = 0 := by
          by_contra hz0
          have hzero : p 0 0 (a, z) = 0 := by
            simp only [p, and_self, ↓reduceIte]
            exact Finsupp.mapDomain_notin_range _ _ (by
              rintro ⟨i, hi⟩
              exact hz0 (congrArg Prod.snd hi).symm)
          rw [hzero] at hcoeff
          exact hcoeff (by simp)
        subst hz
        have hval : p 0 0 (a, 0) =
            frame.basis.repr (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type)) d v) a := by
          simp only [p, and_self, ↓reduceIte]
          rw [Finsupp.mapDomain_apply, Finsupp.sum]
          by_cases ha : a ∈ (frame.basis.repr (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type)) d v)).support
          · rw [Finset.sum_eq_single a]
            · simp
            · intro b _ hba; exact Finsupp.single_eq_of_ne (fun h => hba (congrArg Prod.fst h).symm)
            · intro hnot; exact (hnot ha).elim
          · rw [Finsupp.notMem_support_iff.mp ha]
            exact Finset.sum_eq_zero fun b hb =>
              Finsupp.single_eq_of_ne (fun h => by
                have hab : b = a := (congrArg Prod.fst h).symm
                exact ha (hab ▸ hb))
        rw [hval] at hcoeff
        have hdeg : frame.degree a + 2 * k = d := by
          let A : ℕ → Type := fun n => (borelCohomology (ModuleCat.of ℂ ℂ) F n : Type)
          let x : H := DirectSum.of A d v
          let c : Fin N →₀ Polynomial ℂ := frame.basis.repr x
          have hof_eq : ∀ {n₁ n₂ : ℕ} (_h : n₁ = n₂) (y : A n₁),
              ∃ y' : A n₂, DirectSum.of A n₁ y = DirectSum.of A n₂ y' := by
            rintro n₁ _ rfl y
            exact ⟨y, rfl⟩
          obtain ⟨lam, hlam⟩ : ∃ lam : A 2, borelLambda F ℂ = DirectSum.of A 2 lam := ⟨_, rfl⟩
          have hpow : ∀ (i : Fin N) (m : ℕ),
              ∃ u : A (frame.degree i + 2 * m),
                (borelLambda F ℂ) ^ m * frame.basis i = DirectSum.of A (frame.degree i + 2 * m) u := by
            intro i m
            induction m with
            | zero =>
              refine ⟨(frame.basis i) (frame.degree i), ?_⟩
              rw [pow_zero, one_mul]
              ext n
              by_cases hn : n = frame.degree i
              · subst hn; simp
              · simp [DirectSum.of_eq_of_ne _ _ _ hn, frame.homogeneous i n hn]
            | succ m ih =>
              rcases ih with ⟨u, hu⟩
              rw [pow_succ', mul_assoc, hu, hlam, DirectSum.of_mul_of]
              exact hof_eq (by omega) _
          have hmon : ∀ (i : Fin N) (m : ℕ) (α : ℂ) (n : ℕ),
              n ≠ frame.degree i + 2 * m →
              ((Polynomial.monomial m α : Polynomial ℂ) • frame.basis i) n = 0 := by
            intro i m α n hn
            rcases hpow i m with ⟨u, hu⟩
            have hsmul : (Polynomial.monomial m α : Polynomial ℂ) • frame.basis i =
                DirectSum.of A (frame.degree i + 2 * m) (α • u) := by
              change Polynomial.aeval (R := ℂ) (borelLambda F ℂ) (Polynomial.monomial m α) *
                frame.basis i = _
              rw [Polynomial.aeval_monomial, mul_assoc, hu, ← Algebra.smul_def,
                ← DirectSum.lof_eq_of ℂ, ← map_smul, DirectSum.lof_eq_of]
            rw [hsmul]
            exact DirectSum.of_eq_of_ne _ _ _ hn
          let cGood (i : Fin N) : Polynomial ℂ :=
            ∑ m ∈ (c i).support with frame.degree i + 2 * m = d, Polynomial.monomial m ((c i).coeff m)
          let cBad (i : Fin N) : Polynomial ℂ :=
            ∑ m ∈ (c i).support with frame.degree i + 2 * m ≠ d, Polynomial.monomial m ((c i).coeff m)
          have hsplit : ∀ i : Fin N, cGood i + cBad i = c i := by
            intro i
            dsimp only [cGood, cBad]
            rw [Finset.sum_filter_add_sum_filter_not]
            exact (Polynomial.as_sum_support (c i)).symm
          have hGoodZero : ∀ (i : Fin N) (n : ℕ), n ≠ d → (cGood i • frame.basis i) n = 0 := by
            intro i n hn
            dsimp only [cGood]
            rw [Finset.sum_smul, DirectSum.sum_apply]
            refine Finset.sum_eq_zero fun m hm => ?_
            have hmd : frame.degree i + 2 * m = d := (Finset.mem_filter.mp hm).2
            exact hmon i m ((c i).coeff m) n (by omega)
          have hBadZero : ∀ i : Fin N, (cBad i • frame.basis i) d = 0 := by
            intro i
            dsimp only [cBad]
            rw [Finset.sum_smul, DirectSum.sum_apply]
            refine Finset.sum_eq_zero fun m hm => ?_
            have hmd : frame.degree i + 2 * m ≠ d := (Finset.mem_filter.mp hm).2
            exact hmon i m ((c i).coeff m) d (Ne.symm hmd)
          have hsum_all : ∑ i : Fin N, c i • frame.basis i = x := frame.basis.sum_repr x
          have hsum_good : ∑ i : Fin N, cGood i • frame.basis i = x := by
            ext n
            by_cases hn : n = d
            · subst hn
              have h1 : (∑ i : Fin N, c i • frame.basis i) n = x n := congrArg (fun f : H => f n) hsum_all
              have h2 : ∑ i : Fin N, c i • frame.basis i =
                  (∑ i : Fin N, cGood i • frame.basis i) + ∑ i : Fin N, cBad i • frame.basis i := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [← add_smul, hsplit i]
              rw [h2, DirectSum.add_apply] at h1
              have h3 : (∑ i : Fin N, cBad i • frame.basis i) n = 0 := by
                rw [DirectSum.sum_apply]
                exact Finset.sum_eq_zero fun i _ => hBadZero i
              rw [h3, add_zero] at h1
              exact h1
            · rw [DirectSum.sum_apply, Finset.sum_eq_zero fun i _ => hGoodZero i n hn]
              change 0 = (DirectSum.of A d v) n
              exact (DirectSum.of_eq_of_ne _ _ _ hn).symm
          have hsum_bad : ∑ i : Fin N, cBad i • frame.basis i = 0 := by
            have h2 : ∑ i : Fin N, c i • frame.basis i =
                (∑ i : Fin N, cGood i • frame.basis i) + ∑ i : Fin N, cBad i • frame.basis i := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← add_smul, hsplit i]
            rw [hsum_all, hsum_good] at h2
            exact add_left_cancel (h2.symm.trans (add_zero x).symm)
          have hcBad0 : ∀ i : Fin N, cBad i = 0 :=
            Fintype.linearIndependent_iff.mp frame.basis.linearIndependent cBad hsum_bad
          by_contra hne
          have hka : k ∈ (c a).support := Polynomial.mem_support_iff.mpr hcoeff
          have hcoeff_bad : (cBad a).coeff k = (c a).coeff k := by
            dsimp only [cBad]
            have hcs : ∀ {α : Type} (s : Finset α) (f : α → Polynomial ℂ) (n : ℕ),
                (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
              intro α s f n
              induction s using Finset.induction_on with
              | empty => simp
              | insert x s hx ih => simp [Finset.sum_insert hx, ih]
            rw [hcs]
            rw [Finset.sum_eq_single k]
            · simp
            · intro m _ hmk
              simp [Polynomial.coeff_monomial, hmk]
            · intro hnot
              exact (hnot (Finset.mem_filter.mpr ⟨hka, hne⟩)).elim
          rw [hcBad0 a, Polynomial.coeff_zero] at hcoeff_bad
          exact hcoeff hcoeff_bad.symm
        have hcoord0 : lat.1.2.2.2 (coord 0) = 0 := by
          have : (coord 0).val = 0 := by
            change lat.1.2.1 (masterBlowupCurveEquiv X.over I 0) = 0
            rw [map_zero, map_zero]
          rw [this, map_zero]
        rw [hcoord0]
        simp only [Finsupp.sum_zero_index, zero_add, Nat.cast_zero, mul_zero, add_zero]
        omega
    obtain ⟨R, hR⟩ := completedFourierProjections_exists_input X I r hr codimension g ampleW h N
      frame.basis frame.degree P maps hMaps d p hpWt
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hdata⟩ :=
      completedFourierProjections_input_data X I r hr codimension g ampleW h N
        frame.basis frame.degree P maps hMaps d p R hR
    obtain ⟨hv, _⟩ := hdata 0 0
    have htotal : (d : ℤ) + lat.1.2.2.2 (0 • (0, ![0, 0, 1]) + 0 • (0, ![0, 1, -1])) = d := by
      simp
    have hv' : masterShiftedFourierWord X I r hr codimension g ampleW 0 0 R ∈
        (masterFourierSourceFiltration X I r hr codimension g ampleW N frame.basis frame.degree).1 d := by
      simpa [htotal] using hv
    exact ⟨⟨masterShiftedFourierWord X I r hr codimension g ampleW 0 0 R, hv'⟩, R, hR, rfl⟩
  obtain ⟨word, hWord⟩ :=
    Classical.axiomOfChoice (fun d => Classical.axiomOfChoice (hWordExists d))
  refine ⟨word, hWord, ?_⟩
  -- Keep the tower and column maps from the specification as local definitions.
  intro tower embed A₀ B₀ C₀
  obtain ⟨eZ, heZX, heZC, hAmb, hExc⟩ :=
    iritaniColumns_slice_restrictions X I r hr codimension g h bX bZ hUnitX hUnitZ
  have hBC := fourierBCInitialColumns X I r hr codimension g ampleW h bX bZ
    (hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _))
    (hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _))
    frame one hOne P hUnitFact maps word hMaps hWord
  -- Step 5: Main blowup initial column identity `A₀ v k`.
  have hCone := iritaniColumns_cone_properties X I r hr codimension g ampleW
  let NX0 := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup X.over.left ⧸
    (⨅ L : InvertibleSheaf X.over.left,
      (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing X.over.hom L).ker)
  let G := masterFourierSourceFiltration X I r hr codimension g ampleW N frame.basis frame.degree
  let q := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.qExponent NX0
  let readA (w : ℤ) (x : G.1 w) := (maps.blowup w (embed w x)).val
  -- Transport just the evaluated coefficient, rather than the reindexing predicate.
  have readA_congr {w w' : ℤ} (hw : w = w') (x : G.1 w) (y : G.1 w')
      (hxy : x.val = y.val) (k : ℤ) :
      readA w x (k • q, 0) 0 = readA w' y (k • q, 0) 0 := by
    subst w'
    exact congrArg (fun u : G.1 w => readA w u (k • q, 0) 0) (Subtype.ext hxy)
  -- Match the coefficient ring used by both the cone lemma and the column specification.
  let Xt := smoothCenterBlowupVariety X I r hr codimension
  let HT := OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ
  let κT : BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ →ₗ[ℂ] HT :=
    masterKirwanMapTotal X.over I g h
  let Cₜ : HT →+* Polynomial HT := Polynomial.C
  have hA0 : ∀ v : BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ,
      (eZ.symm ((masterBorelRestriction (R := ℂ) X.over I g v).2.1)).natDegree ≤ r - 1 →
      ∀ k : ℤ, A₀ v k =
        if k = 0 then Cₜ (κT v) else 0 := by
    intro v hvDeg k
    have hterm : ∀ d ∈ v.support,
        readA d (word d (v d)) (k • q, 0) 0 =
        if k = 0 then
          Cₜ (κT
            (DirectSum.of (fun n => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) n : Type)) d (v d)))
        else 0 := by
      intro d _
      have hdDeg := iritaniColumns_homogeneous_deg_reduction X I r g eZ heZX heZC v hvDeg d
      obtain ⟨R, hR, hw_eq⟩ := hWord d (v d)
      obtain ⟨_, _, bx, bt, cz, _, vt, _, hImg, _, _, hvt_supp, _, hsol_vt, _, hReindex⟩ :=
        completedFourierProjections_input_data X I r hr codimension g ampleW h N
          frame.basis frame.degree P maps hMaps d _ R hR
      have hrec0 := hReindex 0 0
      obtain ⟨hv0, hReindex_blowup, _, _⟩ := hrec0
      have h0w : (0 : ℕ) • (⟨(0, ![0, 1, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup NX0) = 0 := zero_nsmul _
      have h0z : ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) = 0 := by simp
      have hx_eq : masterShiftedFourierWord X I r hr codimension g ampleW
            ((0 : ℕ) • (⟨(0, ![0, 1, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup NX0))
            (((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) R =
          (word d (v d)).val := by
        rw [h0w, h0z]; exact hw_eq.symm
      have hw0_eq : (d : ℤ) +
          (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.equivariantCurveLattice
            ℂ X.over I r hr codimension _ g).1.2.2.2
            (0 • (0, ![0, 0, 1]) + 0 • (0, ![0, 1, -1])) = (d : ℤ) := by simp
      have hinj : Function.Injective (fun l : NX0 × (Fin 3 → ℤ) => (l + (0 • (0, ![0, 0, 1]) + 0 • (0, ![0, 1, -1])), (0 : ℤ))) := by
        intro l₁ l₂ heq
        simpa using congrArg Prod.fst heq
      have hval := fourierCoefficientReindex_apply_of_injective hReindex_blowup hinj (k • q) 0
      have h0 : k • q + (0 • (0, ![0, 0, 1]) + 0 • (0, ![0, 1, -1])) = k • q := by
        simp
      rw [h0] at hval
      have hread := readA_congr hw0_eq ⟨_, hv0⟩ (word d (v d)) hx_eq k
      -- Match only the local column abbreviations, keeping the tower opaque.
      with_reducible refine hread.symm.trans (hval.trans ?_)
      have hbt_vanish := iritaniColumns_homogeneous_bt_vanish X I r hr codimension g ampleW h
        bX bZ hUnitX hUnitZ frame one hOne P eZ heZX heZC hAmb hExc hCone.2.1 d (v d) hdDeg
        R bx bt cz hR hImg
      exact hCone.2.2.2 _ P.blowup.primary vt bt
        (κT
          (DirectSum.of (fun n => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) n : Type)) d (v d)))
        (fun l m hl => (P.blowup.support l m (Or.inl hl)).1) hvt_supp hsol_vt hbt_vanish k
    with_reducible refine (Finset.sum_congr rfl hterm).trans ?_
    by_cases hk0 : k = 0
    · subst hk0
      simp only [↓reduceIte]
      exact (map_sum Cₜ
        (fun d => κT
          (DirectSum.of (fun n => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) n : Type)) d (v d)))
        v.support).symm.trans (congrArg Cₜ
          ((map_sum κT _ v.support).symm.trans
            (congrArg κT (DirectSum.sum_support_of v))))
    · simp only [hk0, ↓reduceIte]
      exact Finset.sum_const_zero
  have hUnit : ∀ k : ℤ, A₀ 1 k = if k = 0 then 1 else 0 := by
    intro k
    have h1deg : (eZ.symm ((masterBorelRestriction (R := ℂ) X.over I g 1).2.1)).natDegree ≤ r - 1 := by
      have h1 : (masterBorelRestriction (R := ℂ) X.over I g 1).2.1 = 1 :=
        congrArg (fun x => x.2.1) (map_one (masterBorelRestriction (R := ℂ) X.over I g))
      rw [h1, map_one, Polynomial.natDegree_one]
      exact Nat.zero_le _
    have hA1 := hA0 1 h1deg k
    have hκ1 : κT 1 = 1 := by
      obtain ⟨hD, eXt, _, _, heval⟩ := masterBorelKirwanEvaluation X.over I r hr codimension g h
      change masterKirwanMapTotal X.over I g h 1 = 1
      rw [heval 1]
      have h1 : (masterBorelRestriction (R := ℂ) X.over I g 1).2.2 = 1 :=
        congrArg (fun x => x.2.2) (map_one (masterBorelRestriction (R := ℂ) X.over I g))
      rw [h1, map_one, map_one]
    rw [hκ1, map_one] at hA1
    with_reducible exact hA1
  refine ⟨eZ, heZX, heZC, hAmb, hExc, ?_⟩
  with_reducible exact ⟨hA0, hUnit, hBC⟩

end HodgeAtoms
