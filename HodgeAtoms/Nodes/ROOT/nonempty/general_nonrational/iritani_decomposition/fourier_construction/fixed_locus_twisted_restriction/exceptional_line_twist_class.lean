module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry_public.CohomologyRing
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data_public.energy
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data_public.energy.api
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data_public.energy_api2.api
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_private.helpers_0
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_class
public import HodgeAtoms.Nodes.«def».iritani.ordinary_cohomology_ring_even_comm
public import HodgeAtoms.Nodes.«def».algebraic_bundle_singular_chern_character
public import HodgeAtoms.Nodes.«def».singular_chern_character.api
public import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class
public import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class.first
public import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class.line_complex_class
public import HodgeAtoms.Nodes.«def».topological_vector_bundle_on_points.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_vector_bundle_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_vector_bundle_first_chern_class_eq_determinant
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.chern_class_iso_invariant
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern.api
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterExceptionalDivisorClass
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterExceptionalDivisorClass.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.chern_cycle_classes_fixed_normal_chern_identification.dual_first_chern
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.definitions.api
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bundle_chern_character_api.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.localized_laurent_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bundle_rank_trivial
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.is_unit_localized_lambda
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors.api
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.laurent_coefficient_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.linear_inversion.basic
public import TauCeti.RingTheory.Nilpotent.Log
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.CategoryTheory.Action.Concrete
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.localized_laurent_class.api

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct BigOperators DirectSum

namespace HodgeAtoms

open QRR

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)

/-- The Chern character classes of the invertible sheaf `L` (viewed as a finite locally free
sheaf) are `ch_k(L) = k!⁻¹ c₁(L)^k`, where `c₁(L) = - algebraicLineBundleComplexFirstChern L`
in the convention of `algebraicBundleChernClass_one`. -/
theorem bundleChernCharacter_toFiniteLocallyFree
    (F : SmoothProjectiveComplexVariety) (L : InvertibleSheaf F.scheme) (l : ℕ) :
    QRR.bundleChernCharacter F
        ((InvertibleSheaf.toFiniteLocallyFree F.scheme).obj L) l =
      ((l.factorial : ℂ)⁻¹) •
        (-(DirectSum.of (fun n : ℕ =>
            ((TopCat.of (ComplexPoint F.over)).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) 2
          (algebraicLineBundleComplexFirstChern F.over L))) ^ l := by
  classical
  let X := F.over.left
  let E := (InvertibleSheaf.toFiniteLocallyFree F.scheme).obj L
  let E1 : FiniteLocallyFreeSheaf.FixedRank X 1 :=
    (InvertibleSheaf.toFixedRankOne F.scheme).obj L
  have hE1obj : E1.obj = E :=
    InvertibleSheaf.toFixedRankOne_obj_obj F.scheme L
  have hchoose : (QRR.exists_isConstantRank F E).choose = 1 := by
    rw [← QRR.bundleRank_def]
    exact bundleRank_toFiniteLocallyFree F L
  have hrank_gen : ∀ (r : ℕ) (hr : r = 1)
      (Er : FiniteLocallyFreeSheaf.FixedRank X r), Er.obj = E1.obj →
      algebraicBundleSingularChernCharacter F.over r Er ℂ =
        algebraicBundleSingularChernCharacter F.over 1 E1 ℂ := by
    intro r hr Er hEr
    subst r
    have hEr' : Er = E1 :=
      CategoryTheory.ObjectProperty.FullSubcategory.ext hEr
    rw [hEr']
  have hrank :
      algebraicBundleSingularChernCharacter F.over
          (QRR.exists_isConstantRank F E).choose
          ⟨E, (QRR.exists_isConstantRank F E).choose_spec⟩ ℂ =
        algebraicBundleSingularChernCharacter F.over 1 E1 ℂ :=
    hrank_gen (QRR.exists_isConstantRank F E).choose hchoose
      ⟨E, (QRR.exists_isConstantRank F E).choose_spec⟩ (by rw [hE1obj])
  have hbundle :
      QRR.bundleChernCharacter F E l =
        DirectSum.of (fun n : ℕ =>
            ((TopCat.of (ComplexPoint F.over)).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) (2 * l)
          ((algebraicBundleSingularChernCharacter F.over 1 E1 ℂ).2 l) := by
    rw [QRR.bundleChernCharacter_def F E l]
    dsimp only
    rw [hrank]
  rw [show (InvertibleSheaf.toFiniteLocallyFree F.scheme).obj L = E from rfl, hbundle]
  obtain ⟨d, hd⟩ := Smooth.exists_smoothOfRelativeDimension F.over.hom
  letI : SmoothOfRelativeDimension d F.over.hom := hd
  letI : SecondCountableTopology (ComplexPoint F.over) :=
    ComplexPoint.secondCountableTopology (X := F.over)
  obtain ⟨a⟩ := exists_topologicalVectorBundleOnPointsAtlas F.over 1 E1
  let V := topologicalVectorBundleOnPoints F.over 1 E1 a
  have hchar := algebraicBundleSingularChernCharacter_eq F.over 1 E1 a ℂ
  have hsing :
      DirectSum.of (fun n : ℕ =>
          ((TopCat.of (ComplexPoint F.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) (2 * l)
        ((singularChernCharacter (ComplexPoint F.over) (Fin 1 → ℂ)
          V.Fiber ℂ).2 l) =
      ((l.factorial : ℂ)⁻¹) •
        (-(DirectSum.of (fun n : ℕ =>
            ((TopCat.of (ComplexPoint F.over)).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) 2
          (algebraicLineBundleComplexFirstChern F.over L))) ^ l := by
    obtain ⟨φ, hφX, hφch⟩ :=
      singularChernCharacter_snd (ComplexPoint F.over) (Fin 1 → ℂ) V.Fiber ℂ
    let i0 : Fin (Module.finrank ℂ (Fin 1 → ℂ)) := ⟨0, by simp⟩
    have hfin : Module.finrank ℂ (Fin 1 → ℂ) = 1 := by simp
    -- The one-variable Chern character polynomial evaluated at a single root.
    have hpoly : ∀ x : Fin (Module.finrank ℂ (Fin 1 → ℂ)) → ℂ,
        MvPolynomial.eval x
            ((TauCeti.chernCharacterPolynomial
              (Module.finrank ℂ (Fin 1 → ℂ)) l).map (algebraMap ℚ ℂ)) =
          ((l.factorial : ℂ)⁻¹) * x i0 ^ l := by
      intro x
      rw [← MvPolynomial.eval₂_eq_eval_map, ← MvPolynomial.aeval_def]
      let s : Multiset ℂ := {x i0}
      have hs : s.card = Module.finrank ℂ (Fin 1 → ℂ) := by
        rw [hfin]
        simp [s]
      have hfun : (fun j : Fin (Module.finrank ℂ (Fin 1 → ℂ)) =>
          s.esymm (j.1 + 1)) = x := by
        funext j
        have hji : j = i0 := by
          apply Fin.ext
          have hj : (j : ℕ) < 1 := by simpa [hfin] using j.2
          dsimp only [i0]
          omega
        subst hji
        rw [Multiset.esymm_one]
        simp [s, i0]
      rw [← hfun]
      have hmult := @Multiset.aeval_esymm_chernCharacterPolynomial
        (Module.finrank ℂ (Fin 1 → ℂ)) l ℂ _ _ s hs
      rw [hmult]
      have hcoeff : (algebraMap ℚ ℂ) ((l.factorial : ℚ)⁻¹) =
          (l.factorial : ℂ)⁻¹ := by
        rw [map_inv₀, map_natCast]
      have hsum : (Multiset.map (fun x : ℂ => x ^ l) s).sum = x i0 ^ l := by
        simp [s]
      rw [hcoeff, hsum, hfun]
    have hpolynomial :
        (TauCeti.chernCharacterPolynomial
          (Module.finrank ℂ (Fin 1 → ℂ)) l).map (algebraMap ℚ ℂ) =
          MvPolynomial.C ((l.factorial : ℂ)⁻¹) * MvPolynomial.X i0 ^ l := by
      apply MvPolynomial.funext
      intro x
      rw [hpoly x]
      simp
    -- Identify the first Chern class of `E1` with `- algebraicLineBundleComplexFirstChern L`.
    have hdetOneIso :
        (FiniteLocallyFreeSheaf.determinant X 1).obj E1 ≅ L := by
      let hdet := (Scheme.Modules.isFiniteLocallyFree X).ι.mapIso
        ((FiniteLocallyFreeSheaf.determinantOneIso X).app E1)
      have hcod : ((FiniteLocallyFreeSheaf.FixedRank.toFiniteLocallyFree X 1).obj E1).obj =
          L.obj := by
        have h := InvertibleSheaf.fixedRankOneEquiv_functor_obj_obj X L
        rw [InvertibleSheaf.fixedRankOneEquiv_functor X] at h
        exact h
      let edetMod : ((FiniteLocallyFreeSheaf.determinant X 1).obj E1).obj ≅ L.obj :=
        hdet.trans (eqToIso hcod)
      exact (SheafOfModules.isInvertible X).isoMk edetMod
    have hc1 :
        φ (MvPolynomial.X i0) =
          DirectSum.of (fun n : ℕ =>
            ((TopCat.of (ComplexPoint F.over)).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) 2
            (-(algebraicLineBundleComplexFirstChern F.over L)) := by
      rw [hφX i0]
      dsimp only [i0]
      change DirectSum.of (fun n : ℕ =>
          ((TopCat.of (ComplexPoint F.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) (2 * 1)
          ((singularChernCharacter (ComplexPoint F.over) (Fin 1 → ℂ) V.Fiber ℂ).1 1) =
        DirectSum.of (fun n : ℕ =>
          ((TopCat.of (ComplexPoint F.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) 2
          (-(algebraicLineBundleComplexFirstChern F.over L))
      let i1 : Fin (Module.finrank ℂ (Fin 1 → ℂ) + 1) :=
        ⟨1, by omega⟩
      have hfst := singularChernCharacter_fst_of_le (ComplexPoint F.over) (Fin 1 → ℂ)
        V.Fiber ℂ i1
      have hfst' : DirectSum.of (fun n : ℕ =>
          ((TopCat.of (ComplexPoint F.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) 2
          ((singularChernCharacter (ComplexPoint F.over) (Fin 1 → ℂ) V.Fiber ℂ).1 1) =
          masterNormalChernClass (ComplexPoint F.over) (Fin 1 → ℂ) V.Fiber ℂ i1 := by
        simpa [i1] using hfst
      rw [hfst']
      rw [← algebraicBundleChernClass_eq F.over 1 E1 a ℂ]
      have hone := algebraicBundleChernClass_one F.over d 1 E1 i1 rfl
      rw [hone, algebraicVectorBundleFirstChernClass_eq_determinant F.over d 1 E1]
      have hline := algebraicLineBundleFirstChernClass_eq_of_iso F.over d hdetOneIso
      rw [hline, complexIntegralClass_algebraicLineBundleFirstChernClass F.over d L]
    have hcalc := hφch l
    rw [hcalc, hpolynomial]
    rw [map_mul, map_pow]
    have hCX : φ (MvPolynomial.C ((l.factorial : ℂ)⁻¹)) =
        ((l.factorial : ℂ)⁻¹) • (1 : QRR.CohomologyRing F) := by
      rw [MvPolynomial.C_eq_algebraMap]
      rw [AlgHom.commutes]
      exact Algebra.algebraMap_eq_smul_one _
    have hnegC :
        DirectSum.of (fun n : ℕ =>
          ((TopCat.of (ComplexPoint F.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) 2
          (-(algebraicLineBundleComplexFirstChern F.over L)) =
        -(DirectSum.of (fun n : ℕ =>
          ((TopCat.of (ComplexPoint F.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) 2
          (algebraicLineBundleComplexFirstChern F.over L)) :=
      map_neg _ _
    rw [hCX, hc1, hnegC, Algebra.smul_mul_assoc, one_mul]
  rw [hchar]
  exact hsing

/-- The class `T 1 ⊗ 1 - 1 ⊗ D` in `ℂ[λ, λ⁻¹] ⊗ H^*(F)` is a localized Laurent class with
image `λ - D`. -/
theorem isLocalizedLaurentClass_T_sub_embed
    (F : Type) [TopologicalSpace F] (D : OrdinaryCohomologyRing F ℂ) :
    letI : MulAction ℂˣ F :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    IsLocalizedLaurentClass F
      (LaurentPolynomial.T 1 ⊗ₜ[ℂ] (1 : OrdinaryCohomologyRing F ℂ) -
        ((1 : LaurentPolynomial ℂ) ⊗ₜ[ℂ] D))
      (localizedLambda F - embedOrdinaryToLocalized F D) := by
  letI : MulAction ℂˣ F :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  let H := HomogeneousParameterLocalization ℂ
  have hX_mem : (MvPolynomial.X true : MvPolynomial Bool ℂ) ∈
      Submonoid.closure {q : MvPolynomial Bool ℂ | q ≠ 0 ∧ ∃ n : ℕ, q.IsHomogeneous n} :=
    Submonoid.subset_closure ⟨MvPolynomial.X_ne_zero true, 1,
      MvPolynomial.isHomogeneous_X ℂ true⟩
  have hlamH_unit :
      IsUnit (algebraMap (MvPolynomial Bool ℂ) H (MvPolynomial.X true)) :=
    IsLocalization.map_units H ⟨_, hX_mem⟩
  let uH : Hˣ := hlamH_unit.unit
  let powHomH : Multiplicative ℤ →* H :=
    { toFun := fun n => ((uH ^ n.toAdd : Hˣ) : H)
      map_one' := by
        change ((uH ^ (1 : Multiplicative ℤ).toAdd : Hˣ) : H) = 1
        rw [toAdd_one, zpow_zero, Units.val_one]
      map_mul' := fun m n => by
        change ((uH ^ (m * n).toAdd : Hˣ) : H) =
          ((uH ^ m.toAdd : Hˣ) : H) * ((uH ^ n.toAdd : Hˣ) : H)
        rw [toAdd_mul, zpow_add, Units.val_mul] }
  let lamH : LaurentPolynomial ℂ →ₐ[ℂ] H :=
    AddMonoidAlgebra.lift ℂ H ℤ powHomH
  have hlamH_T : lamH (LaurentPolynomial.T (1 : ℤ)) =
      algebraMap (MvPolynomial Bool ℂ) H (MvPolynomial.X true) := by
    change AddMonoidAlgebra.lift ℂ H ℤ powHomH
      (LaurentPolynomial.T (1 : ℤ)) = _
    rw [show LaurentPolynomial.T (1 : ℤ) =
      AddMonoidAlgebra.single (1 : ℤ) (1 : ℂ) from rfl]
    rw [AddMonoidAlgebra.lift_single]
    simp only [one_smul]
    change ((uH ^ (Multiplicative.ofAdd (1 : ℤ)).toAdd : Hˣ) : H) = _
    rw [toAdd_ofAdd, zpow_one]
    simpa [uH] using hlamH_unit.unit_spec
  let lam : LaurentPolynomial ℂ →ₐ[ℂ] LocalizedBorelLoopCohomology F ℂ :=
    ((Algebra.ofId H (LocalizedBorelLoopCohomology F ℂ)).restrictScalars ℂ).comp lamH
  have hlam_apply : ∀ x : LaurentPolynomial ℂ,
      lam x = algebraMap H (LocalizedBorelLoopCohomology F ℂ) (lamH x) := by
    intro x
    rfl
  have hlam_T : lam (LaurentPolynomial.T (1 : ℤ)) = localizedLambda F := by
    rw [hlam_apply, hlamH_T]
    rw [← IsScalarTower.algebraMap_apply (MvPolynomial Bool ℂ) H
      (LocalizedBorelLoopCohomology F ℂ), ← localizedLambda_def]
  have hcomm : ∀ (x : LaurentPolynomial ℂ) (y : OrdinaryCohomologyRing F ℂ),
      Commute (lam x) (embedOrdinaryToLocalized F y) := by
    intro x y
    rw [hlam_apply]
    exact Algebra.commutes (R := H)
      (A := LocalizedBorelLoopCohomology F ℂ) (lamH x)
      (embedOrdinaryToLocalized F y)
  let h : (LaurentPolynomial ℂ ⊗[ℂ] OrdinaryCohomologyRing F ℂ) →ₐ[ℂ]
      LocalizedBorelLoopCohomology F ℂ :=
    Algebra.TensorProduct.lift lam (embedOrdinaryToLocalized F) hcomm
  have h_tmul : ∀ (p : LaurentPolynomial ℂ) (b : OrdinaryCohomologyRing F ℂ),
      h (p ⊗ₜ[ℂ] b) = lam p * embedOrdinaryToLocalized F b := by
    intro p b
    exact Algebra.TensorProduct.lift_tmul lam (embedOrdinaryToLocalized F)
      hcomm p b
  rw [isLocalizedLaurentClass_def]
  refine ⟨h, ?_, ?_, ?_⟩
  · rw [h_tmul, hlam_T, map_one, mul_one]
  · intro b
    rw [h_tmul, map_one lam, one_mul]
  · rw [map_sub, h_tmul, h_tmul]
    simp only [map_one, one_mul, mul_one, hlam_T]

/-- The weight-`1` localized Laurent class of the exceptional line `O_{X̃}(-D)` on the strict
transform of the master degeneration. -/
theorem isLocalizedLaurentClass_masterNormalFactorXt
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let Xt := smoothCenterBlowupVariety X I r hr hcodim
    let VXt : ({1} : Finset ℤ) → FiniteLocallyFreeSheaf Xt.scheme := fun _ =>
      (InvertibleSheaf.toFiniteLocallyFree I.blowUp).obj g.ordinaryCartier.toInvertibleSheaf
    IsLocalizedLaurentClass (ComplexPoint Bl[X.over, I])
      (QRR.equivariantEulerClass Xt (by decide) VXt)
      (masterNormalFactorXt X.over I g 0) := by
  dsimp only
  letI hAlgQ : Algebra ℚ (QRR.CohomologyRing (smoothCenterBlowupVariety X I r hr hcodim)) :=
    Algebra.compHom _ (algebraMap ℚ ℂ)
  let Xt := smoothCenterBlowupVariety X I r hr hcodim
  let L := g.ordinaryCartier.toInvertibleSheaf
  let E := (InvertibleSheaf.toFiniteLocallyFree I.blowUp).obj L
  let VXt : ({1} : Finset ℤ) → FiniteLocallyFreeSheaf Xt.scheme := fun _ => E
  letI : MulAction ℂˣ (ComplexPoint Bl[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Bl[X.over, I])
  obtain ⟨d, hd⟩ := Smooth.exists_smoothOfRelativeDimension Xt.over.hom
  letI : SmoothOfRelativeDimension d Xt.over.hom := hd
  letI : SecondCountableTopology (ComplexPoint Xt.over) :=
    ComplexPoint.secondCountableTopology (X := Xt.over)
  have hD :
      DirectSum.of (fun n : ℕ =>
          ((TopCat.of (ComplexPoint Bl[X.over, I])).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) 2
        (masterExceptionalDivisorClass X.over I g) =
      DirectSum.of (fun n : ℕ =>
          ((TopCat.of (ComplexPoint Xt.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) 2
        (algebraicLineBundleComplexFirstChern Xt.over L) := by
    letI : SmoothOfRelativeDimension d (Bl[X.over, I]).hom := hd
    letI : Smooth (Bl[X.over, I]).hom := inferInstanceAs (Smooth Xt.over.hom)
    letI : IsProjective (Bl[X.over, I]).hom :=
      inferInstanceAs (IsProjective Xt.over.hom)
    letI : IsIntegral (Bl[X.over, I]).left :=
      inferInstanceAs (IsIntegral Xt.scheme)
    letI : T2Space (ComplexPoint Bl[X.over, I]) :=
      IsProjective.complexPoint_t2Space (X := Bl[X.over, I])
    letI : SecondCountableTopology (ComplexPoint Bl[X.over, I]) :=
      ComplexPoint.secondCountableTopology (X := Bl[X.over, I])
    have hdual := algebraicLineBundleComplexFirstChern_dual_of_iso
      (Bl[X.over, I]) d L L (Iso.refl L.obj)
    have heq := masterExceptionalDivisorClass_eq X.over I g
    have hdual' : algebraicLineBundleComplexFirstChern Bl[X.over, I] L.dual =
        -algebraicLineBundleComplexFirstChern Bl[X.over, I] L := hdual
    change DirectSum.of (fun n : ℕ =>
        ((TopCat.of (ComplexPoint Bl[X.over, I])).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) 2
        (masterExceptionalDivisorClass X.over I g) =
      DirectSum.of (fun n : ℕ =>
        ((TopCat.of (ComplexPoint Bl[X.over, I])).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) 2
        (algebraicLineBundleComplexFirstChern Bl[X.over, I] L)
    rw [heq, hdual']
    simp
  let D : QRR.CohomologyRing Xt := DirectSum.of (fun n : ℕ =>
      ((TopCat.of (ComplexPoint Bl[X.over, I])).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) 2
        (masterExceptionalDivisorClass X.over I g)
  have hnegpowD : ∀ n : ℕ, (-D) ^ n = ((-1 : ℂ) ^ n) • D ^ n := by
    intro n
    rw [show (-D) = (-1 : ℂ) • D by simp]
    calc ((-1 : ℂ) • D) ^ n =
        (algebraMap ℂ (QRR.CohomologyRing Xt) (-1) * D) ^ n := by
          rw [Algebra.smul_def]
      _ = (algebraMap ℂ (QRR.CohomologyRing Xt) (-1)) ^ n * D ^ n :=
          (show Commute (algebraMap ℂ (QRR.CohomologyRing Xt) (-1)) D from
            Algebra.commutes (-1 : ℂ) D).mul_pow n
      _ = (algebraMap ℂ (QRR.CohomologyRing Xt) ((-1) ^ n)) * D ^ n := by
          rw [map_pow]
      _ = ((-1 : ℂ) ^ n) • D ^ n := by
          rw [Algebra.smul_def]
  have hch (k : ℕ) : QRR.bundleChernCharacter Xt E k =
      ((k.factorial : ℂ)⁻¹) • (-D) ^ k := by
    have hline := bundleChernCharacter_toFiniteLocallyFree Xt L k
    change QRR.bundleChernCharacter Xt
      ((InvertibleSheaf.toFiniteLocallyFree Xt.scheme).obj L) k = _
    rw [hline]
    have hD' : D = DirectSum.of (fun n : ℕ =>
        ((TopCat.of (ComplexPoint Xt.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) 2
          (algebraicLineBundleComplexFirstChern Xt.over L) := hD
    rw [hD']
  set hW : (0 : ℤ) ∉ ({1} : Finset ℤ) := by decide
  have hinner : ∀ k : ℕ,
      (∑ α : ({1} : Finset ℤ),
        QRR.twistParameter (α : ℤ) k • QRR.bundleChernCharacter Xt (VXt α) k) =
      ((k : ℂ)⁻¹) • D ^ k := by
    intro k
    have huniv : (Finset.univ : Finset ({1} : Finset ℤ)) =
        {⟨1, Finset.mem_singleton_self 1⟩} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subtype.ext (Finset.mem_singleton.mp x.2)
    rw [huniv, Finset.sum_singleton]
    change QRR.twistParameter (1 : ℤ) k • QRR.bundleChernCharacter Xt E k = _
    rw [hch k]
    by_cases hk0 : k = 0
    · subst hk0
      simp [QRR.twistParameter]
    · have htp : QRR.twistParameter (1 : ℤ) k =
          (-1 : ℂ) ^ k * (((k - 1).factorial : ℕ) : ℂ) := by
        simp [QRR.twistParameter, hk0]
      have hfacNat : k * (k - 1).factorial = k.factorial := by
        have hfact := Nat.factorial_succ (k - 1)
        have hk : k = (k - 1) + 1 := by omega
        rw [← hk] at hfact
        exact hfact.symm
      have hfac : ((k.factorial : ℕ) : ℂ) =
          (k : ℂ) * (((k - 1).factorial : ℕ) : ℂ) := by
        exact_mod_cast hfacNat.symm
      have hsign : ((-1 : ℂ) ^ k) * ((-1 : ℂ) ^ k) = 1 := by
        rw [← mul_pow]
        norm_num
      have hkC : (k : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.pos_of_ne_zero hk0).ne'
      have hfC : (((k - 1).factorial : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast Nat.factorial_ne_zero (k - 1)
      rw [htp, hnegpowD k, smul_smul, smul_smul]
      congr 1
      rw [hfac]
      field_simp [hkC, hfC]
      simpa [sq] using hsign
  have hEexponent :
      QRR.twistExponent Xt VXt =
        ∑ k ∈ Finset.range (TopologicalSpace.dim Xt.over.left + 1),
          Polynomial.monomial k (((k : ℂ)⁻¹) • D ^ k) := by
    classical
    apply Polynomial.ext
    intro n
    by_cases hn : n ≤ TopologicalSpace.dim Xt.over.left
    · rw [QRR.twistExponent_coeff_le (F := Xt) (V := VXt) hW n hn, hinner n]
      rw [Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single n]
      · simp [Polynomial.coeff_monomial]
      · intro k _ hkn
        simp [Polynomial.coeff_monomial, hkn]
      · intro hmem
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) hmem
    · have hzero : (QRR.twistExponent Xt VXt).coeff n = 0 :=
        QRR.cohomology_eq_zero Xt (2 * n) (by omega) _
          (QRR.twistExponent_coeff_mem Xt VXt n)
      rw [hzero]
      symm
      rw [Polynomial.finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro k hk
      have hklt : k < n := by
        have := Finset.mem_range.mp hk
        omega
      simp [Polynomial.coeff_monomial, hklt.ne]
  have hDpow : D ^ (TopologicalSpace.dim Xt.over.left + 1) = 0 := by
    have hpow (n : ℕ) : ∃ b : QRR.cohomologyPart Xt (2 * n),
        D ^ n = DirectSum.of (fun m => QRR.cohomologyPart Xt m) (2 * n) b := by
      induction n with
      | zero =>
        refine ⟨TopCat.singularCohomologyZeroOne (k := ℂ)
          (TopCat.of (ComplexPoint Xt.over)), ?_⟩
        rw [pow_zero]
        exact one_ordinaryCohomologyRing (ComplexPoint Xt.over)
      | succ n ih =>
        obtain ⟨b, hb⟩ := ih
        refine ⟨(TopCat.of (ComplexPoint Xt.over)).singularCup ℂ
          (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
          (2 * n) 2 (2 * (n + 1)) (by ring) b
          (masterExceptionalDivisorClass X.over I g), ?_⟩
        rw [pow_succ, hb]
        change DirectSum.of (fun m => QRR.cohomologyPart Xt m) (2 * n) b *
            DirectSum.of (fun m => QRR.cohomologyPart Xt m) 2
              (masterExceptionalDivisorClass X.over I g) = _
        rw [ordinaryCohomologyRing_of_mul_of (ComplexPoint Xt.over)
          (p := 2 * n) (q := 2) (n := 2 * (n + 1)) (by ring) b
          (masterExceptionalDivisorClass X.over I g)]
    obtain ⟨b, hb⟩ := hpow (TopologicalSpace.dim Xt.over.left + 1)
    rw [hb]
    exact QRR.cohomology_eq_zero Xt (2 * (TopologicalSpace.dim Xt.over.left + 1))
      (by omega)
      (DirectSum.of (fun m => QRR.cohomologyPart Xt m)
        (2 * (TopologicalSpace.dim Xt.over.left + 1)) b)
      (DirectSum.of_mem_summand _ _)
  let y : Polynomial (QRR.CohomologyRing Xt) :=
    (1 : Polynomial (QRR.CohomologyRing Xt)) - Polynomial.C D * Polynomial.X
  have hy1 : y - 1 = Polynomial.monomial 1 (-D) := by
    rw [show y - 1 = -(Polynomial.C D * Polynomial.X) by
      rw [show y = (1 : Polynomial (QRR.CohomologyRing Xt)) -
        Polynomial.C D * Polynomial.X from rfl]
      abel]
    rw [Polynomial.C_mul_X_eq_monomial]
    rw [← Polynomial.monomial_neg]
  have hyPow : (y - 1) ^ (TopologicalSpace.dim Xt.over.left + 1) = 0 := by
    rw [hy1, Polynomial.monomial_pow]
    rw [show 1 * (TopologicalSpace.dim Xt.over.left + 1) =
      TopologicalSpace.dim Xt.over.left + 1 by omega]
    have hnegDpow : (-D) ^ (TopologicalSpace.dim Xt.over.left + 1) = 0 := by
      rw [hnegpowD, hDpow, smul_zero]
    rw [hnegDpow]
    simp
  have hrat : ∀ (q : ℚ) (x : QRR.CohomologyRing Xt),
      q • x = ((q : ℂ)) • x := by
    intro q x
    rw [Algebra.smul_def, Algebra.smul_def]
    change (algebraMap ℚ (QRR.CohomologyRing Xt) q) * x =
      (algebraMap ℂ (QRR.CohomologyRing Xt) (algebraMap ℚ ℂ q)) * x
    rfl
  have hratPoly : ∀ (q : ℚ) (x : Polynomial (QRR.CohomologyRing Xt)),
      q • x = ((q : ℂ)) • x := by
    intro q x
    rw [Algebra.smul_def, Algebra.smul_def]
    rw [Polynomial.algebraMap_apply, Polynomial.algebraMap_apply]
    change Polynomial.C (algebraMap ℚ (QRR.CohomologyRing Xt) q) * x =
      Polynomial.C (algebraMap ℂ (QRR.CohomologyRing Xt) (algebraMap ℚ ℂ q)) * x
    rw [show algebraMap ℚ (QRR.CohomologyRing Xt) q =
        algebraMap ℂ (QRR.CohomologyRing Xt) (algebraMap ℚ ℂ q) from rfl]
  have hlog : IsNilpotent.log y = -QRR.twistExponent Xt VXt := by
    rw [IsNilpotent.log_eq_sum hyPow, hEexponent, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    by_cases hi0 : i = 0
    · subst i
      simp
    · have hiC : (i : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.pos_of_ne_zero hi0).ne'
      have hsign2 : ((-1 : ℂ) ^ (i + 1)) * ((-1 : ℂ) ^ i) = -1 := by
        rw [← pow_add]
        have he : i + 1 + i = (2 * i) + 1 := by omega
        rw [he, pow_add, pow_mul]
        norm_num
      have hscalar :
          (((-1 : ℚ) ^ (i + 1) / (i : ℚ) : ℚ) : ℂ) * ((-1 : ℂ) ^ i) =
            -((i : ℂ)⁻¹) := by
        have hcast : (((-1 : ℚ) ^ (i + 1) / (i : ℚ) : ℚ) : ℂ) =
            ((-1 : ℂ) ^ (i + 1)) / (i : ℂ) := by
          norm_num [Rat.cast_div, Rat.cast_pow]
        rw [hcast, div_mul_eq_mul_div, hsign2, div_eq_mul_inv]
        simp
      rw [hy1, Polynomial.monomial_pow, show 1 * i = i by omega]
      rw [Polynomial.smul_monomial]
      rw [hrat, hnegpowD i, smul_smul, hscalar]
      rw [neg_smul]
      rw [Polynomial.monomial_neg]
  have htwist : QRR.twistCohomologyClass Xt hW VXt (-1) = y := by
    rw [QRR.twistCohomologyClass_eq_sum]
    have hpowneg : (-QRR.twistExponent Xt VXt) ^
        (TopologicalSpace.dim Xt.over.left + 1) = 0 := by
      have hnegpow : (-QRR.twistExponent Xt VXt) ^
          (TopologicalSpace.dim Xt.over.left + 1) =
          ((-1 : ℂ) ^ (TopologicalSpace.dim Xt.over.left + 1)) •
            QRR.twistExponent Xt VXt ^ (TopologicalSpace.dim Xt.over.left + 1) := by
        rw [show -(QRR.twistExponent Xt VXt) =
            (-1 : ℂ) • QRR.twistExponent Xt VXt by simp]
        calc ((-1 : ℂ) • QRR.twistExponent Xt VXt) ^
              (TopologicalSpace.dim Xt.over.left + 1) =
            (algebraMap ℂ (Polynomial (QRR.CohomologyRing Xt)) (-1) *
              QRR.twistExponent Xt VXt) ^
                (TopologicalSpace.dim Xt.over.left + 1) := by
              rw [Algebra.smul_def]
          _ = (algebraMap ℂ (Polynomial (QRR.CohomologyRing Xt)) (-1)) ^
                (TopologicalSpace.dim Xt.over.left + 1) *
              QRR.twistExponent Xt VXt ^
                (TopologicalSpace.dim Xt.over.left + 1) :=
              (show Commute
                (algebraMap ℂ (Polynomial (QRR.CohomologyRing Xt)) (-1))
                (QRR.twistExponent Xt VXt) from
                Algebra.commutes (-1 : ℂ) (QRR.twistExponent Xt VXt)).mul_pow
                (TopologicalSpace.dim Xt.over.left + 1)
          _ = (algebraMap ℂ (Polynomial (QRR.CohomologyRing Xt))
                ((-1) ^ (TopologicalSpace.dim Xt.over.left + 1))) *
              QRR.twistExponent Xt VXt ^
                (TopologicalSpace.dim Xt.over.left + 1) := by
              rw [map_pow]
          _ = ((-1 : ℂ) ^ (TopologicalSpace.dim Xt.over.left + 1)) •
              QRR.twistExponent Xt VXt ^
                (TopologicalSpace.dim Xt.over.left + 1) := by
              rw [Algebra.smul_def]
      rw [hnegpow, QRR.twistExponent_pow_eq_zero Xt VXt, smul_zero]
    have hsum_eq_exp :
        (∑ r ∈ Finset.range (TopologicalSpace.dim Xt.over.left + 1),
          ((r.factorial : ℂ)⁻¹) • ((-QRR.twistExponent Xt VXt) ^ r)) =
          IsNilpotent.exp (-QRR.twistExponent Xt VXt) := by
      rw [IsNilpotent.exp_eq_sum hpowneg]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hratPoly ((r.factorial : ℚ)⁻¹) ((-QRR.twistExponent Xt VXt) ^ r)]
      have hcast : (((r.factorial : ℚ)⁻¹ : ℚ) : ℂ) = (r.factorial : ℂ)⁻¹ :=
        Rat.cast_inv_nat r.factorial
      rw [hcast]
    have hnegone : (-1 : ℤ) • QRR.twistExponent Xt VXt =
        -QRR.twistExponent Xt VXt := by
      simp
    rw [hnegone, hsum_eq_exp, ← hlog]
    exact IsNilpotent.exp_log ⟨_, hyPow⟩
  have hinv : QRR.invTwistCohomologyClass Xt hW VXt =
      ((1 : LaurentPolynomial ℂ) ⊗ₜ[ℂ] (1 : QRR.CohomologyRing Xt)) -
        (LaurentPolynomial.T (-1) ⊗ₜ[ℂ] D) := by
    rw [QRR.invTwistCohomologyClass_def, htwist]
    have hcoeff : ∀ j : ℕ, (y : Polynomial (QRR.CohomologyRing Xt)).coeff j =
        if j = 0 then 1 else if j = 1 then -D else 0 := by
      intro j
      rw [show y = (1 : Polynomial (QRR.CohomologyRing Xt)) -
          Polynomial.C D * Polynomial.X from rfl,
        Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul,
        Polynomial.coeff_X]
      by_cases hj0 : j = 0
      · subst j
        simp
      · by_cases hj1 : j = 1
        · subst j
          simp
        · have h1j : (1 : ℕ) ≠ j := by omega
          simp [hj0, hj1, h1j]
    by_cases hdpos : 0 < TopologicalSpace.dim Xt.over.left
    · obtain ⟨d', hd'⟩ : ∃ d', TopologicalSpace.dim Xt.over.left = d' + 1 :=
        ⟨TopologicalSpace.dim Xt.over.left - 1, by omega⟩
      rw [hd', show d' + 1 + 1 = (d' + 1) + 1 by omega]
      rw [Finset.sum_range_succ']
      rw [Finset.sum_range_succ']
      have htail : ∀ k : ℕ,
          ((LaurentPolynomial.T (-(((k + 1 + 1 : ℕ)) : ℤ)) : LaurentPolynomial ℂ) ⊗ₜ[ℂ]
            ((y : Polynomial (QRR.CohomologyRing Xt)).coeff (k + 1 + 1))) = 0 := by
        intro k
        have hk : k + 1 + 1 = k + 2 := by omega
        rw [hk, hcoeff (k + 2)]
        simp
      rw [Finset.sum_eq_zero (fun k _ => htail k)]
      rw [hcoeff 1, hcoeff 0]
      simp
      rw [TensorProduct.tmul_neg]
      abel
    · have hdim0 : TopologicalSpace.dim Xt.over.left = 0 := by omega
      have hD0 : D = 0 :=
        QRR.cohomology_eq_zero Xt 2 (by omega) D (DirectSum.of_mem_summand _ _)
      rw [hdim0, Finset.sum_range_one, hcoeff 0]
      simp [hD0]
  have hclass : QRR.equivariantEulerClass Xt hW VXt =
      (LaurentPolynomial.T 1 ⊗ₜ[ℂ] (1 : QRR.CohomologyRing Xt)) -
        ((1 : LaurentPolynomial ℂ) ⊗ₜ[ℂ] D) := by
    rw [QRR.equivariantEulerClass_def]
    have huniv : (Finset.univ : Finset ({1} : Finset ℤ)) =
        {⟨1, Finset.mem_singleton_self 1⟩} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subtype.ext (Finset.mem_singleton.mp x.2)
    rw [huniv, Finset.prod_singleton]
    have hrank : QRR.bundleRank Xt
        (VXt ⟨1, Finset.mem_singleton_self 1⟩) = 1 := by
      exact bundleRank_toFiniteLocallyFree Xt L
    simp only [hrank]
    have hfac : QRR.equivariantEulerFactor (1 : ℤ) ((1 : ℕ) : ℤ) =
        LaurentPolynomial.T 1 := by
      rw [QRR.equivariantEulerFactor_def]
      norm_num
    rw [hfac, hinv, smul_sub]
    have hsmul1 : (LaurentPolynomial.T 1 : LaurentPolynomial ℂ) •
        ((1 : LaurentPolynomial ℂ) ⊗ₜ[ℂ] (1 : QRR.CohomologyRing Xt)) =
        LaurentPolynomial.T 1 ⊗ₜ[ℂ] (1 : QRR.CohomologyRing Xt) := by
      change (LaurentPolynomial.T 1 * (1 : LaurentPolynomial ℂ)) ⊗ₜ[ℂ]
        (1 : QRR.CohomologyRing Xt) =
        LaurentPolynomial.T 1 ⊗ₜ[ℂ] (1 : QRR.CohomologyRing Xt)
      simp
    have hsmul2 : (LaurentPolynomial.T 1 : LaurentPolynomial ℂ) •
        (LaurentPolynomial.T (-1) ⊗ₜ[ℂ] D) =
        ((1 : LaurentPolynomial ℂ) ⊗ₜ[ℂ] D) := by
      change (LaurentPolynomial.T 1 * LaurentPolynomial.T (-1)) ⊗ₜ[ℂ] D =
        ((1 : LaurentPolynomial ℂ) ⊗ₜ[ℂ] D)
      have hT : (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial ℂ) *
          LaurentPolynomial.T (-1) = 1 := by
        rw [← LaurentPolynomial.T_add]
        norm_num
      rw [hT]
    rw [hsmul1, hsmul2]
  have hmaster : masterNormalFactorXt X.over I g 0 =
      localizedLambda (ComplexPoint Bl[X.over, I]) -
        embedOrdinaryToLocalized (ComplexPoint Bl[X.over, I]) D := by
    rw [(embedOrdinaryToLocalized_spec).2.2 X.over I g 0]
    change - embedOrdinaryToLocalized (ComplexPoint Bl[X.over, I]) D +
        localizedLambda (ComplexPoint Bl[X.over, I]) +
        ((0 : ℤ) : ℂ) • localizedZ (ComplexPoint Bl[X.over, I]) =
      localizedLambda (ComplexPoint Bl[X.over, I]) -
        embedOrdinaryToLocalized (ComplexPoint Bl[X.over, I]) D
    rw [Int.cast_zero, zero_smul, add_zero]
    abel
  rw [hmaster, hclass]
  exact isLocalizedLaurentClass_T_sub_embed (ComplexPoint Bl[X.over, I]) D

end HodgeAtoms
