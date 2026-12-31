module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild3
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.rank_two_projective_bundle_left_inverse.child1
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.Topology.Instances.ENat
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.divisor_lift
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.finite_comparison
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.cup_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.rank_two_projective_bundle_left_inverse.child1.api.cochain_cup_compatibility.rationalCohomologyTauCetiEquiv_cup
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild2.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild3.api

public section

open AlgebraicGeometry CategoryTheory AlgebraicTopology AlgebraicTopology.Singular MonoidalCategory
open scoped Manifold ContDiff DirectSum TensorProduct

namespace HodgeAtoms

/-- The transported canonical Hodge pieces are preserved by the cup product for arbitrary
complex classes: the comparison sends any element of the transported `(p,q)` piece (in
`ℂ ⊗[ℚ] HQ`) to the de Rham `(p,q)` piece, it identifies the complexified Tau Ceti cup
product (transported along it from the complex cup product) with the scalar extension of
the rational cup product, and the complex cup product of arbitrary elements of the
`(p,q)` and `(r,s)` pieces lies in the `(p+r,q+s)` piece. -/
@[blueprint "transported_canonical_cup_additive"]
theorem transportedCanonicalCupAdditive
    (X : SmoothProjectiveComplexVariety) (d : ℕ)
    [SmoothOfRelativeDimension d X.over.hom]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (ComplexPoint X.over)]
    [CompactSpace (ComplexPoint X.over)] :
    let T := TopCat.of (ComplexPoint X.over)
    let BQ := ModuleCat.of ℚ ℚ
    let BC := ModuleCat.of ℂ ℂ
    let HQ : ℕ → ModuleCat ℚ := fun n => T.singularCohomology BQ ℚ BQ n
    let HC : ℕ → ModuleCat ℂ := fun n => T.singularCohomology BC ℂ BC n
    let hodge := (deRhamClass (E := Fin d → ℂ) (ComplexPoint X.over)).2
    let RQ := ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)
    let j : ∀ n : ℕ, HQ n ⟶ RQ.obj (HC n) := fun n =>
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso ℚ T).1).inv ≫
        (singularCoefficientChange (algebraMap ℚ ℂ) T).1.2 n ≫
          RQ.map ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ)
            n).mapIso (singularCochainULiftIso ℂ T).1).hom
    let Hhc := DirectSum ℕ fun n => (Cohomology ℚ T n : Type)
    let HQtype : ℕ → Type := fun n => HQ n
    let comp : Hhc ≃ₗ[ℚ] DirectSum ℕ HQtype :=
      DirectSum.congrLinearEquiv fun n => (cochainModelComparison ℚ T n).toLinearEquiv
    let compC := LinearEquiv.baseChange ℚ ℂ _ _ comp
    let transpPiece : ℤ × ℤ → Submodule ℂ (ℂ ⊗[ℚ] DirectSum ℕ HQtype) := fun pq =>
      ((canonicalRationalHodgeStructure X.over).piece pq).map compC.toLinearMap
    let embC : ∀ n : ℕ, (ℂ ⊗[ℚ] (HQ n : Type)) → (ℂ ⊗[ℚ] DirectSum ℕ HQtype) :=
      fun n => ⇑(TensorProduct.map LinearMap.id (DirectSum.lof ℚ ℕ HQtype n))
    ∃ φ : ∀ n : ℕ, (ℂ ⊗[ℚ] (HQ n : Type)) ≃ₗ[ℂ] (HC n : Type),
      (∀ n (z : ℂ) (x : (HQ n : Type)),
        φ n (z ⊗ₜ[ℚ] x) = z • ((j n).hom x : (HC n : Type))) ∧
      (∀ (p q : ℕ) (x : Cohomology ℚ T (p + q)),
        (1 : ℂ) ⊗ₜ[ℚ] (DirectSum.of (fun n => (Cohomology ℚ T n : Type)) (p + q) x) ∈
          (canonicalRationalHodgeStructure X.over).piece ((p : ℤ), (q : ℤ)) →
        φ (p + q) ((1 : ℂ) ⊗ₜ[ℚ] ((cochainModelComparison ℚ T (p + q)).toLinearEquiv x)) ∈
          hodge p q) ∧
      (∀ (p q r s : ℕ) (a : Cohomology ℚ T (p + q)) (b : Cohomology ℚ T (r + s)),
        (1 : ℂ) ⊗ₜ[ℚ] (DirectSum.of (fun n => (Cohomology ℚ T n : Type)) (p + q) a) ∈
          (canonicalRationalHodgeStructure X.over).piece ((p : ℤ), (q : ℤ)) →
        (1 : ℂ) ⊗ₜ[ℚ] (DirectSum.of (fun n => (Cohomology ℚ T n : Type)) (r + s) b) ∈
          (canonicalRationalHodgeStructure X.over).piece ((r : ℤ), (s : ℤ)) →
        φ ((p + q) + (r + s))
            ((1 : ℂ) ⊗ₜ[ℚ] ((cochainModelComparison ℚ T ((p + q) + (r + s))).toLinearEquiv
              (rationalCohomologyCupOnHC T (p + q) (r + s) a b))) ∈
            ((Nat.add_add_add_comm p q r s).symm ▸ hodge (p + r) (q + s))) ∧
      (∀ (n m : ℕ) (a : (HQ n : Type)) (b : (HQ m : Type)),
        φ (n + m)
            ((1 : ℂ) ⊗ₜ[ℚ] (T.singularCup ℚ
              (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).inv
              (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).hom
              n m (n + m) rfl a b)) =
          T.singularCup ℂ
            (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℂ ℂ)).inv
            (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℂ ℂ)).hom
            n m (n + m) rfl
            (φ n ((1 : ℂ) ⊗ₜ[ℚ] a)) (φ m ((1 : ℂ) ⊗ₜ[ℚ] b))) ∧
      (∀ (p q : ℕ) (x : ℂ ⊗[ℚ] (HQ (p + q) : Type)),
        embC (p + q) x ∈ transpPiece ((p : ℤ), (q : ℤ)) →
        φ (p + q) x ∈ hodge p q) ∧
      (∀ (p q r s : ℕ) (x : ℂ ⊗[ℚ] (HQ (p + q) : Type)) (y : ℂ ⊗[ℚ] (HQ (r + s) : Type)),
        embC (p + q) x ∈ transpPiece ((p : ℤ), (q : ℤ)) →
        embC (r + s) y ∈ transpPiece ((r : ℤ), (s : ℤ)) →
        embC ((p + q) + (r + s))
            ((φ ((p + q) + (r + s))).symm
              (T.singularCup ℂ
                (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℂ ℂ)).inv
                (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℂ ℂ)).hom
                (p + q) (r + s) ((p + q) + (r + s)) rfl
                (φ (p + q) x) (φ (r + s) y))) ∈
              transpPiece ((p + r : ℤ), (q + s : ℤ)) ∧
        T.singularCup ℂ
            (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℂ ℂ)).inv
            (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℂ ℂ)).hom
            (p + q) (r + s) ((p + q) + (r + s)) rfl
            (φ (p + q) x) (φ (r + s) y) ∈
            ((Nat.add_add_add_comm p q r s).symm ▸ hodge (p + r) (q + s))) := by
  intro T BQ BC HQ HC hodge RQ j Hhc HQtype comp compC transpPiece embC
  -- ULift models and the coefficient-change equivalence in ULift models.
  let HQULift : ℕ → Type :=
    fun n => ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
      (ModuleCat.of ℚ (ULift.{0} ℚ)) n).obj (Opposite.op T) : Type)
  let HCULift : ℕ → Type :=
    fun n => ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj (Opposite.op T) : Type)
  have hfinite : ∀ n : ℕ,
      FiniteDimensional ℚ
        ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
          (ModuleCat.of ℚ (ULift.{0} ℚ))).obj T).homology n) :=
    fun n => finiteDimensional_singularHomology_of_compactManifold
      (𝓘(ℝ, Fin d → ℂ)) n (ComplexPoint X.over)
  have hex : ∀ n : ℕ, ∃ e : (ℂ ⊗[ℚ] HQULift n) ≃ₗ[ℂ] HCULift n,
      ∀ (z : ℂ) (y : HQULift n),
        e (z ⊗ₜ[ℚ] y) =
          z • (((singularCoefficientChange (algebraMap ℚ ℂ) T).1.2 n).hom y) := by
    intro n
    obtain ⟨⟨e, he⟩, -, -⟩ :=
      finiteComparison_rationalToComplexCoefficients (ComplexPoint X.over) hfinite n
    refine ⟨e, fun z y => ?_⟩
    have h := LinearMap.congr_fun he (z ⊗ₜ[ℚ] y)
    have htmul : ((((rationalToComplexBettiCoefficients (TopCat.of (ComplexPoint X.over))).1.2.1 n).hom.liftBaseChange ℂ) (z ⊗ₜ[ℚ] y)) =
        z • (((rationalToComplexBettiCoefficients (TopCat.of (ComplexPoint X.over))).1.2.1 n).hom y) :=
      LinearMap.liftBaseChange_tmul ℂ _ z y
    exact h.trans htmul
  choose eBeta heBeta using hex
  let eQ : ∀ n : ℕ, (HQ n : Type) ≃ₗ[ℚ] HQULift n := fun n =>
    (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).mapIso
      (singularCochainULiftIso ℚ T).1).symm).toLinearEquiv
  let eCmap : ∀ n : ℕ, HCULift n ≃ₗ[ℂ] (HC n : Type) := fun n =>
    (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) n).mapIso
      (singularCochainULiftIso ℂ T).1)).toLinearEquiv
  let φ : ∀ n : ℕ, (ℂ ⊗[ℚ] (HQ n : Type)) ≃ₗ[ℂ] (HC n : Type) := fun n =>
    ((eQ n).baseChange ℚ ℂ _ _).trans ((eBeta n).trans (eCmap n))
  have hφ_tmul : ∀ (n : ℕ) (z : ℂ) (x : (HQ n : Type)),
      φ n (z ⊗ₜ[ℚ] x) = z • ((j n).hom x : (HC n : Type)) := by
    intro n z x
    have h1 : eCmap n (((singularCoefficientChange (algebraMap ℚ ℂ) T).1.2 n).hom (eQ n x)) =
        ((j n).hom x : (HC n : Type)) := rfl
    have step1 : φ n (z ⊗ₜ[ℚ] x) =
        eCmap n (z • (((singularCoefficientChange (algebraMap ℚ ℂ) T).1.2 n).hom (eQ n x))) := by
      rw [show φ n (z ⊗ₜ[ℚ] x) = eCmap n (eBeta n (z ⊗ₜ[ℚ] (eQ n x))) from rfl, heBeta]
    exact step1.trans ((map_smul (eCmap n) z _).trans
      (congrArg (fun w : (HC n : Type) => z • w) h1))
  have hjcup : ∀ (n m : ℕ) (a : (HQ n : Type)) (b : (HQ m : Type)),
      ((j (n + m)).hom (T.singularCup ℚ
        (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).inv
        (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).hom
        n m (n + m) rfl a b) : (HC (n + m) : Type)) =
      T.singularCup ℂ
        (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℂ ℂ)).inv
        (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℂ ℂ)).hom
        n m (n + m) rfl (((j n).hom a : (HC n : Type))) (((j m).hom b : (HC m : Type))) := by
    intro n m a b
    exact singularCoefficientChange_cup T (algebraMap ℚ ℂ) n m a b
  have hcup4 : ∀ (n m : ℕ) (a : (HQ n : Type)) (b : (HQ m : Type)),
      φ (n + m)
          ((1 : ℂ) ⊗ₜ[ℚ] (T.singularCup ℚ
            (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).inv
            (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).hom
            n m (n + m) rfl a b)) =
        T.singularCup ℂ
          (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℂ ℂ)).inv
          (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℂ ℂ)).hom
          n m (n + m) rfl
          (φ n ((1 : ℂ) ⊗ₜ[ℚ] a)) (φ m ((1 : ℂ) ⊗ₜ[ℚ] b)) := by
    intro n m a b
    have ha1 : ((j n).hom a : (HC n : Type)) = φ n ((1 : ℂ) ⊗ₜ[ℚ] a) :=
      (one_smul ℂ _).symm.trans (hφ_tmul n 1 a).symm
    have hb1 : ((j m).hom b : (HC m : Type)) = φ m ((1 : ℂ) ⊗ₜ[ℚ] b) :=
      (one_smul ℂ _).symm.trans (hφ_tmul m 1 b).symm
    exact (hφ_tmul (n + m) 1 _).trans
      ((congrArg (fun w : (HC (n + m) : Type) => (1 : ℂ) • w) (hjcup n m a b)).trans
        ((one_smul ℂ _).trans (congrArg₂
          (fun u v => T.singularCup ℂ
            (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℂ ℂ)).inv
            (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℂ ℂ)).hom
            n m (n + m) rfl u v) ha1 hb1)))
  -- Transport of submodule membership along a degree equality.
  have htrans : ∀ {m n : ℕ} (h : m = n) (S : Submodule ℂ (HC n : Type)) (x : (HC m : Type)),
      x ∈ (h.symm ▸ S) ↔ h ▸ x ∈ S := by
    intro m n h S x
    subst h
    exact Iff.rfl
  have hcongr : ∀ (m : ℕ) (y : (Cohomology ℚ T m : Type)),
      comp (DirectSum.of (fun k : ℕ => (Cohomology ℚ T k : Type)) m y) =
        DirectSum.of HQtype m ((cochainModelComparison ℚ T m).toLinearEquiv y) := by
    intro m y
    show DirectSum.congrLinearEquiv (fun n => (cochainModelComparison ℚ T n).toLinearEquiv)
        (DirectSum.of (fun k : ℕ => (Cohomology ℚ T k : Type)) m y) = _
    rw [DirectSum.coe_congrLinearEquiv]
    exact DirectSum.lmap_of _ _ _
  -- The singular-to-de Rham comparison on a coefficient-changed rational class.
  have hSingJ : ∀ (n : ℕ) (x : (HQ n : Type)),
      singularToDeRhamComparison X.over n ((j n).hom x) =
        (letI : ∀ U : TopologicalSpace.Opens (ComplexPoint X.over), ParacompactSpace U :=
          fun U => AlgebraicGeometry.ComplexPoint.openParacompactSpace X.over U
        AlgebraicGeometry.ComplexPoint.fieldToDeRhamCohomologyLinear ℚ X.over n
          ((AlgebraicGeometry.ComplexPoint.rationalCohomologyLinearEquivSingularCohomology
            X.over n).symm
            ((cochainModelComparison ℚ T n).toLinearEquiv.symm x))) :=
    by
    intro n x
    letI : ∀ U : TopologicalSpace.Opens (ComplexPoint X.over), ParacompactSpace U :=
      fun U => AlgebraicGeometry.ComplexPoint.openParacompactSpace X.over U
    haveI hlft : LocallyOfFiniteType X.over.hom := by
      first
        | infer_instance
        | exact (inferInstance : IsSmooth X.over.hom).toLocallyOfFiniteType
        | exact inferInstanceAs (LocallyOfFinitePresentation X.over.hom) |>.toLocallyOfFiniteType
    haveI : LocallyOfFiniteType (X.over.left ↘ Spec (CommRingCat.of ℂ)) := hlft
    haveI : IsLocallyNoetherian X.over.left :=
      LocallyOfFiniteType.isLocallyNoetherian X.over.hom
    haveI : SecondCountableTopology (ComplexPoint X.over) :=
      AlgebraicGeometry.ComplexPoint.secondCountableTopology X.over
    have h := rationalCohomology_to_deRham_comparison (N := d) X.over n x
    rw [rationalToComplexCohomology_apply] at h
    first
      | (set_option maxRecDepth 16384 in exact h.symm)
      | (set_option maxRecDepth 16384 in
          convert h.symm using 1)
      | (rw [LinearEquiv.trans_symm] at h
         set_option maxRecDepth 16384 in exact h.symm)
  -- Key identity: total Betti-to-de Rham on the embedded tensor is the degreewise
  -- singular-to-de Rham of `φ`.
  have hkey : ∀ (n : ℕ) (t : ℂ ⊗[ℚ] (HQ n : Type)),
      TwistInvariance.totalBettiToDeRham X.over (compC.symm (embC n t)) =
        DirectSum.lof ℂ ℕ
          (fun k : ℕ => AlgebraicGeometry.ComplexPoint.DeRhamHypercohomology X.over (k : ℤ)) n
          (singularToDeRhamComparison X.over n (φ n t)) := by
    intro n t
    induction t using TensorProduct.inductionOn with
    | tmul z x =>
      have hemb : embC n (z ⊗ₜ[ℚ] x) =
          z ⊗ₜ[ℚ] DirectSum.lof ℚ ℕ HQtype n x := by
        simp [embC]
      have hcomp0 : comp.symm (DirectSum.of HQtype n x) =
          DirectSum.of (fun k : ℕ => (Cohomology ℚ T k : Type)) n
            ((cochainModelComparison ℚ T n).toLinearEquiv.symm x) :=
        (LinearEquiv.symm_apply_eq comp).mpr
          ((hcongr n _).trans (congrArg (DirectSum.of HQtype n)
            (LinearEquiv.apply_symm_apply _ _))).symm
      have hcomp : compC.symm (z ⊗ₜ[ℚ] DirectSum.lof ℚ ℕ HQtype n x) =
          z ⊗ₜ[ℚ] DirectSum.lof ℚ ℕ (fun k : ℕ => (Cohomology ℚ T k : Type)) n
            ((cochainModelComparison ℚ T n).toLinearEquiv.symm x) := by
        simp only [compC, ← LinearEquiv.baseChange_symm, LinearEquiv.baseChange_tmul]
        rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of, hcomp0]
      rw [hemb, hcomp]
      erw [TwistInvariance.totalBettiToDeRham_tmul_lof, hφ_tmul,
        show singularToDeRhamComparison X.over n (z • ((j n).hom x : (HC n : Type))) =
          z • singularToDeRhamComparison X.over n ((j n).hom x : (HC n : Type)) from
          map_smul _ _ _, hSingJ n x]
    | add a b ha hb =>
      calc TwistInvariance.totalBettiToDeRham X.over (compC.symm (embC n (a + b)))
          = TwistInvariance.totalBettiToDeRham X.over (compC.symm (embC n a)) +
              TwistInvariance.totalBettiToDeRham X.over (compC.symm (embC n b)) := by
            simp only [embC, map_add]
        _ = DirectSum.lof ℂ ℕ
              (fun k : ℕ => AlgebraicGeometry.ComplexPoint.DeRhamHypercohomology X.over (k : ℤ)) n
              (singularToDeRhamComparison X.over n (φ n a)) +
            DirectSum.lof ℂ ℕ
              (fun k : ℕ => AlgebraicGeometry.ComplexPoint.DeRhamHypercohomology X.over (k : ℤ)) n
              (singularToDeRhamComparison X.over n (φ n b)) := by rw [ha, hb]
        _ = DirectSum.lof ℂ ℕ
              (fun k : ℕ => AlgebraicGeometry.ComplexPoint.DeRhamHypercohomology X.over (k : ℤ)) n
              (singularToDeRhamComparison X.over n (φ n (a + b))) := by
            rw [show φ n (a + b) = φ n a + φ n b from map_add _ _ _,
              show singularToDeRhamComparison X.over n (φ n a + φ n b) =
                singularToDeRhamComparison X.over n (φ n a) +
                  singularToDeRhamComparison X.over n (φ n b) from map_add _ _ _, map_add]
  -- The transported piece iff, for an arbitrary degree equality.
  have hiff : ∀ (n p q : ℕ) (hn : n = p + q) (t : ℂ ⊗[ℚ] (HQ n : Type)),
      embC n t ∈ transpPiece ((p : ℤ), (q : ℤ)) ↔
        φ n t ∈ (hn.symm ▸ hodge p q) := by
    intro n p q hn t
    subst hn
    show embC (p + q) t ∈ transpPiece ((p : ℤ), (q : ℤ)) ↔ φ (p + q) t ∈ hodge p q
    have hpiece : (canonicalRationalHodgeStructure X.over).piece ((p : ℤ), (q : ℤ)) =
        ((AlgebraicGeometry.ComplexPoint.hodgePiece X.over (p : ℤ) (q : ℤ)
          (((p + q : ℕ)) : ℤ)).map
          (DirectSum.lof ℂ ℕ
            (fun k : ℕ => AlgebraicGeometry.ComplexPoint.DeRhamHypercohomology X.over (k : ℤ))
            (p + q))).comap (TwistInvariance.totalBettiToDeRham X.over) :=
      canonicalRationalHodgeStructure_piece_nat X.over p q
    have hmap := singularToDeRhamComparison_hodgePiece d X.over p q
    constructor
    · intro ht
      have ht1 : compC.symm (embC (p + q) t) ∈
          (canonicalRationalHodgeStructure X.over).piece ((p : ℤ), (q : ℤ)) :=
        (Submodule.mem_map_equiv _).mp ht
      rw [hpiece] at ht1
      have ht2 : TwistInvariance.totalBettiToDeRham X.over (compC.symm (embC (p + q) t)) ∈
          (AlgebraicGeometry.ComplexPoint.hodgePiece X.over (p : ℤ) (q : ℤ)
            (((p + q : ℕ)) : ℤ)).map
            (DirectSum.lof ℂ ℕ
              (fun k : ℕ => AlgebraicGeometry.ComplexPoint.DeRhamHypercohomology X.over (k : ℤ))
              (p + q)) := ht1
      rw [hkey] at ht2
      rw [Submodule.mem_map] at ht2
      obtain ⟨y, hy, hyx⟩ := ht2
      have ht3 : singularToDeRhamComparison X.over (p + q) (φ (p + q) t) ∈
          AlgebraicGeometry.ComplexPoint.hodgePiece X.over (p : ℤ) (q : ℤ)
            (((p + q : ℕ)) : ℤ) := by
        have hcomp : y = singularToDeRhamComparison X.over (p + q) (φ (p + q) t) :=
          DirectSum.of_injective (p + q) hyx
        rwa [hcomp] at hy
      rw [← hmap] at ht3
      have h := (Submodule.mem_map_equiv _).mp ht3
      exact (LinearEquiv.symm_apply_apply (singularToDeRhamComparison X.over (p + q))
        ((φ (p + q)) t)) ▸ h
    · intro hφ
      have ht3 : singularToDeRhamComparison X.over (p + q) (φ (p + q) t) ∈
          AlgebraicGeometry.ComplexPoint.hodgePiece X.over (p : ℤ) (q : ℤ)
            (((p + q : ℕ)) : ℤ) := by
        rw [← hmap]
        exact Submodule.mem_map.mpr ⟨φ (p + q) t, hφ, rfl⟩
      have ht2 : TwistInvariance.totalBettiToDeRham X.over (compC.symm (embC (p + q) t)) ∈
          (AlgebraicGeometry.ComplexPoint.hodgePiece X.over (p : ℤ) (q : ℤ)
            (((p + q : ℕ)) : ℤ)).map
            (DirectSum.lof ℂ ℕ
              (fun k : ℕ => AlgebraicGeometry.ComplexPoint.DeRhamHypercohomology X.over (k : ℤ))
              (p + q)) := by
        rw [hkey]
        exact Submodule.mem_map.mpr
          ⟨singularToDeRhamComparison X.over (p + q) (φ (p + q) t), ht3, rfl⟩
      have ht1 : compC.symm (embC (p + q) t) ∈
          (canonicalRationalHodgeStructure X.over).piece ((p : ℤ), (q : ℤ)) := by
        rw [hpiece]
        exact ht2
      exact (Submodule.mem_map_equiv _).mpr ht1
  have h2 : ∀ (p q : ℕ) (x : Cohomology ℚ T (p + q)),
      (1 : ℂ) ⊗ₜ[ℚ] (DirectSum.of (fun n => (Cohomology ℚ T n : Type)) (p + q) x) ∈
        (canonicalRationalHodgeStructure X.over).piece ((p : ℤ), (q : ℤ)) →
      φ (p + q) ((1 : ℂ) ⊗ₜ[ℚ] ((cochainModelComparison ℚ T (p + q)).toLinearEquiv x)) ∈
        hodge p q := by
    intro p q x hx
    refine (hiff (p + q) p q rfl
      ((1 : ℂ) ⊗ₜ[ℚ] ((cochainModelComparison ℚ T (p + q)).toLinearEquiv x))).mp ?_
    have hemb : embC (p + q)
        ((1 : ℂ) ⊗ₜ[ℚ] ((cochainModelComparison ℚ T (p + q)).toLinearEquiv x)) =
        compC ((1 : ℂ) ⊗ₜ[ℚ]
          DirectSum.of (fun n => (Cohomology ℚ T n : Type)) (p + q) x) := by
      have h1 : embC (p + q)
          ((1 : ℂ) ⊗ₜ[ℚ] ((cochainModelComparison ℚ T (p + q)).toLinearEquiv x)) =
          (1 : ℂ) ⊗ₜ[ℚ] DirectSum.of HQtype (p + q)
            ((cochainModelComparison ℚ T (p + q)).toLinearEquiv x) := by
        simp [embC, DirectSum.lof_eq_of]
      have h2 : compC ((1 : ℂ) ⊗ₜ[ℚ]
            DirectSum.of (fun n => (Cohomology ℚ T n : Type)) (p + q) x) =
          (1 : ℂ) ⊗ₜ[ℚ] DirectSum.of HQtype (p + q)
            ((cochainModelComparison ℚ T (p + q)).toLinearEquiv x) := by
        simp only [compC, LinearEquiv.baseChange_tmul]
        rw [hcongr]
      exact h1.trans h2.symm
    rw [hemb]
    exact (Submodule.mem_map_equiv _).mpr (by simpa using hx)
  have h3 : ∀ (p q r s : ℕ) (a : Cohomology ℚ T (p + q)) (b : Cohomology ℚ T (r + s)),
      (1 : ℂ) ⊗ₜ[ℚ] (DirectSum.of (fun n => (Cohomology ℚ T n : Type)) (p + q) a) ∈
        (canonicalRationalHodgeStructure X.over).piece ((p : ℤ), (q : ℤ)) →
      (1 : ℂ) ⊗ₜ[ℚ] (DirectSum.of (fun n => (Cohomology ℚ T n : Type)) (r + s) b) ∈
        (canonicalRationalHodgeStructure X.over).piece ((r : ℤ), (s : ℤ)) →
      φ ((p + q) + (r + s))
          ((1 : ℂ) ⊗ₜ[ℚ] ((cochainModelComparison ℚ T ((p + q) + (r + s))).toLinearEquiv
            (rationalCohomologyCupOnHC T (p + q) (r + s) a b))) ∈
          ((Nat.add_add_add_comm p q r s).symm ▸ hodge (p + r) (q + s)) := by
    intro p q r s a b ha hb
    have hcupmem : (Nat.add_add_add_comm p q r s) ▸
        (T.singularCup ℂ
          (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℂ ℂ)).inv
          (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℂ ℂ)).hom
          (p + q) (r + s) ((p + q) + (r + s)) rfl
          (φ (p + q) ((1 : ℂ) ⊗ₜ[ℚ] ((cochainModelComparison ℚ T (p + q)).toLinearEquiv a)))
          (φ (r + s) ((1 : ℂ) ⊗ₜ[ℚ] ((cochainModelComparison ℚ T (r + s)).toLinearEquiv b)))) ∈
        hodge (p + r) (q + s) :=
      cup_mem_deRhamHodge (ComplexPoint X.over) p q r s _ (h2 p q a ha) _ (h2 r s b hb)
    have hHC : (cochainModelComparison ℚ T ((p + q) + (r + s))).toLinearEquiv
        (rationalCohomologyCupOnHC T (p + q) (r + s) a b) =
        T.singularCup ℚ
          (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).inv
          (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).hom
          (p + q) (r + s) ((p + q) + (r + s)) rfl
          ((cochainModelComparison ℚ T (p + q)).toLinearEquiv a)
          ((cochainModelComparison ℚ T (r + s)).toLinearEquiv b) :=
      rationalCohomologyTauCetiEquiv_cup T (p + q) (r + s) a b
    rw [hHC, hcup4]
    exact (htrans (Nat.add_add_add_comm p q r s) (hodge (p + r) (q + s)) _).mpr hcupmem
  have h5 : ∀ (p q : ℕ) (x : ℂ ⊗[ℚ] (HQ (p + q) : Type)),
      embC (p + q) x ∈ transpPiece ((p : ℤ), (q : ℤ)) →
      φ (p + q) x ∈ hodge p q := by
    intro p q x hx
    exact (hiff (p + q) p q rfl x).mp hx
  have h6 : ∀ (p q r s : ℕ) (x : ℂ ⊗[ℚ] (HQ (p + q) : Type)) (y : ℂ ⊗[ℚ] (HQ (r + s) : Type)),
      embC (p + q) x ∈ transpPiece ((p : ℤ), (q : ℤ)) →
      embC (r + s) y ∈ transpPiece ((r : ℤ), (s : ℤ)) →
      embC ((p + q) + (r + s))
          ((φ ((p + q) + (r + s))).symm
            (T.singularCup ℂ
              (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℂ ℂ)).inv
              (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℂ ℂ)).hom
              (p + q) (r + s) ((p + q) + (r + s)) rfl
              (φ (p + q) x) (φ (r + s) y))) ∈
            transpPiece ((p + r : ℤ), (q + s : ℤ)) ∧
      T.singularCup ℂ
          (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℂ ℂ)).inv
          (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℂ ℂ)).hom
          (p + q) (r + s) ((p + q) + (r + s)) rfl
          (φ (p + q) x) (φ (r + s) y) ∈
          ((Nat.add_add_add_comm p q r s).symm ▸ hodge (p + r) (q + s)) := by
    intro p q r s x y hx hy
    have hx' := h5 p q x hx
    have hy' := h5 r s y hy
    have hcupmem : (Nat.add_add_add_comm p q r s) ▸
        (T.singularCup ℂ
          (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℂ ℂ)).inv
          (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℂ ℂ)).hom
          (p + q) (r + s) ((p + q) + (r + s)) rfl
          (φ (p + q) x) (φ (r + s) y)) ∈ hodge (p + r) (q + s) :=
      cup_mem_deRhamHodge (ComplexPoint X.over) p q r s _ hx' _ hy'
    have hcupmem' : (T.singularCup ℂ
          (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℂ ℂ)).inv
          (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℂ ℂ)).hom
          (p + q) (r + s) ((p + q) + (r + s)) rfl
          (φ (p + q) x) (φ (r + s) y)) ∈
        ((Nat.add_add_add_comm p q r s).symm ▸ hodge (p + r) (q + s)) :=
      (htrans (Nat.add_add_add_comm p q r s) (hodge (p + r) (q + s)) _).mpr hcupmem
    refine ⟨?_, hcupmem'⟩
    have hfirst : embC ((p + q) + (r + s))
        ((φ ((p + q) + (r + s))).symm
          (T.singularCup ℂ
            (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℂ ℂ)).inv
            (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℂ ℂ)).hom
            (p + q) (r + s) ((p + q) + (r + s)) rfl
            (φ (p + q) x) (φ (r + s) y))) ∈
        transpPiece (((p + r : ℕ) : ℤ), ((q + s : ℕ) : ℤ)) := by
      apply (hiff ((p + q) + (r + s)) (p + r) (q + s) (Nat.add_add_add_comm p q r s) _).mpr
      rw [LinearEquiv.apply_symm_apply]
      exact hcupmem'
    simpa only [Nat.cast_add] using hfirst
  exact ⟨φ, hφ_tmul, h2, h3, hcup4, h5, h6⟩

end HodgeAtoms
