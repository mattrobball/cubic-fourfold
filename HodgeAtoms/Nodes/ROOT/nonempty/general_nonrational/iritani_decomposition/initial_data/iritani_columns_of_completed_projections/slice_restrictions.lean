module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.kirwanMapX
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.normalized_fourier_columns
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projection_formula
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series.api
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation.api
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.iritani_columns_of_completed_projections.kirwan_kernel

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

/-- Trivial-action polynomial identification on `Z` together with the ambient and exceptional
Kirwan and center-restriction identities for `actualSliceFamily`. -/
theorem iritaniColumns_slice_restrictions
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
    (hUnitZ : ∃ i, bZ 0 i = (TopCat.of (ComplexPoint Z[X.over,I])).singularCohomologyZeroOne (k := ℂ)) :
    letI : ModObj (Torus).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : ConnectedSpace X.over.left := inferInstance
    letI : Smooth X.over.hom := X.smooth
    letI : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
    let HZ := OrdinaryCohomologyRing (ComplexPoint Z[X.over,I]) ℂ
    ∃ eZ : Polynomial HZ ≃+* BorelCohomologyRing (ComplexPoint Z[X.over,I]) ℂ,
      eZ Polynomial.X = borelLambda (ComplexPoint Z[X.over,I]) ℂ ∧
      (∀ a, eZ (Polynomial.C a) = ordinaryToBorelCohomology (ComplexPoint Z[X.over,I]) (fun _ _ => rfl) a) ∧
      (∀ i : Σ d, ιX d,
        (DirectSum.toModule ℂ ℕ _ fun d => (DirectSum.lof ℂ ℕ _ d).comp (kirwanMapX g d).hom)
          (DirectSum.of _ i.1 ((actualSliceFamily X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension g h bX bZ
            (hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _))
            (hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _))).1 i.1 i.2)) =
          DirectSum.of _ i.1 (bX i.1 i.2) ∧
        (masterBorelRestriction (R := ℂ) X.over I g
          (DirectSum.of _ i.1 ((actualSliceFamily X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension g h bX bZ
            (hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _))
            (hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _))).1 i.1 i.2))).2.1 =
          eZ (Polynomial.C (ordinaryCohomologyPullback ℂ
            (Point.continuousMap (Over.homMk I.subschemeι rfl : Z[X.over,I] ⟶ X.over))
            (DirectSum.of _ i.1 (bX i.1 i.2))))) ∧
      (∀ i : Σ d, Fin (r - 1) × ιZ d,
        (DirectSum.toModule ℂ ℕ _ fun d => (DirectSum.lof ℂ ℕ _ d).comp (kirwanMapX g d).hom)
          (DirectSum.of _ (2 * i.2.1.val + i.1 + 2) ((actualSliceFamily X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension g h bX bZ
            (hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _))
            (hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _))).2.1 i.1 i.2.1 i.2.2)) = 0 ∧
        (masterBorelRestriction (R := ℂ) X.over I g
          (DirectSum.of _ (2 * i.2.1.val + i.1 + 2) ((actualSliceFamily X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension g h bX bZ
            (hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _))
            (hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _))).2.1 i.1 i.2.1 i.2.2))).2.1 =
          eZ (((-1 : ℂ) ^ i.2.1.val) •
            (Polynomial.C (DirectSum.of (fun d => (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) d : Type)) i.1 (bZ i.1 i.2.2)) *
              Polynomial.X ^ (i.2.1.val + 1)))) := by
  classical
  dsimp only
  let : ModObj (Torus).X W[X.over,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  have : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  have : ConnectedSpace X.over.left := inferInstance
  have : ConnectedSpace I.subscheme := inferInstance
  have : Smooth X.over.hom := X.smooth
  have : IsProjective X.over.hom := X.projective
  let : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  let : ContinuousSMul ℂˣ (ComplexPoint X.over) := trivialTorusAction_continuousSMul (ComplexPoint X.over)
  let : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Bl[X.over,I])
  let : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
  obtain ⟨eZ, heZC, heZX⟩ := borelTrivialActionPolynomial (ComplexPoint Z[X.over,I]) (fun _ _ => rfl)
  have hBase := baseKirwanImages X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension g h bX bZ
    (hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _))
    (hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _))
  have hFix := fixedPointRestrictions X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension g h bX bZ
    (hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _))
    (hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _))
  refine ⟨eZ, heZX, heZC, ?_, ?_⟩
  · intro i
    constructor
    · change DirectSum.toModule ℂ ℕ _ (fun d => (DirectSum.lof ℂ ℕ _ d).comp (kirwanMapX g d).hom)
          (DirectSum.lof ℂ ℕ _ i.1 _) = _
      rw [DirectSum.toModule_lof]
      exact congrArg (DirectSum.of _ i.1) (hBase.1 i.1 i.2)
    · rw [heZC]
      have hres := congrArg (fun x => x.2.1) (masterBorelRestriction_apply (R := ℂ) X.over I g
        (DirectSum.of _ i.1 ((actualSliceFamily X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension g h bX bZ
          (hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _))
          (hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _))).1 i.1 i.2)))
      dsimp only at hres ⊢
      rw [hres]
      have hpb := borelCohomologyRingPullback_apply_of (R := ℂ) (Point.continuousMap g.centerComponent)
        (masterFixedInclusion_equivariant g Limits.coprod.inr (iF := g.centerComponent) (by simp))
        i.1 ((actualSliceFamily X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension g h bX bZ
          (hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _))
          (hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _))).1 i.1 i.2)
      rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of] at hpb
      rw [hpb]
      have hpull : ordinaryCohomologyPullback ℂ (Point.continuousMap (Over.homMk I.subschemeι rfl : Z[X.over,I] ⟶ X.over))
          (DirectSum.of _ i.1 (bX i.1 i.2)) =
          DirectSum.of _ i.1 ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap (Over.homMk I.subschemeι rfl : Z[X.over,I] ⟶ X.over))) i.1).hom (bX i.1 i.2)) := by
        ext q
        have hap := HodgeAtoms.Stack.ordinaryCohomologyPullback_apply ℂ
          (TopCat.ofHom (Point.continuousMap (Over.homMk I.subschemeι rfl : Z[X.over,I] ⟶ X.over)))
          (DirectSum.of _ i.1 (bX i.1 i.2)) q
        refine hap.trans ?_
        by_cases hq : q = i.1
        · subst hq; simp
        · simp [DirectSum.of_eq_of_ne _ _ _ hq]
      rw [hpull]
      have ho := ordinaryToBorelCohomology_apply_of (ComplexPoint Z[X.over,I]) (fun _ _ => rfl) i.1
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap (Over.homMk I.subschemeι rfl : Z[X.over,I] ⟶ X.over))) i.1).hom (bX i.1 i.2))
      refine (congrArg (DirectSum.of _ i.1) (hFix.1 i.1 i.2)).trans ho.symm
  · intro i
    constructor
    · change DirectSum.toModule ℂ ℕ _ (fun d => (DirectSum.lof ℂ ℕ _ d).comp (kirwanMapX g d).hom)
          (DirectSum.lof ℂ ℕ _ (2 * i.2.1.val + i.1 + 2) _) = 0
      rw [DirectSum.toModule_lof]
      dsimp only [LinearMap.comp_apply, DirectSum.lof_eq_of]
      rw [hBase.2 i.1 i.2.1 i.2.2, map_zero]
    · have hres := congrArg (fun x => x.2.1) (masterBorelRestriction_apply (R := ℂ) X.over I g
        (DirectSum.of _ (2 * i.2.1.val + i.1 + 2) ((actualSliceFamily X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension g h bX bZ
          (hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _))
          (hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _))).2.1 i.1 i.2.1 i.2.2)))
      dsimp only at hres ⊢
      rw [hres]
      have hpb := borelCohomologyRingPullback_apply_of (R := ℂ) (Point.continuousMap g.centerComponent)
        (masterFixedInclusion_equivariant g Limits.coprod.inr (iF := g.centerComponent) (by simp))
        (2 * i.2.1.val + i.1 + 2)
        ((actualSliceFamily X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension g h bX bZ
          (hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _))
          (hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _))).2.1 i.1 i.2.1 i.2.2)
      rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of] at hpb
      rw [hpb]
      have hfix := hFix.2 i.1 i.2.1 i.2.2
      dsimp only at hfix
      refine (congrArg (DirectSum.of (fun d => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Z[X.over,I]) d : Type))
        (2 * i.2.1.val + i.1 + 2)) hfix).trans ?_
      have hcore := (borelLambda_pow_mul_ordinary (ComplexPoint Z[X.over,I]) (fun _ _ => rfl)
        i.1 (i.2.1.val + 1) (2 * i.2.1.val + i.1 + 2) (by omega) (bZ i.1 i.2.2)).symm
      rw [← heZC, ← heZX, ← map_pow, ← map_mul] at hcore
      rcases Nat.even_or_odd i.2.1.val with heven | hodd
      · rw [heven.neg_one_pow, one_smul, one_smul]
        exact hcore
      · rw [hodd.neg_one_pow, neg_one_smul, neg_one_smul, map_neg]
        exact (map_neg (DirectSum.of (fun d => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Z[X.over,I]) d : Type))
          (2 * i.2.1.val + i.1 + 2)) _).trans (congrArg Neg.neg hcore)

end HodgeAtoms
