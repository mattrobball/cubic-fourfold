module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import Hironaka.Scheme.IdealSheaf.Order.Constructible
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_curve_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.projective_line_closed_immersion_effective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety.smooth_projective_dimension
import Hironaka.Algebra.Proj.BaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_strict_fiber_pushforward_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_strict_fiber_infinity_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_strict_fiber_exceptional_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild4_public.projectiveSpace_fin_isIntegral
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Lie.Prod
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
import Mathlib.CategoryTheory.Groupoid.VertexGroup
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.CategoryTheory.Triangulated.Adjunction
import Mathlib.ModelTheory.Basic
import Mathlib.Topology.Category.TopCat.Monoidal
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Instances.ENat
import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
import TauCeti.CategoryTheory.Discrete.Basic
import TauCeti.Topology.Algebra.ProperAction.Basic
import TauCeti.Topology.Separation.Sigma

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.BlowupCoefficientRings

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.blowup_curve_coordinate_homomorphism
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward (properNumericalCurvePushforward)

universe v

set_option quotPrecheck false

local notation "S[" K "]" => Spec (CommRingCat.of K)
local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I

/-- The numerical class of a lifted center fiber is effective with its expected coordinates. -/
@[blueprint "blowup_strict_fiber_class"]
theorem blowupStrictFiberClass
    {K : Type} [Field K] (R : Type v) [Semiring R]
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
    (z : S[K] ⟶ I.subscheme) (f : (Pline[S[K]]).left ⟶ C[X,I].blowUp)
    (h₁ : f ≫ C[X,I].blowUpπ ≫ (fst X Pline[S[K]]).left =
        ProjectiveSpace.toBase (Fin 2) S[K] ≫ z ≫ I.subschemeι)
    (h₂ : f ≫ C[X,I].blowUpπ ≫ (snd X Pline[S[K]]).left = 𝟙 _) :
    let hpr1 : IsProper (fst X Pline[S[K]]).left := by
      change IsProper (pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S[K]))
      infer_instance
    let hXP1 : IsProper (X ⊗ Pline[S[K]]).hom := by
      rw [← Over.w (fst X Pline[S[K]])]
      infer_instance
    let hphi : IsProper C[X,I].blowUpπ := by
      let := LocallyOfFiniteType.isLocallyNoetherian (X ⊗ Pline[S[K]]).hom
      exact Scheme.IdealSheafData.blowUp.isProper_π _
    let w := C[X,I].blowUpπ ≫ (X ⊗ Pline[S[K]]).hom
    let hw : IsProper w := inferInstance
    let hn : AlgebraicGeometry.IsNoetherian (Pline[S[K]]).left :=
      Scheme.Hom.isNoetherian_of_field (ProjectiveSpace.toBase (Fin 2) S[K])
    let δ := numericalCurveClassOfMap w f
    δ ∈ effectiveNumericalCurveClasses w ∧
      (coordinatesAndCurveMonomials (K := K) R X I r hr hcodim model g).2.1 δ =
        (0, ![1, -1, 0]) := by
  intro hpr1 hXP1 hphi w hw hn δ
  letI : AlgebraicGeometry.IsIntegral (Pline[S[K]]).left :=
    HodgeAtoms.TwistInvariance.projectiveSpace_fin_isIntegral K 1
  letI := ULift.algebra'
  letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) :=
    MvPolynomial.gradedAlgebra
  let a := Spec.map (CommRingCat.ofHom (algebraMap (ULift.{0} ℤ) K))
  let b := Proj.projToSpec (Fin 2) (ULift.{0} ℤ)
  let baseIso : pullback a b ≅
      pullback (terminal.from (Spec (CommRingCat.of K)))
        (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)))) :=
    { hom := pullback.map a b _ _ (𝟙 _) (𝟙 _) (terminal.from _) (by subsingleton) (by subsingleton)
      inv := pullback.map _ _ a b (𝟙 _) (𝟙 _) (specULiftZIsTerminal.from _)
        (specULiftZIsTerminal.hom_ext _ _) (specULiftZIsTerminal.hom_ext _ _)
      hom_inv_id := by apply pullback.hom_ext <;> simp [Category.assoc, a, b]
      inv_hom_id := by apply pullback.hom_ext <;> simp [Category.assoc, a, b] }
  letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 2) K) :=
    MvPolynomial.gradedAlgebra
  let e : Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K) ≅ (Pline[S[K]]).left :=
    Proj.projBaseChangeIso (Fin 2) (ULift.{0} ℤ) K ≪≫ baseIso
  have hdimProj : topologicalKrullDim (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K)) = 1 :=
    (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety.smooth_projective_dimension K 1).2.2
  have hdimIso :
      topologicalKrullDim (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K)) =
        topologicalKrullDim (Pline[S[K]]).left := by
    have he : IsHomeomorph e.hom.base :=
      ⟨e.hom.continuous, e.hom.isOpenMap, e.hom.injective, e.hom.surjective⟩
    exact IsHomeomorph.topologicalKrullDim_eq _ he
  have hPlineDim : topologicalKrullDim (Pline[S[K]]).left = 1 := by
    rw [← hdimIso]
    exact hdimProj
  -- f sections the projection of the blowup onto the projective line, so it is a closed immersion.
  have h₂' : f ≫ (C[X,I].blowUpπ ≫ (snd X Pline[S[K]]).left) = 𝟙 _ := by
    simpa [Category.assoc] using h₂
  have hSepSnd : IsSeparated (snd X Pline[S[K]]).left := by
    change IsSeparated (pullback.snd X.hom (ProjectiveSpace.toBase (Fin 2) S[K]))
    infer_instance
  have hSepComp : IsSeparated (C[X,I].blowUpπ ≫ (snd X Pline[S[K]]).left) :=
    inferInstance
  have hClosed : IsClosedImmersion f :=
    Scheme.Hom.isClosedImmersion_of_comp_eq_id f h₂'
  -- The image of a closed immersion of the projective line is an effective curve class.
  have heff : δ ∈ effectiveNumericalCurveClasses w :=
    projectiveLineClosedImmersionEffective w (Pline[S[K]]).left hPlineDim f hClosed
  -- Coordinates are (push to X, degree on X_∞, minus degree on D̂, 0).
  have hcoord :
      (coordinatesAndCurveMonomials (K := K) R X I r hr hcodim model g).2.1 δ =
        (0, ![1, -1, 0]) := by
    have hreduce :
        (coordinatesAndCurveMonomials (K := K) R X I r hr hcodim model g).2.1 δ =
          (blowupCurveCoordinateHomomorphism (K := K) R X I r hr hcodim model g).1 δ := by
      rfl
    rw [hreduce]
    unfold blowupCurveCoordinateHomomorphism
    dsimp
    let XP1 : Over S[K] := X ⊗ Pline[S[K]]
    let pushPhi :=
      properNumericalCurvePushforward (V := C[X,I].blowUp) (W := XP1.left)
        (v := w) (w := XP1.hom) C[X,I].blowUpπ rfl
    let pushPr1 :=
      properNumericalCurvePushforward (V := XP1.left) (W := X.left)
        (v := XP1.hom) (w := X.hom) (fst X Pline[S[K]]).left
        (Over.w (fst X Pline[S[K]]))
    let hXinf := HodgeAtoms.degenerationInfinityDivisorEffectiveCartier X I model g
    change (pushPr1 (pushPhi δ),
        ![(degreeOnNumericalQuotient w hXinf.toInvertibleSheaf.dual) δ,
          -(degreeOnNumericalQuotient w g.deformationCartier.toInvertibleSheaf.dual) δ,
          0]) =
      (0, ![1, -1, 0])
    -- The strict fiber contracts to the point z in X.
    have hpush : pushPr1 (pushPhi δ) = 0 :=
      blowupStrictFiberPushforwardZero X I z f h₁
    -- It meets the infinity slice once and the exceptional divisor once.
    have hinf :
        degreeOnNumericalQuotient w hXinf.toInvertibleSheaf.dual δ = 1 :=
      blowupStrictFiberInfinityDegree X I model g f h₂
    have hExc :
        degreeOnNumericalQuotient w g.deformationCartier.toInvertibleSheaf.dual δ = 1 :=
      blowupStrictFiberExceptionalDegree X I model g z f h₁ h₂
    refine Prod.ext hpush ?_
    ext i
    fin_cases i
    · simpa using hinf
    · simp [hExc]
    · rfl
  exact ⟨heff, hcoord⟩

end HodgeAtoms.BlowupCoefficientRings
