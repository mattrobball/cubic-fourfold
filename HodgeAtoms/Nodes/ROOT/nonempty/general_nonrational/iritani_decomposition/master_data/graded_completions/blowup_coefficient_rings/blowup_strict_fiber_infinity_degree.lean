module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import Hironaka.Scheme.IdealSheaf.Order.Constructible
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_curve_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.degeneration_infinity_divisor_effective_cartier
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.blowup_infinity_divisor_eq_comap_snd
import HodgeAtoms.Nodes.change.«637e5ab88e773c5239aff8df».projective_space_to_spec_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.proper_cycle_pairing_general_image_cycle_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety.integral_connected
import TauCeti.AlgebraicGeometry.Curves.Smooth
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.EulerCharacteristic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
import TauCeti.AlgebraicGeometry.LineBundle.Degree
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import Hironaka.Algebra.Proj.BaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.abstract_lattice_and_formal_monomials
import Hironaka.AnalyticSpace.KSpace
public import Hironaka.Scheme.BlowUp.Glue.BlowUp
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.CategoryTheory.Monoidal.Ring
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import TauCeti.CategoryTheory.Discrete.Basic
public import TauCeti.CategoryTheory.EquivalenceRelation
import TauCeti.RingTheory.Nagata

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.BlowupCoefficientRings

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing (oneCyclePairing)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle (imageCycle)
open MvPolynomial (homogeneousSubmodule)

open AlgebraicGeometry.Scheme.IdealSheafData (comap_comp comap_id)

attribute [local instance] MvPolynomial.gradedAlgebra ULift.algebra'

set_option quotPrecheck false

local notation "S[" K "]" => Spec (CommRingCat.of K)
local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I

/-- A projective line section of the degeneration meets the infinity divisor once. -/
@[blueprint "blowup_strict_fiber_infinity_degree"]
theorem blowupStrictFiberInfinityDegree
    {K : Type} [Field K]
    (X : Over S[K]) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (model : Σ T : Grp (Over S[K]), ModObj T.X Pline[S[K]] :=
      standardProjectiveLineScalingAction S[K])
    (g : degenerationGeometry X I model)
    (f : (Pline[S[K]]).left ⟶ C[X,I].blowUp)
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
    degreeOnNumericalQuotient w
      (HodgeAtoms.degenerationInfinityDivisorEffectiveCartier X I model g).toInvertibleSheaf.dual δ = 1 := by
  intro hpr1 hXP1 hphi w hw hn δ
  have hSmoothTop : SmoothOfRelativeDimension 1 (ProjectiveSpace.toBase (Fin 2) S[K]) := by
    have hR : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension 1) := by
      rw [HasRingHomProperty.eq_affineLocally (P := @SmoothOfRelativeDimension 1)]
      exact affineLocally_respectsIso _
        (RingHom.locally_respectsIso RingHom.isStandardSmoothOfRelativeDimension_respectsIso)
    have := hR
    have hProj : SmoothOfRelativeDimension 1
        (AlgebraicGeometry.ProjectiveSpace.toSpec 1 (ULift ℤ)) :=
      HodgeAtoms.projectiveSpace_toSpec_smoothOfRelativeDimension 1 _
    have e : AlgebraicGeometry.Spec (CommRingCat.of (ULift ℤ)) ≅ ⊤_ Scheme :=
      (Limits.terminalIsoIsTerminal specULiftZIsTerminal).symm
    have hterm : SmoothOfRelativeDimension 1
        (Limits.terminal.from (AlgebraicGeometry.ProjectiveSpace 1 (ULift ℤ))) := by
      have heq : Limits.terminal.from (AlgebraicGeometry.ProjectiveSpace 1 (ULift ℤ)) =
          AlgebraicGeometry.ProjectiveSpace.toSpec 1 (ULift ℤ) ≫ e.hom := by
        exact Subsingleton.elim _ _
      rw [heq]
      exact (MorphismProperty.cancel_right_of_respectsIso (@SmoothOfRelativeDimension 1) _ _).mpr hProj
    show SmoothOfRelativeDimension 1
      (Limits.pullback.fst (Limits.terminal.from S[K])
        (Limits.terminal.from (AlgebraicGeometry.ProjectiveSpace 1 (ULift ℤ))))
    have := hterm
    infer_instance
  haveI : SmoothOfRelativeDimension 1 (ProjectiveSpace.toBase (Fin 2) S[K]) := hSmoothTop
  have hPline : AlgebraicGeometry.IsIntegral (Pline[S[K]]).left := by
    haveI hproj : AlgebraicGeometry.IsIntegral (AlgebraicGeometry.ProjectiveSpace 1 K) :=
      (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety.integral_connected K 1).1
    let a := Spec.map (CommRingCat.ofHom (algebraMap (ULift.{0} ℤ) K))
    let b := Proj.projToSpec (Fin 2) (ULift.{0} ℤ)
    let baseIso : pullback a b ≅
        pullback (terminal.from (Spec (CommRingCat.of K)))
          (terminal.from (Proj (homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)))) :=
      { hom := pullback.map a b _ _ (𝟙 _) (𝟙 _) (terminal.from _) (by subsingleton) (by subsingleton)
        inv := pullback.map _ _ a b (𝟙 _) (𝟙 _) (specULiftZIsTerminal.from _)
          (specULiftZIsTerminal.hom_ext _ _) (specULiftZIsTerminal.hom_ext _ _)
        hom_inv_id := by apply pullback.hom_ext <;> simp [Category.assoc, a, b]
        inv_hom_id := by apply pullback.hom_ext <;> simp [Category.assoc, a, b] }
    let projectiveIso : AlgebraicGeometry.ProjectiveSpace 1 K ≅
        _root_.ProjectiveSpace (Fin 2) (Spec (CommRingCat.of K)) :=
      AlgebraicGeometry.Proj.projBaseChangeIso (Fin 2) (ULift.{0} ℤ) K ≪≫ baseIso
    exact IsIntegral.of_isIso projectiveIso.hom
  haveI : AlgebraicGeometry.IsIntegral (Pline[S[K]]).left := hPline
  haveI : ConnectedSpace (Pline[S[K]]).left := IrreducibleSpace.connectedSpace _
  letI : (Pline[S[K]]).left.Over (Spec (.of K)) := ⟨ProjectiveSpace.toBase (Fin 2) S[K]⟩
  letI : C[X,I].blowUp.Over (Spec (.of K)) := ⟨w⟩
  haveI : SmoothOfRelativeDimension 1 ((Pline[S[K]]).left ↘ Spec (.of K)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (ProjectiveSpace.toBase (Fin 2) S[K]))
  haveI : IsProper ((Pline[S[K]]).left ↘ Spec (.of K)) :=
    inferInstanceAs (IsProper (ProjectiveSpace.toBase (Fin 2) S[K]))
  haveI : IsProper (C[X,I].blowUp ↘ Spec (.of K)) := inferInstanceAs (IsProper w)
  haveI : IsSeparated (ProjectiveSpace.toBase (Fin 2) S[K]) :=
    (inferInstance : IsProper (ProjectiveSpace.toBase (Fin 2) S[K])).1
  haveI : IsSeparated (C[X,I].blowUp ↘ Spec (.of K)) := inferInstanceAs (IsSeparated w)
  haveI := hn
  haveI := hw
  haveI : (Pline[S[K]]).left.IsCurveOver K :=
    _root_.AlgebraicGeometry.Scheme.IsCurveOver.of_smooth K (Pline[S[K]]).left
  let hI := HodgeAtoms.degenerationInfinityDivisorEffectiveCartier X I model g
  have hSec1 : (scalingActionEndpoint (B := S[K]) (1 : Fin 2)).left ≫
      ProjectiveSpace.toBase (Fin 2) S[K] = 𝟙 S[K] :=
    Over.w (scalingActionEndpoint (B := S[K]) (1 : Fin 2))
  haveI : IsClosedImmersion (scalingActionEndpoint (B := S[K]) (1 : Fin 2)).left :=
    _root_.AlgebraicGeometry.Scheme.Hom.isClosedImmersion_of_comp_eq_id _ hSec1
  have hEq' : (g.infinityComponent.left ≫ eqToHom (masterBlowup_left X I)).ker =
      ((scalingActionEndpoint (B := S[K]) (1 : Fin 2)).left.ker).comap
        (C[X,I].blowUpπ ≫ (snd X Pline[S[K]]).left) :=
    blowupInfinityDivisor_eq_comap_snd X I model g
  have hEq : ((g.infinityComponent.left ≫ eqToHom (masterBlowup_left X I)).ker).comap f =
      (scalingActionEndpoint (B := S[K]) (1 : Fin 2)).left.ker := by
    rw [hEq', ← comap_comp, h₂, comap_id]
  haveI : SmoothOfRelativeDimension 1 ((⊤ : (Pline[S[K]]).left.Opens).ι ≫
      ProjectiveSpace.toBase (Fin 2) S[K]) :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 1)
      ((⊤ : (Pline[S[K]]).left.Opens).ι ≫ ProjectiveSpace.toBase (Fin 2) S[K]))
  have hKer1 : (scalingActionEndpoint (B := S[K]) (1 : Fin 2)).left.ker.IsEffectiveCartier :=
    _root_.AlgebraicGeometry.Scheme.Hom.isEffectiveCartier_ker_of_comp_eq_id _ hSec1 ⊤ (Set.subset_univ _)
  have hI' : ((g.infinityComponent.left ≫ eqToHom (masterBlowup_left X I)).ker.comap f).IsEffectiveCartier := by
    rw [hEq]; exact hKer1
  have hg : f ≫ w = ProjectiveSpace.toBase (Fin 2) S[K] := by
    have hOw : (snd X Pline[S[K]]).left ≫ ProjectiveSpace.toBase (Fin 2) S[K] =
        (X ⊗ Pline[S[K]]).hom := Over.w (snd X Pline[S[K]])
    show f ≫ (C[X,I].blowUpπ ≫ (X ⊗ Pline[S[K]]).hom) = _
    calc f ≫ (C[X,I].blowUpπ ≫ (X ⊗ Pline[S[K]]).hom)
        = f ≫ (C[X,I].blowUpπ ≫ ((snd X Pline[S[K]]).left ≫ ProjectiveSpace.toBase (Fin 2) S[K])) := by
          rw [hOw]
      _ = (f ≫ C[X,I].blowUpπ ≫ (snd X Pline[S[K]]).left) ≫
            ProjectiveSpace.toBase (Fin 2) S[K] := rfl
      _ = ProjectiveSpace.toBase (Fin 2) S[K] := by rw [h₂]; simp
  have hg' : f ≫ (C[X,I].blowUp ↘ Spec (.of K)) = ((Pline[S[K]]).left ↘ Spec (.of K)) := hg
  have hPair : oneCyclePairing w hI.toInvertibleSheaf.dual (imageCycle f) =
      ((InvertibleSheaf.pullback f).obj hI.toInvertibleSheaf.dual).eulerDegree K :=
    properCyclePairing_generalImageCyclePairing (k := K) f hg' _
  have hgoal : degreeOnNumericalQuotient w hI.toInvertibleSheaf.dual δ =
      oneCyclePairing w hI.toInvertibleSheaf.dual (imageCycle f) := rfl
  rw [hgoal, hPair]
  calc ((InvertibleSheaf.pullback f).obj hI.toInvertibleSheaf.dual).eulerDegree K
      = LineBundleClass.eulerDegree K
          (LineBundleClass.mk ((InvertibleSheaf.pullback f).obj hI.toInvertibleSheaf.dual)) :=
        (LineBundleClass.eulerDegree_mk K _).symm
    _ = LineBundleClass.eulerDegree K
          (LineBundleClass.pullback f (LineBundleClass.mk hI.toInvertibleSheaf.dual)) := by
        rw [← LineBundleClass.pullback_mk]
    _ = LineBundleClass.eulerDegree K
          (LineBundleClass.pullback f (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹) := by
        rw [← LineBundleClass.inv_mk]
    _ = LineBundleClass.eulerDegree K
          (LineBundleClass.pullback f (LineBundleClass.mk hI.toInvertibleSheaf))⁻¹ := by
        rw [LineBundleClass.pullback_inv]
    _ = LineBundleClass.eulerDegree K (LineBundleClass.mk hI'.toInvertibleSheaf)⁻¹ := by
        rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.pullback_mk_toInvertibleSheaf hI hI']
    _ = (((g.infinityComponent.left ≫ eqToHom (masterBlowup_left X I)).ker.comap f).subschemeι ≫
          ProjectiveSpace.toBase (Fin 2) S[K]).finrank (default : Spec (.of K)) := by
        exact _root_.AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.eulerDegree_inv_mk_toInvertibleSheaf_of_smooth K _ hI' default
    _ = 1 := by
        rw [hEq]
        exact_mod_cast (congrFun (_root_.AlgebraicGeometry.Scheme.Hom.finrank_ker_comp_eq_one_of_comp_eq_id _ hSec1) (default : Spec (.of K)))

end HodgeAtoms.BlowupCoefficientRings
