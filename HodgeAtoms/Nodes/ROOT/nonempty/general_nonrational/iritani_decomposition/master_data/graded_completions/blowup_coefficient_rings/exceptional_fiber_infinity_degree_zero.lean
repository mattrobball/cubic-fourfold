module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import Hironaka.Scheme.IdealSheaf.Order.Constructible
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_curve_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.degeneration_infinity_divisor_effective_cartier
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.blowup_infinity_divisor_eq_comap_snd
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.proper_cycle_pairing_general_image_cycle_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_strict_fiber_projective_line_is_curve
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.LineBundle.Degree
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Hironaka.Scheme.BlowUp.Glue.BlowUp

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.BlowupCoefficientRings

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing (oneCyclePairing)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle (imageCycle)

set_option quotPrecheck false

local notation "S[" K "]" => Spec (CommRingCat.of K)
local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I

/-- A projective line in the degeneration blowup lying over the zero fibre meets the infinity
divisor with degree zero. -/
@[blueprint "exceptional_fiber_infinity_degree_zero"]
theorem exceptionalFiberInfinityDegreeZero
    {K : Type} [Field K]
    (X : Over S[K]) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (model : Σ T : Grp (Over S[K]), ModObj T.X Pline[S[K]] :=
      standardProjectiveLineScalingAction S[K])
    (g : degenerationGeometry X I model)
    (f : (Pline[S[K]]).left ⟶ C[X,I].blowUp)
    (hzero : f ≫ C[X,I].blowUpπ ≫ (snd X Pline[S[K]]).left =
      ProjectiveSpace.toBase (Fin 2) S[K] ≫
        (scalingActionEndpoint (B := S[K]) (0 : Fin 2)).left) :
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
      (HodgeAtoms.degenerationInfinityDivisorEffectiveCartier X I model g).toInvertibleSheaf.dual δ = 0 := by
  intro hpr1 hXP1 hphi w hw hn δ
  haveI := hn
  haveI := hw
  letI : (Pline[S[K]]).left.Over (Spec (.of K)) := ⟨ProjectiveSpace.toBase (Fin 2) S[K]⟩
  letI : C[X,I].blowUp.Over (Spec (.of K)) := ⟨w⟩
  haveI : (Pline[S[K]]).left.IsCurveOver K :=
    blowupStrictFiberProjectiveLineIsCurve (K := K)
  haveI : IsProper ((Pline[S[K]]).left ↘ Spec (.of K)) :=
    inferInstanceAs (IsProper (ProjectiveSpace.toBase (Fin 2) S[K]))
  haveI : IsProper (C[X,I].blowUp ↘ Spec (.of K)) := inferInstanceAs (IsProper w)
  let hI := HodgeAtoms.degenerationInfinityDivisorEffectiveCartier X I model g
  have hSec1 : (scalingActionEndpoint (B := S[K]) (1 : Fin 2)).left ≫
      ProjectiveSpace.toBase (Fin 2) S[K] = 𝟙 S[K] :=
    Over.w (scalingActionEndpoint (B := S[K]) (1 : Fin 2))
  haveI : IsSeparated (ProjectiveSpace.toBase (Fin 2) S[K]) :=
    (inferInstance : IsProper (ProjectiveSpace.toBase (Fin 2) S[K])).1
  haveI : IsClosedImmersion (scalingActionEndpoint (B := S[K]) (1 : Fin 2)).left :=
    _root_.AlgebraicGeometry.Scheme.Hom.isClosedImmersion_of_comp_eq_id _ hSec1
  have hEq' : (g.infinityComponent.left ≫ eqToHom (masterBlowup_left X I)).ker =
      ((scalingActionEndpoint (B := S[K]) (1 : Fin 2)).left.ker).comap
        (C[X,I].blowUpπ ≫ (snd X Pline[S[K]]).left) :=
    blowupInfinityDivisor_eq_comap_snd X I model g
  haveI : SmoothOfRelativeDimension 1 (ProjectiveSpace.toBase (Fin 2) S[K]) :=
    HodgeAtoms.projective_space_smooth_relative_dimension 1
  haveI : SmoothOfRelativeDimension 1 ((⊤ : (Pline[S[K]]).left.Opens).ι ≫
      ProjectiveSpace.toBase (Fin 2) S[K]) :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 1)
      ((⊤ : (Pline[S[K]]).left.Opens).ι ≫ ProjectiveSpace.toBase (Fin 2) S[K]))
  have hKer1 : (scalingActionEndpoint (B := S[K]) (1 : Fin 2)).left.ker.IsEffectiveCartier :=
    _root_.AlgebraicGeometry.Scheme.Hom.isEffectiveCartier_ker_of_comp_eq_id _ hSec1 ⊤ (Set.subset_univ _)
  have hI' : (((scalingActionEndpoint (B := S[K]) (1 : Fin 2)).left.ker).comap
      (C[X,I].blowUpπ ≫ (snd X Pline[S[K]]).left)).IsEffectiveCartier := by
    rw [← hEq']; exact hI
  have hSec0 : (scalingActionEndpoint (B := S[K]) (0 : Fin 2)).left ≫
      ProjectiveSpace.toBase (Fin 2) S[K] = 𝟙 S[K] :=
    Over.w (scalingActionEndpoint (B := S[K]) (0 : Fin 2))
  have hg : f ≫ w = ProjectiveSpace.toBase (Fin 2) S[K] := by
    have hOw : (snd X Pline[S[K]]).left ≫ ProjectiveSpace.toBase (Fin 2) S[K] =
        (X ⊗ Pline[S[K]]).hom := Over.w (snd X Pline[S[K]])
    show f ≫ (C[X,I].blowUpπ ≫ (X ⊗ Pline[S[K]]).hom) = _
    calc f ≫ (C[X,I].blowUpπ ≫ (X ⊗ Pline[S[K]]).hom)
        = f ≫ (C[X,I].blowUpπ ≫ ((snd X Pline[S[K]]).left ≫ ProjectiveSpace.toBase (Fin 2) S[K])) := by
          rw [hOw]
      _ = (f ≫ C[X,I].blowUpπ ≫ (snd X Pline[S[K]]).left) ≫
            ProjectiveSpace.toBase (Fin 2) S[K] := rfl
      _ = (ProjectiveSpace.toBase (Fin 2) S[K] ≫
            (scalingActionEndpoint (B := S[K]) (0 : Fin 2)).left) ≫
            ProjectiveSpace.toBase (Fin 2) S[K] := by rw [hzero]
      _ = ProjectiveSpace.toBase (Fin 2) S[K] ≫
            ((scalingActionEndpoint (B := S[K]) (0 : Fin 2)).left ≫
              ProjectiveSpace.toBase (Fin 2) S[K]) := by rw [Category.assoc]
      _ = ProjectiveSpace.toBase (Fin 2) S[K] := by rw [hSec0]; simp
  have hg' : f ≫ (C[X,I].blowUp ↘ Spec (.of K)) = ((Pline[S[K]]).left ↘ Spec (.of K)) := hg
  have hPair : oneCyclePairing w hI.toInvertibleSheaf.dual (imageCycle f) =
      ((InvertibleSheaf.pullback f).obj hI.toInvertibleSheaf.dual).eulerDegree K :=
    properCyclePairing_generalImageCyclePairing (k := K) f hg' _
  have hgoal : degreeOnNumericalQuotient w hI.toInvertibleSheaf.dual δ =
      oneCyclePairing w hI.toInvertibleSheaf.dual (imageCycle f) := rfl
  have hqmk : LineBundleClass.pullback (C[X,I].blowUpπ ≫ (snd X Pline[S[K]]).left)
        (LineBundleClass.mk hKer1.toInvertibleSheaf) =
      LineBundleClass.mk hI.toInvertibleSheaf :=
    (_root_.AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.pullback_mk_toInvertibleSheaf
      hKer1 hI').trans
      (LineBundleClass.mk_toInvertibleSheaf_congr hI' hI hEq'.symm)
  haveI : Subsingleton (LineBundleClass (𝟙_ (Over S[K])).left) :=
    inferInstanceAs (Subsingleton (LineBundleClass (Spec (.of K))))
  have hone : LineBundleClass.pullback
        (scalingActionEndpoint (B := S[K]) (0 : Fin 2)).left
        (LineBundleClass.mk hKer1.toInvertibleSheaf) = 1 :=
    Subsingleton.elim _ _
  have hfm : LineBundleClass.pullback f (LineBundleClass.mk hI.toInvertibleSheaf) = 1 := by
    rw [← hqmk, LineBundleClass.pullback_comp, hzero,
      ← LineBundleClass.pullback_comp, hone, LineBundleClass.pullback_one]
  rw [hgoal, hPair, ← LineBundleClass.eulerDegree_mk, ← LineBundleClass.pullback_mk,
    ← LineBundleClass.inv_mk, LineBundleClass.pullback_inv, hfm, inv_one,
    LineBundleClass.eulerDegree_one]

end HodgeAtoms.BlowupCoefficientRings
