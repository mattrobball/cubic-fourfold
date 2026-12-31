module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_effective_equiv
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.endpoint_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.blowup_infinity_divisor_eq_comap_snd
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.numerical_degree_tensor_additive
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.quotient_projection_formula
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.LineBundle.Pullback.Dual
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward (properNumericalCurvePushforward)
open scoped MonObj

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] ULift.algebra'

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "P1" => ProjectiveSpace (Fin 2) S

/-- The projection formula for the dual ideal bundle of an effective Cartier divisor which is
the inverse image of an effective Cartier divisor on the target. -/
theorem degree_dual_toInvertibleSheaf_of_eq_comap {A B : Scheme}
    {a : A ⟶ Spec (CommRingCat.of ℂ)} {b : B ⟶ Spec (CommRingCat.of ℂ)} [IsProper a] [IsProper b]
    (f : A ⟶ B) [IsProper f] (h : f ≫ b = a) {J : B.IdealSheafData} {K : A.IdealSheafData}
    (hJ : J.IsEffectiveCartier) (hK : K.IsEffectiveCartier) (hKJ : K = J.comap f)
    (δ : oneCycleGroup A ⧸ (⨅ L : InvertibleSheaf A, (oneCyclePairing a L).ker)) :
    degreeOnNumericalQuotient a hK.toInvertibleSheaf.dual δ =
      degreeOnNumericalQuotient b hJ.toInvertibleSheaf.dual
        (properNumericalCurvePushforward f h δ) := by
  subst hKJ
  refine Eq.trans ?_ (quotientProjectionFormula f h hJ.toInvertibleSheaf.dual δ)
  exact (numericalDegreeTensorAdditive a).2.1 _ _
    ⟨(InvertibleSheaf.dualCongr (hJ.pullbackToInvertibleSheafIso hK).symm) ≪≫
      (InvertibleSheaf.pullbackDualIso f hJ.toInvertibleSheaf).symm⟩ δ

/-- The degree of a sheaf pulled back in two steps, computed after pushing forward one step. -/
theorem degree_pullback_comp {A B C : Scheme}
    {a : A ⟶ Spec (CommRingCat.of ℂ)} {b : B ⟶ Spec (CommRingCat.of ℂ)} [IsProper a] [IsProper b]
    (p : A ⟶ B) [IsProper p] (h : p ≫ b = a) (q : B ⟶ C) (L : InvertibleSheaf C)
    (δ : oneCycleGroup A ⧸ (⨅ L : InvertibleSheaf A, (oneCyclePairing a L).ker)) :
    degreeOnNumericalQuotient a ((InvertibleSheaf.pullback (p ≫ q)).obj L) δ =
      degreeOnNumericalQuotient b ((InvertibleSheaf.pullback q).obj L)
        (properNumericalCurvePushforward p h δ) := by
  refine Eq.trans ?_ (quotientProjectionFormula p h _ δ)
  exact (numericalDegreeTensorAdditive a).2.1 _ _
    ⟨((InvertibleSheaf.pullbackComp p q).app L).symm⟩ δ

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

/-- The infinity degree of a numerical curve class of the master blowup is the degree of the
hyperplane bundle of the projective line factor on its pushforward to the product. -/
theorem masterInfinityDegree_eq
    [IsProper ((masterBlowupCentre X.over I).blowUpπ ≫ (X.over ⊗ Pline).hom)]
    [IsProper (masterBlowupCentre X.over I).blowUpπ] [IsProper (X.over ⊗ Pline).hom]
    (hEnd : ((scalingActionEndpoint (B := S) (1 : Fin 2)).left.ker).IsEffectiveCartier)
    (L : InvertibleSheaf P1)
    (hL : Nonempty
      (L.obj ≅
        (Scheme.Modules.pullback
          (Limits.pullback.snd (Limits.terminal.from S)
            (Limits.terminal.from
              (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)))))).obj
          (Proj.twistingSheaf
            (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) 1)))
    (δ : oneCycleGroup (masterBlowupCentre X.over I).blowUp ⧸
      (⨅ L : InvertibleSheaf (masterBlowupCentre X.over I).blowUp,
        (oneCyclePairing ((masterBlowupCentre X.over I).blowUpπ ≫
          (X.over ⊗ Pline).hom) L).ker)) :
    degreeOnNumericalQuotient ((masterBlowupCentre X.over I).blowUpπ ≫ (X.over ⊗ Pline).hom)
        (degenerationInfinityDivisorEffectiveCartier X.over I
          ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g).toInvertibleSheaf.dual δ =
      degreeOnNumericalQuotient (X.over ⊗ Pline).hom
        ((InvertibleSheaf.pullback (snd X.over Pline).left).obj L)
        (properNumericalCurvePushforward (masterBlowupCentre X.over I).blowUpπ rfl δ) := by
  have hbase : ((masterBlowupCentre X.over I).blowUpπ ≫ (snd X.over Pline).left) ≫
      ProjectiveSpace.toBase (Fin 2) S =
        (masterBlowupCentre X.over I).blowUpπ ≫ (X.over ⊗ Pline).hom :=
    (Category.assoc _ _ _).trans (congrArg _ (Over.w (snd X.over Pline)))
  haveI : IsProper (((masterBlowupCentre X.over I).blowUpπ ≫ (snd X.over Pline).left) ≫
      ProjectiveSpace.toBase (Fin 2) S) :=
    hbase.symm ▸ ‹IsProper ((masterBlowupCentre X.over I).blowUpπ ≫ (X.over ⊗ Pline).hom)›
  haveI : IsProper ((masterBlowupCentre X.over I).blowUpπ ≫ (snd X.over Pline).left) :=
    IsProper.of_comp _ (ProjectiveSpace.toBase (Fin 2) S)
  refine (degree_dual_toInvertibleSheaf_of_eq_comap
    ((masterBlowupCentre X.over I).blowUpπ ≫ (snd X.over Pline).left) hbase hEnd _
    (blowupInfinityDivisor_eq_comap_snd X.over I _ g) δ).trans ?_
  refine (masterEndpoint_degree_eq hEnd L hL _).trans ?_
  refine (quotientProjectionFormula _ hbase L δ).symm.trans ?_
  exact degree_pullback_comp (masterBlowupCentre X.over I).blowUpπ rfl (snd X.over Pline).left L δ

end HodgeAtoms
