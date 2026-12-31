module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.component_normalization_h1_zero.component_generic_normalization_modification
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness.component_smooth
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Finite
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import StacksFrontier.AlgebraicGeometry.ComponentDegreeReduction.IrreducibleComponentStalk

/-!
# The generic-point normalization lands exactly on the component

On a prestable curve over an algebraically closed field with vanishing `H¹(𝒪)`, the relative
normalization of the generic point of an irreducible component is a finite modification of that
smooth component, hence an isomorphism onto it. On points, the normalization map into the curve
is therefore injective, and its image is the component.
-/

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- Let `K` be algebraically closed and `p : X ⟶ Spec K` a Noetherian prestable curve with
`H¹(X, 𝒪_X) = 0`. The normalization map of the generic point of an irreducible component `E`
is injective on points, and its image is `E`. -/
@[blueprint "def.stack_layer.users.dm_realization.valuative_uniqueness.component_normalization_points"]
theorem component_fromNormalization_injective_range
    (K : Type u) [Field K] [IsAlgClosed K] {X : Scheme.{u}} (p : X ⟶ Spec (.of K))
    [PrestableFamily p] [AlgebraicGeometry.IsNoetherian X]
    (hX : Subsingleton (Scheme.Modules.Cohomology (SheafOfModules.unit X.ringCatSheaf) 1))
    {E : Set X} (hE : E ∈ irreducibleComponents X) :
    Function.Injective (X.fromSpecResidueField hE.1.genericPoint).fromNormalization ∧
      Set.range (X.fromSpecResidueField hE.1.genericPoint).fromNormalization = E := by
  letI : (X.irreducibleComponent E hE).Over (Spec (.of K)) :=
    ⟨X.irreducibleComponentι E hE ≫ p⟩
  letI : ((X.fromSpecResidueField hE.1.genericPoint).normalization).Over (Spec (.of K)) :=
    ⟨(X.fromSpecResidueField hE.1.genericPoint).fromNormalization ≫ p⟩
  obtain ⟨ν, hCcurve, hNcurve, hfinite, hmod, -, hfac⟩ :=
    HodgeAtoms.component_generic_normalization_is_modification K p hE
  haveI : Scheme.IsCurveOver (X := X.irreducibleComponent E hE) K := hCcurve
  haveI : Scheme.IsCurveOver (X := (X.fromSpecResidueField hE.1.genericPoint).normalization) K :=
    hNcurve
  haveI : IsFinite ν := hfinite
  haveI : IsModification ν := hmod
  haveI : Smooth (X.irreducibleComponentι E hE ≫ p) :=
    smooth_irreducibleComponent_of_prestable_genusZero K p hX hE
  haveI : TauCeti.AlgebraicGeometry.IsRegular (Spec (.of K)) := by
    rw [isRegular_Spec_iff]
    infer_instance
  haveI : TauCeti.AlgebraicGeometry.IsRegular (X.irreducibleComponent E hE) :=
    IsRegular.of_smooth (X.irreducibleComponentι E hE ≫ p)
  haveI : IsNormalScheme (X.irreducibleComponent E hE) := inferInstance
  haveI : IsIso ν := IsModification.isIso_of_isFinite ν
  have hleft : ∀ x, (inv ν) (ν x) = x := by
    intro x
    rw [← Scheme.Hom.comp_apply, IsIso.hom_inv_id]
    rfl
  have hinjν : Function.Injective ν := by
    intro a b hab
    apply_fun (inv ν) at hab
    simpa [hleft] using hab
  have hsurjν : Function.Surjective ν := by
    intro y
    refine ⟨inv ν y, ?_⟩
    rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
    rfl
  have hinjι : Function.Injective (X.irreducibleComponentι E hE) :=
    (IsClosedImmersion.isClosedEmbedding (X.irreducibleComponentι E hE)).injective
  have hinj : Function.Injective (ν ≫ X.irreducibleComponentι E hE) := by
    intro a b hab
    apply hinjν
    apply hinjι
    simpa [Scheme.Hom.comp_apply] using hab
  have hrange : Set.range (ν ≫ X.irreducibleComponentι E hE) =
      Set.range (X.irreducibleComponentι E hE) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨ν x, (Scheme.Hom.comp_apply ν _ x).symm⟩
    · rintro ⟨c, rfl⟩
      obtain ⟨x, rfl⟩ := hsurjν c
      exact ⟨x, Scheme.Hom.comp_apply ν _ x⟩
  have hrangeι : Set.range (X.irreducibleComponentι E hE) = E :=
    Stacks.AlgebraicGeometry.range_irreducibleComponentι X E hE
  rw [hfac] at hinj hrange
  exact ⟨hinj, hrange.trans hrangeι⟩

end HodgeAtoms.Stack
