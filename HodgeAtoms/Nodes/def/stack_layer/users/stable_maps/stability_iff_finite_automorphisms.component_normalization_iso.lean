module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
public import Mathlib.AlgebraicGeometry.Normalization
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.component_normalization_h1_zero.component_generic_normalization_modification
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness.component_smooth
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Finite
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

/-!
# The normalization of a genus-zero component is its reduced component subscheme

For a prestable genus-zero curve over an algebraically closed field, the relative
normalization of the generic-point map of an irreducible component is already the
reduced scheme-theoretic component: the generic normalization factors through the
component as a finite modification (`HodgeAtoms.component_generic_normalization_is_modification`),
the component is smooth over the field
(`HodgeAtoms.Stack.smooth_irreducibleComponent_of_prestable_genusZero`), hence regular
and normal, and a finite modification with reduced source of a normal integral scheme
is an isomorphism (Tau Ceti, `IsModification.isIso_of_isFinite`, Stacks Tag 0AB1).
Package the resulting isomorphism over the ambient curve. This is the transport needed
to carry automorphisms of the normalization (the pointwise stabilizer in
`not_finite_componentNormalizationAut_pointwise_of_not_three_le_ncard`) to automorphisms
of the component subscheme in the converse direction of
`def.stack_layer.users.stable_maps.stability_iff_finite_automorphisms` (assessment #671).
-/

public section

open CategoryTheory AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

noncomputable section

universe u

/-- A scheme smooth over `Spec K`, for a field `K`, is a normal scheme in Tau Ceti's
stalkwise sense: smoothness into the regular scheme `Spec K` makes it regular, and a
regular scheme is normal. -/
theorem isNormalScheme_of_smooth_over_field {K : Type u} [Field K] {C : Scheme.{u}}
    (q : C ⟶ Spec (.of K)) [Smooth q] :
    TauCeti.AlgebraicGeometry.IsNormalScheme C := by
  haveI : TauCeti.AlgebraicGeometry.IsRegular C :=
    TauCeti.AlgebraicGeometry.IsRegular.of_smooth q
  infer_instance

/-- **The generic normalization of a genus-zero component is the component itself, over
the ambient curve.** Let `K` be an algebraically closed field, `p : X ⟶ Spec K` a
prestable family with Noetherian total space and `H¹(X, 𝒪_X) = 0`, and `E` an
irreducible component of `X`. Let `f` be the generic-point map
`Spec κ(η_E) ⟶ X`. Then there is an isomorphism `e : f.normalization ≅ C`, where
`C = X.irreducibleComponent E hE` is the reduced scheme-theoretic component, whose
forward map is the generic normalization map over `X`:
`e.hom ≫ X.irreducibleComponentι E hE = f.fromNormalization`. -/
theorem exists_normalizationIso_irreducibleComponent
    (K : Type u) [Field K] [IsAlgClosed K] {X : Scheme.{u}} (p : X ⟶ Spec (.of K))
    [PrestableFamily p] [IsNoetherian X]
    (hX : Subsingleton (Scheme.Modules.Cohomology (SheafOfModules.unit X.ringCatSheaf) 1))
    {E : Set X} (hE : E ∈ irreducibleComponents X) :
    let C := X.irreducibleComponent E hE
    let f := X.fromSpecResidueField hE.1.genericPoint
    ∃ e : f.normalization ≅ C,
      e.hom ≫ X.irreducibleComponentι E hE = f.fromNormalization := by
  letI : (X.irreducibleComponent E hE).Over (Spec (.of K)) :=
    ⟨X.irreducibleComponentι E hE ≫ p⟩
  letI : (X.fromSpecResidueField hE.1.genericPoint).normalization.Over (Spec (.of K)) :=
    ⟨(X.fromSpecResidueField hE.1.genericPoint).fromNormalization ≫ p⟩
  obtain ⟨ν, hcurveC, hcurveN, hfin, hmod, -, hcompat⟩ :=
    HodgeAtoms.component_generic_normalization_is_modification K p hE
  haveI : Scheme.IsCurveOver (X := X.irreducibleComponent E hE) K := hcurveC
  haveI : Scheme.IsCurveOver (X := (X.fromSpecResidueField hE.1.genericPoint).normalization) K :=
    hcurveN
  haveI hsm : Smooth (X.irreducibleComponentι E hE ≫ p) :=
    HodgeAtoms.Stack.smooth_irreducibleComponent_of_prestable_genusZero K p hX hE
  haveI : TauCeti.AlgebraicGeometry.IsNormalScheme (X.irreducibleComponent E hE) :=
    isNormalScheme_of_smooth_over_field (X.irreducibleComponentι E hE ≫ p)
  haveI : IsFinite ν := hfin
  haveI : TauCeti.AlgebraicGeometry.IsModification ν := hmod
  haveI : IsIso ν := TauCeti.AlgebraicGeometry.IsModification.isIso_of_isFinite ν
  exact ⟨asIso ν, by rw [asIso_hom]; exact hcompat⟩

end

end HodgeAtoms.Stack
