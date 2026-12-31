module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
public import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.normalization_point_finite
public import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.glue_total_aut»
public import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.ResidueField
public import StacksFrontier.AlgebraicGeometry.LocalCohomology.CoherentPushforwardCriterion.NormalizationStalkDimension
public import StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.PerfectFibreBands
public import StacksFrontier.AlgebraicGeometry.Duality.ProperOverField.CohenMacaulay
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.special_point_setup

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- The normalization of a component of a prestable curve over an algebraically closed field
has topological Krull dimension at most one. -/
theorem normalization_component_dim_le_one {K : Type u} [Field K] [IsAlgClosed K]
    {D : Scheme.{u}} (ρ : D ⟶ Spec (.of K)) [PrestableFamily ρ]
    (v : Set D) (hv : v ∈ irreducibleComponents D) :
    let g := D.fromSpecResidueField hv.1.genericPoint
    topologicalKrullDim g.normalization ≤ 1 := by
  set η : D := hv.1.genericPoint
  set g := D.fromSpecResidueField η
  set ν := g.fromNormalization
  haveI hfinν : IsFinite ν :=
    HodgeAtoms.isFinite_fromNormalization_fromSpecResidueField K ρ η
  haveI hρlft : LocallyOfFiniteType ρ := inferInstance
  haveI hBnoeth : IsLocallyNoetherian g.normalization :=
    LocallyOfFiniteType.isLocallyNoetherian (ν ≫ ρ)
  haveI : RelativeDimensionLE 0 ν := inferInstance
  have hdimD : topologicalKrullDim D = 1 :=
    (topologicalKrullDim_eq_one_and_equidimensional_of_prestableFamily ρ).1
  have hle := TauCeti.AlgebraicGeometry.topologicalKrullDim_le_add_of_relativeDimensionLE (d := 0) ν
  simpa [hdimD] using hle

/-- The normalization of a component of a prestable curve over an algebraically closed field is
smooth over the field. -/
theorem normalization_component_smooth {K : Type u} [Field K] [IsAlgClosed K]
    {D : Scheme.{u}} (ρ : D ⟶ Spec (.of K)) [PrestableFamily ρ]
    (v : Set D) (hv : v ∈ irreducibleComponents D) :
    let g := D.fromSpecResidueField hv.1.genericPoint
    Smooth (g.fromNormalization ≫ ρ) := by
  set η : D := hv.1.genericPoint
  set g := D.fromSpecResidueField η
  set ν := g.fromNormalization
  haveI hfinν : IsFinite ν :=
    HodgeAtoms.isFinite_fromNormalization_fromSpecResidueField K ρ η
  haveI hρlft : LocallyOfFiniteType ρ := inferInstance
  haveI hBnoeth : IsLocallyNoetherian g.normalization :=
    LocallyOfFiniteType.isLocallyNoetherian (ν ≫ ρ)
  have hdim : topologicalKrullDim g.normalization ≤ 1 :=
    normalization_component_dim_le_one ρ v hv
  have hStacksNormal : Stacks.AlgebraicGeometry.IsNormal g.normalization :=
    Stacks.AlgebraicGeometry.isNormal_normalization_fromSpecResidueField η
  haveI : IsNormalScheme g.normalization :=
    ⟨fun x => hStacksNormal.stalk_isDomain x, fun x => hStacksNormal.stalk_normal x⟩
  have hreg : TauCeti.AlgebraicGeometry.IsRegular g.normalization :=
    TauCeti.AlgebraicGeometry.IsRegular.of_isNormalScheme_of_topologicalKrullDim_le_one hdim
  haveI : ∀ x : g.normalization, IsRegularLocalRing (g.normalization.presheaf.stalk x) :=
    fun x => TauCeti.AlgebraicGeometry.IsRegular.isRegularLocalRing_stalk x
  haveI : LocallyOfFiniteType (ν ≫ ρ) := inferInstance
  exact Scheme.Hom.smooth_of_isRegularLocalRing_stalk (ν ≫ ρ)

/-- At a closed point of the normalization of a component of a prestable curve over an
algebraically closed field, the local ring is a discrete valuation ring. -/
theorem normalization_component_isDVR {K : Type u} [Field K] [IsAlgClosed K]
    {D : Scheme.{u}} (ρ : D ⟶ Spec (.of K)) [PrestableFamily ρ]
    (v : Set D) (hv : v ∈ irreducibleComponents D)
    (p : (D.fromSpecResidueField hv.1.genericPoint).normalization)
    (hp : IsClosed ({p} : Set (D.fromSpecResidueField hv.1.genericPoint).normalization)) :
    IsDiscreteValuationRing
      ((D.fromSpecResidueField hv.1.genericPoint).normalization.presheaf.stalk p) := by
  let η : D := hv.1.genericPoint
  let g := D.fromSpecResidueField η
  let ν := g.fromNormalization
  haveI hfinν : IsFinite ν :=
    HodgeAtoms.isFinite_fromNormalization_fromSpecResidueField K ρ η
  haveI hρlft : LocallyOfFiniteType ρ := inferInstance
  haveI hBnoeth : IsLocallyNoetherian g.normalization :=
    LocallyOfFiniteType.isLocallyNoetherian (ν ≫ ρ)
  have hStacksNormal : Stacks.AlgebraicGeometry.IsNormal g.normalization :=
    Stacks.AlgebraicGeometry.isNormal_normalization_fromSpecResidueField η
  haveI : IsNormalScheme g.normalization :=
    ⟨fun x => hStacksNormal.stalk_isDomain x, fun x => hStacksNormal.stalk_normal x⟩
  have hdim_le : topologicalKrullDim g.normalization ≤ 1 :=
    normalization_component_dim_le_one ρ v hv
  have hpne : p ≠ genericPoint g.normalization := by
    intro hpgen
    have hclosedη : IsClosed ({η} : Set D) := by
      have hpclosed :
          IsClosed ({(genericPoint g.normalization : g.normalization)} : Set g.normalization) := by
        rw [← hpgen]
        exact hp
      have h1 : IsClosed (ν '' ({genericPoint g.normalization} : Set g.normalization)) :=
        ν.isClosedMap _ hpclosed
      have hνξ := fromNormalization_genericPoint ρ v hv
      rwa [Set.image_singleton, hνξ] at h1
    have hdimv : topologicalKrullDim v = 1 := by
      have h1 := topologicalKrullDim_eq_one_and_equidimensional_of_prestableFamily ρ
      have h2 := Stacks.TopologicalSpace.Equidimensional.topologicalKrullDim_eq_of_mem_irreducibleComponents
        h1.2 hv
      rw [h2]
      exact h1.1
    have hveq : v = {η} := by
      rw [← hv.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents v hv),
        hclosedη.closure_eq]
    rw [hveq, Stacks.AlgebraicGeometry.topologicalKrullDim_singleton] at hdimv
    exact absurd hdimv (by decide)
  have hcoh : Order.coheight p = 1 :=
    (TauCeti.AlgebraicGeometry.Scheme.coheight_eq_one_iff_ne_genericPoint hdim_le).mpr hpne
  exact IsNormalScheme.isDiscreteValuationRing_stalk p hcoh

end HodgeAtoms.Stack
