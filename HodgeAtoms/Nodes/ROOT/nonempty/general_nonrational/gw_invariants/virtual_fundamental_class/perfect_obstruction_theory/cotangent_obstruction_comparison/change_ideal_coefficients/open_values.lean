module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.general_etale_ideal.naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.ideal_point.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.inverse_image_sections_locally_pulled_back
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroEtaleQuotient

import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_point_section
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_point_ring
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_subterminal_square

public noncomputable section

open HodgeAtoms.SchemeEtaleZariski

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open HodgeAtoms.Nodes.«def».c.square_zero_thickening (IsSquareZeroThickening)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "SchemeDM" T:max =>
  algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

set_option quotPrecheck false in
local notation "Jet" T:max => etaleTopology (StackInGroupoids.toSchPseudofunctor (schemeStack T))

set_option quotPrecheck false in
local notation "Morph" i:max =>
  inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM _) (SchemeDM _)

set_option quotPrecheck false in
local notation "Struct" T:max => structureSheafCommRing (schemeStack T).toSchPseudofunctor

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "OpenAt" P:arg W:arg =>
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  (zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale).obj W

attribute [local instance] CategoryTheory.uliftCategory

set_option quotPrecheck false in
local notation "TopValue" P:arg z:arg =>
  ((moduleDirectImageRingMap (etaleZariskiRingedToposMorphism P)).hom.app
    (op (AsSmall.equiv.functor.obj (⊤ : (P).Opens)))).hom (ULift.up z)

set_option backward.isDefEq.respectTransparency false in
/-- Under the kernel inclusions on the top open charts, changing the ideal
acts on normalized sections by the ambient ring map. -/
theorem squareZeroIdealChangeMap_of_open_values {T V₁ V₂ : Scheme.{u}}
    {i₁ : T ⟶ V₁} {i₂ : T ⟶ V₂} (hi₁ : IsSquareZeroThickening i₁)
    (hi₂ : IsSquareZeroThickening i₂) {b : V₁ ⟶ V₂} (hb : i₁ ≫ b = i₂)
    (p₂ : ((Morph i₂).geometric.L.obj
      ((presheafToSheaf (Jet V₂) (Type (u+1))).obj
        (yoneda.obj (OpenAt V₂ ⊤)))).obj.obj (op (OpenAt T ⊤)))
    (p₁ : ((Morph i₁).geometric.L.obj
      ((presheafToSheaf (Jet V₁) (Type (u+1))).obj
        (yoneda.obj (OpenAt V₁ ⊤)))).obj.obj (op (OpenAt T ⊤)))
    (z : Γ(V₂, ⊤)) :
    let U := OpenAt T ⊤
    let m₁ := (cotangentSquareZeroKernel_existsUnique (Morph i₁).structureMap
      (squareZeroEtaleQuotient i₁ hi₁).1 (squareZeroEtaleQuotient i₁ hi₁).2).exists.choose
    let m₂ := (cotangentSquareZeroKernel_existsUnique (Morph i₂).structureMap
      (squareZeroEtaleQuotient i₂ hi₂).1 (squareZeroEtaleQuotient i₂ hi₂).2).exists.choose
    ∀ (x₂ : (comparisonIdeal i₂).val.obj (op U)) (x₁ : (comparisonIdeal i₁).val.obj (op U)),
      m₂.val.app (op U) x₂ = cotangentPulledBackRingSections (Morph i₂).geometric
        (A := Struct V₂) (𝟙 _) p₂ (TopValue V₂ z) →
      m₁.val.app (op U) x₁ = cotangentPulledBackRingSections (Morph i₁).geometric
        (A := Struct V₁) (𝟙 _) p₁ (TopValue V₁ (b.appTop z)) →
      (squareZeroIdealChangeMap hi₁ hi₂ hb).val.app (op U) x₂ = x₁ := by
  intro U m₁ m₂ x₂ x₁ h₂ h₁
  let w : 𝟙 T ≫ i₂ = i₁ ≫ b := (Category.id_comp i₂).trans hb.symm
  obtain ⟨p, hp⟩ := squareZeroIdealChangeMap_eq_at_point hi₁ hi₂ hb U
  obtain ⟨p_b, hp_b⟩ := exists_chartPullbackPoint b ⊤
  have h := squareZeroEtaleCoefficientMap_sections hi₂ hi₁ w U U p x₂
  have hsq := squareBaseRingMap_pulledBackRingSections_of_subterminal
    (Morph i₂) (Morph i₁) (Morph b) (Morph (𝟙 T)) (squareZeroSchemeEtaleSquare_exists w).choose
    p₂ p p_b p₁ (isSubterminal_chartOpen V₂ ⊤) (TopValue V₂ z)
  have hval := chartPullbackPoint_ring b ⊤ p_b hp_b z
  apply cotangentKernelInQuotientRing_injective i₁
    (squareZeroEtaleQuotient i₁ hi₁).1 (squareZeroEtaleQuotient i₁ hi₁).2 U
  rw [hp x₂]
  refine h.trans ?_
  have hsq' := hsq.trans (congrArg (cotangentPulledBackRingSections (Morph i₁).geometric (𝟙 _) p₁) hval)
  exact (congrArg (cotangentPulledBackRingSections (Morph (𝟙 T)).geometric
    (RingedToposMorphism.squareBaseRingMap (Morph i₂) (Morph i₁) (Morph b) (Morph (𝟙 T))
      (squareZeroSchemeEtaleSquare_exists w).choose).1 p) h₂).trans (hsq'.trans h₁.symm)

end HodgeAtoms.Stack
