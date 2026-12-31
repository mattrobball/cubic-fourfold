module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.trace_pair_same
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.nodal_inputs_slice
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.trace_duality.geometric_fibres
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.dm_proper_representable_source_qcqs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.nodal_scheme_charts_proper_flat_fp

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open MonoidalCategory MonoidalClosed Bicategory
open CategoryTheory.Sheaf
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonoidalCategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack


local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "Oet[" X "]" => ringCatSheaf (Ring[X])
local notation "D[" X "]" => DerivedCategory (Mod[X])

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

set_option backward.isDefEq.respectTransparency false

/-- A scheme-representable nodal curve over a separated finite-type DM base
has a unique comparison between two normalized trace systems. -/
theorem normalizedTraceIsoOfNodal
    {U : StackInGroupoids.{0}} {M : StackOver (Spec (.of ℂ))}
    (π : StackInGroupoids.Hom U M.X) (hU : IsDeligneMumford U)
    (hM : IsSeparatedDMFiniteType M)
    (hs : IsRepresentableWith (fun F _ _ => ∃ C : Scheme.{0}, Nonempty (F ≅ yoneda.obj C)) π)
    (hc : hasAffineNodalSchemeCharts π)
    {tr₁ : SchemeNodalTraceFamily.{0}} (htr₁ : IsNormalizedSchemeTraceFamily tr₁)
    (system₁ : NodalTraceDescentSystem tr₁)
    {tr₂ : SchemeNodalTraceFamily.{0}} (htr₂ : IsNormalizedSchemeTraceFamily tr₂)
    (system₂ : NodalTraceDescentSystem tr₂) :
    let D₁ := (system₁.descent π hU hM.1 hc).data
    let D₂ := (system₂.descent π hU hM.1 hc).data
    ∃! b : (DerivedCategory.singleFunctor (Mod[U]) (-1)).obj D₁.line ≅
          (DerivedCategory.singleFunctor (Mod[U]) (-1)).obj D₂.line,
      (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM.1 hU)).map b.hom ≫
        (D₂.trace ≫ (etaleDerivedTensorUnitIso M.X).inv) =
      (D₁.trace ≫ (etaleDerivedTensorUnitIso M.X).inv) := by
  have hπproper := (nodalSchemeCharts_proper_flat_fp π hU hM.1 hc).1
  have hschemeπ : ∀ (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) M.X),
      ∃ (R : SpaceRep π t) (C : Scheme.{0}), Nonempty (R.space ≅ yoneda.obj C) := hs.2.2
  have hMc := isSeparatedDMFiniteType_compactSpace hM
  have hMq := isSeparatedDMFiniteType_hasQcqsDiagonal hM
  have hUprops := dmProperRepresentableSourceQcqs (Y := U) (T := M.X)
    π hM.1 hMc hMq
    (by
      obtain ⟨hg1, hg2, hrep⟩ := (IsProperStack.iff_representable _).mp hπproper
      exact ⟨hg1, hg2, fun T t => let ⟨R, hR⟩ := hrep T t;
        ⟨R, ((isProperHom_iff R.toBase).mp hR).2.1.1⟩⟩)
    (by
      obtain ⟨hg1, hg2, hrep⟩ := (IsProperStack.iff_representable _).mp hπproper
      exact ⟨hg1, hg2, fun T t => let ⟨R, hR⟩ := hrep T t;
        ⟨R, ((isProperHom_iff R.toBase).mp hR).1⟩⟩)
    (by
      obtain ⟨hg1, hg2, hrep⟩ := (IsProperStack.iff_representable _).mp hπproper
      refine ⟨hg1, hg2, fun T t => ?_⟩
      obtain ⟨R, C, ⟨e⟩⟩ := hschemeπ T t
      exact ⟨R, isRepresentable_of_natIso (yoneda.obj C) e.symm⟩)
  exact tracePairIso_of_two_traces_same π M.toBase hU hM.1 hUprops.1 hMc hUprops.2 hMq
    hschemeπ (hasPrestableGeometricFibres_of_affineNodalCharts π hc) hc hc
    htr₁ system₁ htr₂ system₂ inferInstance

end HodgeAtoms.Stack
