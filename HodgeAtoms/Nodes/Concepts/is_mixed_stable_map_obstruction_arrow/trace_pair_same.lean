module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.trace_property
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.prestable_geometric_stack_fibres
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalTraceDescentSystem
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite_public.etaleDerivedTensorUnitIso
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.trace_property_shift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.trace_two_objects
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent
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


/-- Two normalized trace families with descent systems on the same nodal morphism `π : U ⟶ M`
(possibly using different affine nodal chart witnesses `hc₁, hc₂`) have a unique isomorphism
between their shifted dualizing lines intertwining their traces. -/
theorem tracePairIso_of_two_traces_same
    {U M : StackInGroupoids.{0}} (π : StackInGroupoids.Hom U M)
    (_s : StackInGroupoids.Hom M (schemeStack (Spec (CommRingCat.of ℂ))))
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    (hUcompact : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology U))
    (hMcompact : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology M))
    (hUdiagonal : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal U)
    (hMdiagonal : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal M)
    (hscheme : ∀ (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) M),
      ∃ (R : SpaceRep π t) (C : Scheme.{0}), Nonempty (R.space ≅ yoneda.obj C))
    (hfibres : HasPrestableGeometricFibres π)
    (hc₁ hc₂ : hasAffineNodalSchemeCharts π)
    {tr₁ : SchemeNodalTraceFamily.{0}} (htr₁ : IsNormalizedSchemeTraceFamily tr₁)
    (system₁ : NodalTraceDescentSystem tr₁)
    {tr₂ : SchemeNodalTraceFamily.{0}} (htr₂ : IsNormalizedSchemeTraceFamily tr₂)
    (system₂ : NodalTraceDescentSystem tr₂) :
    ∀ (hAdd : (CategoryTheory.Sheaf.moduleDirectImage
        (inducedEtaleRingedToposMorphism π hM hU)).Additive),
    letI := smallEtaleHasDerivedCategory U
    letI := smallEtaleHasDerivedCategory M
    letI := hAdd
    let D₁ := (NodalTraceDescentSystem.descent (tr := tr₁) system₁ π hU hM hc₁).data
    let D₂ := (NodalTraceDescentSystem.descent (tr := tr₂) system₂ π hU hM hc₂).data
    ∃! b : (DerivedCategory.singleFunctor (Mod[U]) (-1)).obj D₁.line ≅
          (DerivedCategory.singleFunctor (Mod[U]) (-1)).obj D₂.line,
      (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)).map b.hom ≫
        (D₂.trace ≫ (etaleDerivedTensorUnitIso M).inv) =
      (D₁.trace ≫ (etaleDerivedTensorUnitIso M).inv) := by
  intro hAdd
  let _ := smallEtaleHasDerivedCategory U
  let _ := smallEtaleHasDerivedCategory M
  let _ := hAdd
  let _ := derivedSheafMonoidalClosedData (Ring[U])
  let _ := derivedSheafMonoidalClosedData (Ring[M])
  obtain ⟨hproper, hflfp⟩ := nodalSchemeCharts_proper_flat_fp π hU hM hc₁
  have hflat : IsRepresentableWith (HoldsViaSome @Flat) π :=
    ⟨hflfp.1, hflfp.2.1, fun T t => let ⟨R, A, hA⟩ := hflfp.2.2 T t; ⟨R, A, hA.1⟩⟩
  have hfp : IsRepresentableWith (HoldsViaSome @LocallyOfFinitePresentation) π :=
    ⟨hflfp.1, hflfp.2.1, fun T t => let ⟨R, A, hA⟩ := hflfp.2.2 T t; ⟨R, A, hA.2⟩⟩
  let R := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)
  let D₁ := (NodalTraceDescentSystem.descent (tr := tr₁) system₁ π hU hM hc₁).data
  let D₂ := (NodalTraceDescentSystem.descent (tr := tr₂) system₂ π hU hM hc₂).data
  let H₁ := (DerivedCategory.singleFunctor (Mod[U]) (-1)).obj D₁.line
  let H₂ := (DerivedCategory.singleFunctor (Mod[U]) (-1)).obj D₂.line
  let UnitM := (DerivedCategory.singleFunctor (Mod[M]) 0).obj
    (SheafOfModules.unit (ringCatSheaf (Ring[M])))
  let τ₁ : R.obj H₁ ⟶ 𝟙_ D[M] := D₁.trace ≫ (etaleDerivedTensorUnitIso M).inv
  let τ₂ : R.obj H₂ ⟶ 𝟙_ D[M] := D₂.trace ≫ (etaleDerivedTensorUnitIso M).inv
  have hV₁ : SheafOfModules.isFiniteLocallyFree (Oet[U]) D₁.line := by
    have _ := D₁.invertible; exact ⟨inferInstance, inferInstance⟩
  have hV₂ : SheafOfModules.isFiniteLocallyFree (Oet[U]) D₂.line := by
    have _ := D₂.invertible; exact ⟨inferInstance, inferInstance⟩
  have hpost (Z : D[M]) :
      Function.Bijective (fun h : Z ⟶ UnitM => h ≫ (etaleDerivedTensorUnitIso M).inv) :=
    ⟨fun a b hab => by
        have h := congrArg (· ≫ (etaleDerivedTensorUnitIso M).hom) hab
        simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using h,
     fun b => ⟨b ≫ (etaleDerivedTensorUnitIso M).hom, by
        simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩⟩
  have hProp : ∀ (tr : SchemeNodalTraceFamily.{0}) (htr : IsNormalizedSchemeTraceFamily tr)
      (sys : NodalTraceDescentSystem tr) (hc : hasAffineNodalSchemeCharts π)
      (V : SheafOfModules.{1} (Oet[U])),
      SheafOfModules.isFiniteLocallyFree (Oet[U]) V →
      Function.Bijective (fun g :
        (DerivedCategory.singleFunctor (Mod[U]) (-1)).obj V ⟶
          (DerivedCategory.singleFunctor (Mod[U]) (-1)).obj
            (NodalTraceDescentSystem.descent (tr := tr) sys π hU hM hc).data.line =>
        R.map g ≫ ((NodalTraceDescentSystem.descent (tr := tr) sys π hU hM hc).data.trace ≫
          (etaleDerivedTensorUnitIso M).inv)) := by
    intro tr htr sys hc V hV
    rcases HodgeAtoms.representableNodalDualityDescentCore π _s hU hM hUcompact hMcompact
      hUdiagonal hMdiagonal hproper hflat hfp hscheme hfibres hc tr htr sys V hV with
      ⟨_, _, _, _, _, _, _, _, hDelta, _⟩
    have hb := traceProperty_shift_of_isIso_delta (X := U) (S := M) π hU hM
      (NodalTraceDescentSystem.descent (tr := tr) sys π hU hM hc).data V hV hDelta hAdd
    have hEq : (fun g : (DerivedCategory.singleFunctor (Mod[U]) (-1)).obj V ⟶ _ =>
          R.map g ≫ ((NodalTraceDescentSystem.descent (tr := tr) sys π hU hM hc).data.trace ≫
            (etaleDerivedTensorUnitIso M).inv)) =
        (fun h : _ ⟶ UnitM => h ≫ (etaleDerivedTensorUnitIso M).inv) ∘
        (fun g : (DerivedCategory.singleFunctor (Mod[U]) (-1)).obj V ⟶ _ =>
          R.map g ≫ (NodalTraceDescentSystem.descent (tr := tr) sys π hU hM hc).data.trace) := by
      funext g; simp only [Function.comp_apply, Category.assoc]
    rw [hEq]
    exact (hpost _).comp hb
  exact tracePairIso_of_two R τ₁ τ₂
    (hProp tr₁ htr₁ system₁ hc₁ D₁.line hV₁) (hProp tr₁ htr₁ system₁ hc₁ D₂.line hV₂)
    (hProp tr₂ htr₂ system₂ hc₂ D₁.line hV₁) (hProp tr₂ htr₂ system₂ hc₂ D₂.line hV₂)

end HodgeAtoms.Stack
