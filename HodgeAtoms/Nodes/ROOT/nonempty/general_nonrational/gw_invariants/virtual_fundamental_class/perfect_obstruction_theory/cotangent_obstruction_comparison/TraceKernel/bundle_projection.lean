module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.nodal_projection_formula_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.bundle_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.nodal_scheme_charts_proper_flat_fp

public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Oet" X => ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))
local notation "Ret" X => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X

/-- Projection for degree-zero vector bundles along representable nodal curves. -/
theorem nodalBundleProjectionIso {U M : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom U M)
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    (hc : HodgeAtoms.hasAffineNodalSchemeCharts π)
    (N : DifferentialStackModules U)
    (hN : SheafOfModules.isFiniteLocallyFree (Oet U) N)
    (V : DerivedCategory.{1} (Mod[U]))
    (e : V ≅ (DerivedCategory.singleFunctor (Mod[U]) 0).obj N)
    (K : DerivedCategory.{1} (DifferentialStackModules M))
    (hKle : ∃ n : ℤ, DerivedCategory.IsLE K n)
    (hKqc : ∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj K).IsQuasicoherent) :
    IsIso ((CategoryTheory.Sheaf.canonicalProjectionMorphism
      (structureSheafCommRing M.toSchPseudofunctor)
      (structureSheafCommRing U.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism π hM hU)).1
      V K) := by
  classical
  have hrep : IsRepresentableWith (fun _ _ _ => True) π := by
    obtain ⟨hX, hS, h⟩ := (isRepresentableWith_iff π).mp
      (nodalSchemeCharts_proper_flat_fp π hU hM hc).2
    exact (isRepresentableWith_iff π).mpr ⟨hX, hS, fun T t => ⟨(h T t).choose, trivial⟩⟩
  let φ := inducedEtaleRingedToposMorphism π hM hU
  have hnat := (canonicalProjectionMorphism.{1} _ _ φ).2.2.1 e.hom K
  suffices h : IsIso ((canonicalProjectionMorphism.{1} _ _ φ).1
      ((DerivedCategory.singleFunctor (Mod[U]) 0).obj N) K) from
    IsIso.of_isIso_fac_right hnat
  obtain ⟨W, a, het, hsurj⟩ := hM.exists_etale_atlas
  refine dmStack_etaleDerived_isIso_of_atlasRefinement hM a het hsurj
    ((CategoryTheory.Sheaf.canonicalProjectionMorphism
      (structureSheafCommRing M.toSchPseudofunctor)
      (structureSheafCommRing U.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism π hM hU)).1
      ((DerivedCategory.singleFunctor (DifferentialStackModules U) 0).obj N) K) ?_
  intro x
  obtain ⟨U', r, haff, hEt, ⟨y, hry⟩, ⟨α⟩⟩ := (hasAffineNodalSchemeCharts_iff π).mp hc W a x
  have hEtMap : IsRepresentableWith (HoldsViaSome @Etale) (schemeStackMap r) := by
    have : Etale r := hEt
    exact schemeStackMap_representableEtale r
  have hEtTri : IsRepresentableWith (fun _ _ _ => True) ((schemeStackMap r).vcomp a) :=
    representable_trivial_of_etale (compositionRepresentableEtale _ _ hEtMap het)
  have htoBase : IsRepresentableWith (fun _ _ _ => True) U'.toBase :=
    isRepresentableWith_of_iso α hEtTri
  have htoBaseEt : IsRepresentableWith (HoldsViaSome @Etale) U'.toBase :=
    isRepresentableWith_of_iso α (compositionRepresentableEtale _ _ hEtMap het)
  refine ⟨U'.base, r, U'.toBase, hEt, ⟨y, hry⟩, ⟨α⟩, ?_⟩
  exact nodalBundleProjectionOnChart π hU hM hrep N hN K hKle hKqc U' htoBase htoBaseEt

end HodgeAtoms.Stack
