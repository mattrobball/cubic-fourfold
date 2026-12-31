module
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_atlas_scheme_projection_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_quasicompact_quasiseparated_smooth_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_smooth_atlas_derived_pullback_conservative
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_public.smallSheafModuleDerivedCategory_dm_derived_base_change_compa
public import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.FinitePresentation

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u w

namespace HodgeAtoms

open HodgeAtoms.Stack

attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] _root_.Child1
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1600000

local notation "Oet" X => ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

open Sheaf

/-- The canonical projection morphism for a shifted finite locally free sheaf and a
bounded-above quasi-coherent complex is an isomorphism. -/
theorem representableProjection_isIso_of_isFiniteLocallyFree
    {X S : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (_Xcompact : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology X))
    (_Scompact : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology S))
    (_Xdiagonal : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal X)
    (_Sdiagonal : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal S)
    (_hproper : IsProperStack f)
    (_hflat : IsRepresentableWith (HoldsViaSome @Flat) f)
    (_hfp : IsRepresentableWith (HoldsViaSome @LocallyOfFinitePresentation) f)
    (_hscheme : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) S),
      ∃ (R : SpaceRep f t) (U : Scheme.{u}), Nonempty (R.space ≅ yoneda.obj U))
    (H : SheafOfModules.{u + 1} (Oet X))
    (hH : SheafOfModules.isFiniteLocallyFree (Oet X) H) (m : ℤ)
    (K : DerivedCategory.{u + 1} (SheafOfModules.{u + 1} (Oet S)))
    (_hK : ∃ n, K.IsLE n)
    (_hKqc : ∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj K).IsQuasicoherent) :
    let φ := inducedEtaleRingedToposMorphism f hS hX
    let A := ((DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (Oet X)) 0).obj H)⟦m⟧
    let projection := canonicalProjectionMorphism.{u + 1} _ _ φ
    let γ := projection.1
    IsIso (γ A K) := by
  intro φ A projection γ
  obtain ⟨T, hCompact, hSeparated⟩ :=
    dmQuasicompactQuasiseparatedSmoothAtlas S hS _Scompact
  have : CompactSpace T.U := hCompact
  have : QuasiSeparatedSpace T.U := hSeparated
  have hlocal := dmAtlasSchemeProjectionComparison_of_isFiniteLocallyFree f hX hS
    _Xcompact _Scompact _Xdiagonal _Sdiagonal _hproper _hflat _hfp _hscheme T H hH m K _hK _hKqc
  dsimp only [γ, projection, A, φ]
  apply dmSmoothAtlasDerivedPullbackConservative hS T hlocal.1 hlocal.2.1
  exact hlocal.2.2

/-- The canonical projection morphism for a shifted invertible sheaf and a
bounded-above quasi-coherent complex is an isomorphism. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent"]
theorem representableProjectionDescent
    {X S : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (_Xcompact : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology X))
    (_Scompact : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology S))
    (_Xdiagonal : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal X)
    (_Sdiagonal : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal S)
    (_hproper : IsProperStack f)
    (_hflat : IsRepresentableWith (HoldsViaSome @Flat) f)
    (_hfp : IsRepresentableWith (HoldsViaSome @LocallyOfFinitePresentation) f)
    (_hscheme : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) S),
      ∃ (R : SpaceRep f t) (U : Scheme.{u}), Nonempty (R.space ≅ yoneda.obj U))
    (H : SheafOfModules.{u + 1} (Oet X)) [TauCeti.SheafOfModules.IsInvertible (R := Oet X) H] (m : ℤ)
    (K : DerivedCategory.{u + 1} (SheafOfModules.{u + 1} (Oet S)))
    (_hK : ∃ n, K.IsLE n)
    (_hKqc : ∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj K).IsQuasicoherent) :
    let φ := inducedEtaleRingedToposMorphism f hS hX
    let F := unboundedTotalDirectImage φ
    let L := ringedToposTotalLeftPullback _ _ φ
    let shiftLine := DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (Oet X)) 0 ⋙
      shiftFunctor (DerivedCategory (SheafOfModules.{u + 1} (Oet X))) m
    let A := ((DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (Oet X)) 0).obj H)⟦m⟧
    let projection := canonicalProjectionMorphism.{u + 1} _ _ φ
    let γ := projection.1
    IsIso (γ A K) ∧
    (∀ {K' : DerivedCategory.{u + 1} (SheafOfModules.{u + 1} (Oet S))} (a : K ⟶ K'),
      γ A K ≫ F.map (tensorHom (𝟙 A) (L.map a)) =
        tensorHom (𝟙 (F.obj A)) a ≫ γ A K') ∧
    (∀ (H' : SheafOfModules.{u + 1} (Oet X)),
      TauCeti.SheafOfModules.IsInvertible (R := Oet X) H' → ∀ (a : H ≅ H'),
      γ A K ≫ F.map (tensorHom (shiftLine.map a.hom) (𝟙 (L.obj K))) =
        tensorHom (F.map (shiftLine.map a.hom)) (𝟙 K) ≫ γ (shiftLine.obj H') K) := by
  intro φ F L shiftLine A projection γ
  refine ⟨?_, fun a => projection.2.2.2 A a, ?_⟩
  · exact representableProjection_isIso_of_isFiniteLocallyFree f hX hS _Xcompact _Scompact
      _Xdiagonal _Sdiagonal _hproper _hflat _hfp _hscheme H ⟨inferInstance, inferInstance⟩ m K
      _hK _hKqc
  · intro H' _ a
    exact projection.2.2.1 (shiftLine.map a.hom) K

end HodgeAtoms
