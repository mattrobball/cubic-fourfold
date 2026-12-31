module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison
public import HodgeAtoms.Nodes.def.stack_layer.proper_stack_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_atlas_scheme_projection_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_atlas_scheme_projection_qcoh
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_atlas_scheme_projection_derived_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_atlas_scheme_projection_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_atlas_scheme_projection_mate_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u w

namespace HodgeAtoms.Stack

attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] _root_.Child1
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

local notation "Oet" X => ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

open Sheaf


/-- For a finite locally free source module `H`, the two direct-image complexes have
quasi-coherent cohomology and the atlas pullback of the canonical projection morphism is
an isomorphism. -/
theorem dmAtlasSchemeProjectionComparison_of_isFiniteLocallyFree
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
    (T : SmoothAtlas S.toSchPseudofunctor)
    [CompactSpace T.U] [QuasiSeparatedSpace T.U]
    (H : SheafOfModules.{u + 1} (Oet X))
    (hH : SheafOfModules.isFiniteLocallyFree (Oet X) H) (m : ℤ)
    (K : DerivedCategory.{u + 1} (SheafOfModules.{u + 1} (Oet S)))
    (_hK : ∃ n, K.IsLE n)
    (_hKqc : ∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj K).IsQuasicoherent) :
    let hT : IsDeligneMumford (schemeStack T.U) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T.U)
    let φ := inducedEtaleRingedToposMorphism f hS hX
    let Lφ := ringedToposTotalLeftPullback.{u + 1} _ _ φ
    let Lψ := dmStackDerivedPullback T.map hS hT
    let A := ((DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (Oet X)) 0).obj H)⟦m⟧
    let γ := (canonicalProjectionMorphism.{u + 1} _ _ φ).1
    let F := unboundedTotalDirectImage φ
    (∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj (F.obj A ⊗ K)).IsQuasicoherent) ∧
    (∀ i : ℤ,
      ((DerivedCategory.homologyFunctor _ i).obj (F.obj (A ⊗ Lφ.obj K))).IsQuasicoherent) ∧
    IsIso (Lψ.map (γ A K)) := by
  haveI : H.IsLocallyFree := hH.1
  have hqc := dmAtlasSchemeProjectionQcoh_of_isQuasicoherent f hX hS
    _Xdiagonal _Sdiagonal _hproper _hflat _hfp _hscheme H inferInstance m K _hK _hKqc
  refine ⟨hqc.1, hqc.2, ?_⟩
  exact dmAtlasSchemeProjectionIsIso_of_isFiniteLocallyFree f hX hS _Xcompact _Scompact
    _Xdiagonal _Sdiagonal _hproper _hflat _hfp _hscheme T H hH m K _hK _hKqc

/-- A qcqs scheme atlas identifies the base-changed projection map with the
scheme projection map and detects its local isomorphism. -/
@[blueprint "dm_atlas_scheme_projection_comparison"]
theorem dmAtlasSchemeProjectionComparison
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
    (T : SmoothAtlas S.toSchPseudofunctor)
    [CompactSpace T.U] [QuasiSeparatedSpace T.U]
    (H : SheafOfModules.{u + 1} (Oet X)) [TauCeti.SheafOfModules.IsInvertible (R := Oet X) H] (m : ℤ)
    (K : DerivedCategory.{u + 1} (SheafOfModules.{u + 1} (Oet S)))
    (_hK : ∃ n, K.IsLE n)
    (_hKqc : ∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj K).IsQuasicoherent) :
    let hT : IsDeligneMumford (schemeStack T.U) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T.U)
    let φ := inducedEtaleRingedToposMorphism f hS hX
    let Lφ := ringedToposTotalLeftPullback.{u + 1} _ _ φ
    let Lψ := dmStackDerivedPullback T.map hS hT
    let A := ((DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (Oet X)) 0).obj H)⟦m⟧
    let γ := (canonicalProjectionMorphism.{u + 1} _ _ φ).1
    let F := unboundedTotalDirectImage φ
    let P := twoFibreProductStack f T.map
    let p : StackInGroupoids.Hom P X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f T.map
    let q : StackInGroupoids.Hom P (schemeStack T.U) := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f T.map
    (∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj (F.obj A ⊗ K)).IsQuasicoherent) ∧
    (∀ i : ℤ,
      ((DerivedCategory.homologyFunctor _ i).obj (F.obj (A ⊗ Lφ.obj K))).IsQuasicoherent) ∧
    IsIso (Lψ.map (γ A K)) ∧
    ∃ (U : Scheme.{u})
      (e : Bicategory.Equivalence (schemeStack U).toSchPseudofunctor P.toSchPseudofunctor)
      (k : U ⟶ T.U)
      (a : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack U).toSchPseudofunctor) (G := (schemeStack T.U).toSchPseudofunctor))
        (e.hom.vcomp q) (schemeStackMap k))
      (hP : IsDeligneMumford P),
      CompactSpace U ∧ QuasiSeparatedSpace U ∧ IsProper k ∧ Flat k ∧ LocallyOfFinitePresentation k ∧
      let hU : IsDeligneMumford (schemeStack U) :=
        algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
      let π := inducedEtaleRingedToposMorphism p hX hP
      let ρ := inducedEtaleRingedToposMorphism q hT hP
      let i := inducedEtaleRingedToposMorphism e.hom hP hU
      let ν := inducedEtaleRingedToposMorphism (schemeStackMap k) hT hU
      let Lπ := ringedToposTotalLeftPullback.{u + 1} _ _ π
      let Lρ := ringedToposTotalLeftPullback.{u + 1} _ _ ρ
      let Li := ringedToposTotalLeftPullback.{u + 1} _ _ i
      let Lν := ringedToposTotalLeftPullback.{u + 1} _ _ ν
      let γρ := (canonicalProjectionMorphism.{u + 1} _ _ ρ).1
      let γν := (canonicalProjectionMorphism.{u + 1} _ _ ν).1
      letI : Li.Braided := pullback_symmetric_monoidal _ _ i
      let α := dmEtaleDerivedTriangleComparison q e.hom (schemeStackMap k) a hP hT hU
      let β := mateEquiv (derivedPullbackDirectImageAdjunction _ _ ρ).derivedAdj
        (derivedPullbackDirectImageAdjunction _ _ ν).derivedAdj
        ((Functor.leftUnitor Lν).hom ≫ α.inv)
      (Li).IsEquivalence ∧
      (∀ B, IsIso (β.app B)) ∧
      (∃ H_U : SheafOfModules.{u + 1} (Oet (schemeStack U)),
        TauCeti.SheafOfModules.IsInvertible (R := Oet (schemeStack U)) H_U ∧
        Nonempty (Li.obj (Lπ.obj A) ≅ ((DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (Oet (schemeStack U))) 0).obj H_U)⟦m⟧)) ∧
      ∀ (B : DerivedCategory.{u + 1} (SheafOfModules.{u + 1} (Oet (P)))) (J : DerivedCategory.{u + 1} (SheafOfModules.{u + 1} (Oet (schemeStack T.U)))),
        γρ B J ≫ β.app (B ⊗ Lρ.obj J) ≫
          (unboundedTotalDirectImage ν).map ((Functor.Monoidal.μIso Li B (Lρ.obj J)).inv ≫
            tensorHom (𝟙 (Li.obj B)) (α.hom.app J)) =
        tensorHom (β.app B) (𝟙 J) ≫ γν (Li.obj B) J := by
  have hqc := dmAtlasSchemeProjectionQcoh f hX hS
    _Xdiagonal _Sdiagonal _hproper _hflat _hfp _hscheme H m K _hK _hKqc
  obtain ⟨U, e, k, a, hP, hgeom⟩ := dmAtlasSchemeProjectionGeometry f hX hS
    _Xcompact _Scompact _Xdiagonal _Sdiagonal _hproper _hflat _hfp _hscheme T
  rcases hgeom with ⟨hUcompact, hUqs, hkProper, hkFlat, hkfp⟩
  refine ⟨hqc.1, hqc.2, ?_, ?_⟩
  · exact dmAtlasSchemeProjectionIsIso f hX hS _Xcompact _Scompact
      _Xdiagonal _Sdiagonal _hproper _hflat _hfp _hscheme T H m K _hK _hKqc
  · refine ⟨U, e, k, a, hP, hUcompact, hUqs, hkProper, hkFlat, hkfp, ?_⟩
    have hcomparison := dmAtlasSchemeProjectionDerivedComparison f hX hS T H m
      U e k a hP
    refine ⟨hcomparison.1, hcomparison.2.1, hcomparison.2.2, ?_⟩
    exact dmAtlasSchemeProjectionMateSquare f hX hS T U e k a hP

end HodgeAtoms.Stack
