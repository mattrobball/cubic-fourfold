module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation
public import HodgeAtoms.Nodes.Concepts.lisse_etale_relative_cotangent_public.representedSmoothCech
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex_public.cotangentCochainComplexOfSheafMap
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.stack_identity_representable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_qcoh_affine_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_cech_level_cotangent_qcoh_affine

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Bicategory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "DiagramX" X:max hX:max a:max =>
  representedSmoothCech X (IsDeligneMumford.isAlgebraicStack hX) a

local notation "DiagramS" S:max hS:max a:max =>
  representedSmoothCech S hS a

local notation "SpaceMap" m:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom m : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)

/-- At each Čech level of a compatible presentation, every cohomology sheaf of
the small étale cotangent complex of the level map `d_k` of algebraic spaces is
quasi-coherent on the small étale site of the degree-`k` source space. -/
@[blueprint "relative_dm_cotangent_cech_level_cotangent_qcoh"]
theorem relativeDmCotangentCechLevel_cotangent_isQuasicoherent
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (A : RelativeDmCotangentPresentation f) (hX : IsDeligneMumford X)
    (hS : IsAlgebraicStack S)
    (i : ℤ) (k : SemiSimplexCategoryᵒᵖ)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf
      (structureSheafCommRing
        (ofAlgSpace ((DiagramX X hX A.source).obj k)).toSchPseudofunctor)))] :
    let cellF := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm
    let d := relativeCechSquareSourceMap hS hX.isAlgebraicStack
      (𝟙 S.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable X) f f cellF
      A.base A.source A.chartMap A.chartComm
    let dk : (ofAlgSpace ((DiagramX X hX A.source).obj k)).toSchPseudofunctor ⟶
        (ofAlgSpace ((DiagramS S hS A.base).obj k)).toSchPseudofunctor := SpaceMap (d.app k)
    SheafOfModules.isQuasicoherent (ringCatSheaf
        (structureSheafCommRing
          (ofAlgSpace ((DiagramX X hX A.source).obj k)).toSchPseudofunctor))
      ((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) i).obj
        (ringedToposCotangentComplex.{u + 1}
          (inducedEtaleRingedToposMorphism dk
            (algebraicSpace_isDeligneMumford _)
            (algebraicSpace_isDeligneMumford _)))) := by
  intro cellF d dk
  exact relativeDmCotangent_qcoherent_of_affineEtaleRestrictions
    (ofAlgSpace ((DiagramX X hX A.source).obj k))
    (algebraicSpace_isDeligneMumford _) _
    (fun U hU => relativeDmCotangentCechLevel_cotangent_isQuasicoherent_affine
      A hX hS i k U hU)

end HodgeAtoms.Stack
