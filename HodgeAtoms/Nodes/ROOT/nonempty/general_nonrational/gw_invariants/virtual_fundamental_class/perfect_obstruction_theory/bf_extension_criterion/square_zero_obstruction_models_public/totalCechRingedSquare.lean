module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models.totalCechSquare_comm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.stack_identity_representable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.has_right_derived
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import TauCeti.CategoryTheory.Sites.CommRingCat
public import TauCeti.CategoryTheory.Sites.Continuous

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open Opposite
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u





set_option quotPrecheck false in
local notation "Rep" T:max => (schemeStack T).toSchPseudofunctor


namespace RelativeDmCotangentPresentationMap

variable {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor} {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {A' : RelativeDmCotangentPresentation f'}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor} {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e : g ≫ f ≅ f' ≫ h}
    (P : RelativeDmCotangentPresentationMap A A' g h e)

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The total Čech ringed square uses smooth atlases on the four algebraic stacks. -/
theorem totalCechRingedSquare (hX : IsAlgebraicStack X) (hX' : IsAlgebraicStack X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S') :
    let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
    let idX' : X'.toSchPseudofunctor ⟶ X'.toSchPseudofunctor := 𝟙 _
    let idS : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
    let idS' : S'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor := 𝟙 _
    let hId := stackIdentity_isRepresentable X
    let hId' := stackIdentity_isRepresentable X'
    let hIdS := stackIdentity_isRepresentable S
    let hIdS' := stackIdentity_isRepresentable S'
    let cell : g ≫ idX ≅ idX' ≫ g :=
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g).symm
    let cellS : h ≫ idS ≅ idS' ≫ h :=
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) h).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) h).symm
    let cellF : f ≫ idS ≅ idX ≫ f :=
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm
    let cellF' : f' ≫ idS' ≅ idX' ≫ f' :=
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').symm
    let p := relativeCechSquareSourceMap hX hX'
      idX idX' hId hId' g g cell A.source A'.source P.sourceMap P.sourceComm
    let q := relativeCechSquareSourceMap hS hS' idS idS' hIdS hIdS' h h cellS
      A.base A'.base P.baseMap P.baseComm
    let d := relativeCechSquareSourceMap hS hX idS idX
      hIdS hId f f cellF A.base A.source A.chartMap A.chartComm
    let d' := relativeCechSquareSourceMap hS' hX' idS' idX'
      hIdS' hId' f' f' cellF' A'.base A'.source A'.chartMap A'.chartComm
    ∃ (w : p ≫ d = d' ≫ q)
        (δ : Sheaf.RingedToposMorphism.Iso ((Ringed d).comp (Ringed p))
          ((Ringed q).comp (Ringed d'))),
        δ.toGeometricIso.beta = @Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
          (SimplicialSpaceEtaleSite.pullbackFunctorCompIso d p) (Type (u + 1)) _
          (SimplicialSpaceEtaleSite.topology _)
          (SimplicialSpaceEtaleSite.topology _)
          (SimplicialSpaceEtaleSite.topology _)
          (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d).1
          (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism p).1
          (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism (p ≫ d)).1 ≪≫
          eqToIso (congrArg (fun m => (Ringed m).geometric.R) w) ≪≫
          (@Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
            (SimplicialSpaceEtaleSite.pullbackFunctorCompIso q d') (Type (u + 1)) _
            (SimplicialSpaceEtaleSite.topology _)
            (SimplicialSpaceEtaleSite.topology _)
            (SimplicialSpaceEtaleSite.topology _)
            (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism q).1
            (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d').1
            (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism (d' ≫ q)).1).symm := by
  intro idX idX' idS idS' hId hId' hIdS hIdS' cell cellS cellF cellF' p q d d'
  have w : p ≫ d = d' ≫ q := by
    simpa [smoothAtlasCechMap, p, q, d, d'] using
      (totalCechSquare_comm hX hX' hS hS'
        A.source A'.source A.base A'.base
        P.sourceMap P.baseMap P.sourceComm P.baseComm
        A.chartMap A'.chartMap A.chartComm A'.chartComm P.chartsComm P.coherent)
  obtain ⟨δ, hδ⟩ := SimplicialSpaceEtaleSite.ringedToposMorphism_square_iso d p q d' w
  exact ⟨w, δ, hδ⟩


end RelativeDmCotangentPresentationMap










section

universe w












end





section RingedIsoHelpers

universe w




end RingedIsoHelpers









section

universe w




end

section




end




section DerivedDifference




end DerivedDifference

section TopDegreePullback

universe w






end TopDegreePullback





section DmDiagonal







end DmDiagonal

section BaseChangedLiftingProblem
















end BaseChangedLiftingProblem

end HodgeAtoms.Stack
