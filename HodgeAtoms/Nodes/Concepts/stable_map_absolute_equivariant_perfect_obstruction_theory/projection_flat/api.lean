module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.simplicial_lisse_module_extension
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite



public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.projection.api
import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_pullback_to_dm.simplicial_smooth_cotangent
import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech_public.smoothAtlasSplitPair.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.trace_property_shift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.triangulatedness
public noncomputable section
open CategoryTheory CategoryTheory.Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open CategoryTheory.Limits TauCeti.AlgebraicGeometry.Spaces
namespace HodgeAtoms.Stack

universe u
set_option backward.isDefEq.respectTransparency false
attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

theorem cechCorrectionSingle_of_flat
    {W U V Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (t : U ⟶ V) (p₁ p₂ : W ⟶ U) (d : U ⟶ W)
    (hd₁ : d ≫ p₁ = 𝟙 U) (hd₂ : d ≫ p₂ = 𝟙 U) (ht : p₁ ≫ t = p₂ ≫ t)
    (k : Y ⟶ U) (hs : ∀ n, smoothSpaceHom (p₁.app n))
    {C : Type (u+1)} [SmallCategory C] {J : GrothendieckTopology C}
    {R : Sheaf J CommRingCat.{u+1}}
    (ε : RingedToposMorphism R (SimplicialSpaceEtaleSite.structureSheaf Y))
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf R))]
    (hz : IsZero ((unboundedTotalDirectImage ε).obj ((DerivedCategory.singleFunctor _ 0).obj
      ((modulePullback _ _ (Ringed k)).obj ((modulePullback _ _ (Ringed d)).obj
        (sheafDifferentialPair (Ringed p₁).structureMap).1))))) :
    IsIso ((ringedToposTotalLeftPullback _ _ (Ringed k) ⋙ unboundedTotalDirectImage ε).map
      (DerivedCategory.Q.map (cechCotangentCochainSplit.toCotangent t p₁ p₂ d hd₁ hd₂ ht))) := by
  let L := ringedToposTotalLeftPullback _ _ (Ringed k)
  let G := unboundedTotalDirectImage ε
  obtain ⟨⟨hComm, hTri⟩, -, -⟩ := ringedToposTotalLeftPullback_structures _ _ (Ringed k)
  let : L.CommShift ℤ := hComm
  have : L.IsTriangulated := hTri
  obtain ⟨hAdd, hDer, hG⟩ := unboundedTotalDirectImage_isTriangulated ε
  let := hAdd
  let := hDer
  let A := (moduleDirectImage ε).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q
  let Z := HomologicalComplex.quasiIso (SheafOfModules.{u+1}
    (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf Y))) (ComplexShape.up ℤ)
  let : G.CommShift ℤ := Functor.IsRightDerivedFunctor.commShift
    (A.totalRightDerived DerivedCategory.Q Z) (A.totalRightDerivedUnit DerivedCategory.Q Z) Z ℤ
  have : G.IsTriangulated := ⟨fun T hT => hG.map_distinguished T hT⟩
  refine cechCorrectionProjection_isIso t p₁ p₂ d hd₁ hd₂ ht (L ⋙ G) ?_
  let M := (modulePullback _ _ (Ringed d)).obj (sheafDifferentialPair (Ringed p₁).structureMap).1
  have hm : _root_.Flat.{u+1} (SimplicialSpaceEtaleSite.structureSheaf U) M :=
    (modulePullback_preserves_flat _ _ (Ringed d)).1 _
      (simplicial_smooth_cotangent_comparison p₁ hs).2
  have : IsIso (ringedToposSinglePullbackComparison (Ringed k) 0 M) :=
    singlePullbackIsIsoOfFlat _ _ (Ringed k) M hm 0
  exact hz.of_iso (G.mapIso (asIso (ringedToposSinglePullbackComparison (Ringed k) 0 M)))

end HodgeAtoms.Stack
