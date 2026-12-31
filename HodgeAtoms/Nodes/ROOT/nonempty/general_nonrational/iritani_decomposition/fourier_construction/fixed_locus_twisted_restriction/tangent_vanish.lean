module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_stable_map_absolute_obstruction_arrow
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.degreeEvaluationOver
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import StacksFrontier.AlgebraicGeometry.Smooth.CotangentSheafScheme
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pullback_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tangent_point

public section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
local notation "S" => Spec (CommRingCat.of ℂ)
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- If the pullback of the tangent bundle along each stable map in the image of `G` has no first
cohomology, the absolute obstruction complex pulled back to `G` has no homology in degree
minus one. -/
@[blueprint "HodgeAtoms.stableMap_pullback_negOne_isZero"]
theorem stableMap_pullback_negOne_isZero (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    {G : StackOver S} (hG : IsSeparatedDMFiniteType G)
    (hM : IsDeligneMumford (stableMapDMRealization Y n β).X)
    (hS : IsAlgebraicStack (schemeStack S))
    (E : RelativePerfectObstructionTheory (stableMapDMRealization Y n β).toBase hM hS)
    (hE : IsStableMapAbsoluteObstructionArrow Y n β hM hS E)
    (u : StackOver.Hom G (stableMapDMRealization Y n β))
    (h : ∀ (v : (G.X.toSchPseudofunctor.obj ⟨op S⟩ : Type _))
      (x : letI := degreeStableMapProperty_isClosed Y n β
        (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk (𝟙 S))⟩),
      Nonempty ((u.left.app ⟨op S⟩).toFunctor.obj v ≅
        (inclFibre (F := letI := degreeStableMapProperty_isClosed Y n β
          (degreeStableMapProperty Y n β).fullsubcategory) S (𝟙 S)).obj x) →
      ∀ Tan : FiniteLocallyFreeSheaf Y.scheme,
      Nonempty (Tan.dual.obj ≅ Stacks.Smooth.cotangentSheaf Y.structureMap) →
      Subsingleton (Scheme.Modules.Cohomology ((Scheme.Modules.pullback
        (x.obj.of.obj.map ≫ Limits.pullback.fst Y.structureMap (𝟙 S))).obj Tan.obj) 1)) :
    Limits.IsZero ((DerivedCategory.homologyFunctor _ (-1)).obj
      ((dmStackDerivedPullback u.left hM hG.1).obj (DerivedCategory.Q.obj E.resolution))) :=
  obstruction_pullback_negOne_of_points hG hM hS E u fun p v ⟨i⟩ =>
    stableMap_point_negOne_isZero Y n β hM hS E hE p fun x ⟨j⟩ => h v x ⟨i.symm ≪≫ j⟩

end HodgeAtoms
