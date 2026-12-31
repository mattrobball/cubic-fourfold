module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_pullback_to_dm
public import HodgeAtoms.Nodes.Concepts.simplicial_lisse_module_extension
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.point_data
public import StacksFrontier.CategoryTheory.Sites.Point.ModuleStalkDerived
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.two_term.api
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.dimension_chart_exists
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.point_map
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.differential_rank
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.dimension_difference
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.cotangent_split
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.flat_stalk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_module_pullback_conservative.relativeCotangentAugmentation_stalkFaithfullyFlat.local_rings
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.mappingCocone_single_zero_map_terms
import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech_public.smoothAtlasSplitPair.api
import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech_public.smoothRelativeCotangentOnCech.api
import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_pullback_to_dm.levelwise_smooth
import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_pullback_to_dm.simplicial_smooth_cotangent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.isFiniteLocallyFree_flat

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "SchemeMap" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

attribute [local instance] cechSiteHasDerivedCategory

/-- Let `B` be smooth of dimension `d` over `ℂ` and `g : X ⟶ B` a map from a Deligne-Mumford stack.
At every site point `q` lying over a geometric point `ξ` of the lowest level of the Cech nerve of
the etale chart of `X`, the stalk of the pulled back cotangent model of `B` is a complex of finite free modules
in degrees `0` and `1` with rank difference `d`, and the stalk ring is not zero. -/
theorem stalk_smoothRelativeCotangentOnCech_at_point
    {X : StackInGroupoids.{0}} {B : StackOver (Spec (CommRingCat.of ℂ))} {d : ℤ}
    (hsm : SmoothAlgebraicStackOfDimension B d)
    (g : StackInGroupoids.Hom X B.X)
    (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B.X)
    (hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of ℂ))))
    (pG : RelativeDmCotangentPresentation g)
    (aS : SmoothAtlas (schemeStack (Spec (CommRingCat.of ℂ))).toSchPseudofunctor)
    (k : pG.base.U ⟶ aS.U) (comm : SchemeMap k ≫ aS.map ≅ pG.base.map ≫ B.toBase)
    (hlift : IsSmoothAtlasLift B.toBase aS pG.base k comm)
    (n : SemiSimplexCategoryᵒᵖ) (hn : n.unop.len = 0) {K : Type} [Field K] [IsAlgClosed K]
    (ξ : AlgSpace.ofScheme.obj (Spec (CommRingCat.of K)) ⟶
      (representedSmoothCech X hX.isAlgebraicStack pG.source).obj n)
    (q : (SimplicialSpaceEtaleSite.topology
      (representedSmoothCech X hX.isAlgebraicStack pG.source)).Point)
    (hq : IsTotalSitePointOver q n ξ)
    (hlev : ∀ Z : SimplicialSpaceEtaleSite (representedSmoothCech X hX.isAlgebraicStack pG.source),
      Nonempty (q.fiber.obj Z) → Z.obj.right.unop.len ≤ n.unop.len) :
    Nontrivial ((q.presheafFiber (A := CommRingCat.{1})).obj (SimplicialSpaceEtaleSite.structureSheaf
      (representedSmoothCech X hX.isAlgebraicStack pG.source)).obj) ∧
    ∀ [HasDerivedCategory.{1} (ModuleCat.{1} ((q.presheafFiber (A := CommRingCat.{1})).obj
      (SimplicialSpaceEtaleSite.structureSheaf
        (representedSmoothCech X hX.isAlgebraicStack pG.source)).obj))],
    ∃ (r₁ r₂ : ℕ) (F : CochainComplex (ModuleCat.{1} ((q.presheafFiber (A := CommRingCat.{1})).obj
        (SimplicialSpaceEtaleSite.structureSheaf
          (representedSmoothCech X hX.isAlgebraicStack pG.source)).obj)) ℤ),
      (r₁ : ℤ) - r₂ = d ∧
      Nonempty (F.X 0 ≅ ModuleCat.of _ (ULift.{1} (Fin r₁) →
        (q.presheafFiber (A := CommRingCat.{1})).obj (SimplicialSpaceEtaleSite.structureSheaf
          (representedSmoothCech X hX.isAlgebraicStack pG.source)).obj)) ∧
      Nonempty (F.X 1 ≅ ModuleCat.of _ (ULift.{1} (Fin r₂) →
        (q.presheafFiber (A := CommRingCat.{1})).obj (SimplicialSpaceEtaleSite.structureSheaf
          (representedSmoothCech X hX.isAlgebraicStack pG.source)).obj)) ∧
      (∀ i, i ≠ 0 → i ≠ 1 → IsZero (F.X i)) ∧
      Nonempty ((Stacks.derivedModuleFiber q _).obj
        ((Sheaf.ringedToposTotalLeftPullback _ _ (Ringed (presentationCechMap hX hB pG))).obj
          (DerivedCategory.Q.obj
            (smoothRelativeCotangentOnCech B.toBase hB hS aS pG.base k comm))) ≅
        DerivedCategory.Q.obj F) := by
  have hSeq : hS = schemeStack_isAlgebraicStack _ := Subsingleton.elim _ _
  subst hSeq
  let P := smoothAtlasSplitPair B.toBase hB (schemeStack_isAlgebraicStack _) aS pG.base k comm
  let t := smoothAtlasCechMap B.toBase hB (schemeStack_isAlgebraicStack _) aS pG.base k comm
  have htS : ∀ n, smoothSpaceHom (t.app n) :=
    smoothAtlasCechMap_smooth B.toBase hB hsm.2.1 aS pG.base k comm hlift
  have hpS : ∀ n, smoothSpaceHom (P.p₁.app n) :=
    smoothAtlasSplitPair_p1_smooth B.toBase hB _ aS pG.base k comm hlift
  let a := presentationCechMap hX hB pG
  obtain ⟨p, hpξ, hlev1, hpN⟩ := exists_point_map_modulePullback_free a q
  obtain ⟨p', hpξ', hlev2, hpN'⟩ := exists_point_map_modulePullback_free P.d p
  have h1 := hpξ n K ξ hq
  have h2 := hpξ' n K _ h1
  obtain ⟨r₁, ⟨c₁⟩⟩ := exists_spaceHomDimensionChart (t.app n) (htS n) (ξ ≫ a.app n)
  obtain ⟨r₂, ⟨c₂⟩⟩ := exists_spaceHomDimensionChart (P.p₁.app n) (hpS n)
    ((ξ ≫ a.app n) ≫ P.d.app n)
  have f₁ := hpN _ r₁ (stalk_sheafDifferentialPair_free_of_chart t p n _ h1 (hlev1 _ hlev) r₁ c₁)
  have f₂ := hpN _ r₂ (hpN' _ r₂ (stalk_sheafDifferentialPair_free_of_chart P.p₁ p' n _ h2 (hlev2 _ (hlev1 _ hlev)) r₂ c₂))
  refine ⟨(relativeCotangentAugmentation_stalkRings_local hX.isAlgebraicStack
    (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) pG.source hX q).2.toNontrivial, ?_⟩
  intro _
  obtain ⟨F, h0, h1', hz, hF⟩ := exists_stalk_cechCotangentCochainSplit a t P.p₁ P.p₂ P.d
    P.hd₁ P.hd₂ P.ht htS hpS q r₁ r₂ f₁ f₂
  refine ⟨r₁, r₂, F, relativeDimension_sub_eq_of_smoothAlgebraicStackOfDimension hsm hB _ aS
    pG.base k comm hlift n hn _ r₁ r₂ c₁ c₂, h0, h1', hz, ?_⟩
  rw [smoothRelativeCotangentOnCech_eq]
  exact hF

end HodgeAtoms.Stack
