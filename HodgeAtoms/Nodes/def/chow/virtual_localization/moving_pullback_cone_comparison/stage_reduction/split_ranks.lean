module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.HasRanks
public import HodgeAtoms.Nodes.«def».stack_layer.geometric_point
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_dual
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_split_obstruction_restriction
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.lies_over
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.stage_reduction.split_ranks.module_ranks
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.stage_reduction.split_ranks.stalk_module
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.stage_reduction.split_ranks.stalk_ring_field
import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_split_obstruction_restriction.api
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.triangle_stalk
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.base_bundle
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.restrict_scalars_cancel_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.geometric_point_etale_point_exists
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_open_restriction_cone_witness.geometry
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dm_stack_derived_pullback_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
import StacksFrontier.Homology.DerivedCategory.LocallySmall

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option autoImplicit false
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- The étale module of a vector bundle of rank `r`, over the sheaf of commutative rings, has rank
`r`. -/
theorem etaleModuleHasRank_restrictScalars_toEtale {W : StackInGroupoids.{0}}
    (hW : IsDeligneMumford W) (N : StackFiniteLocallyFreeModule W) (r : ℕ)
    (hN : ∀ (x : W.toSchPseudofunctor.CoGrothendieck) (t : x.base), (N.pullback x).rank t = r) :
    EtaleModuleHasRank ((SheafOfModules.restrictScalars (structureSheafComparison W).inv).obj
      ((SheafOfModules.restrictScalars (structureSheafComparison W).hom).obj
        (stackFiniteLocallyFree_toEtale N))) r := by
  obtain ⟨e, -⟩ := sheafOfModules_restrictScalars_cancel_iso (structureSheafComparison W).symm
    (stackFiniteLocallyFree_toEtale N)
  exact etaleModuleHasRank_of_iso e.symm (stackFiniteLocallyFree_toEtale_hasRank hW N r hN)

/-- If the restriction of an obstruction theory `E` to a nonempty stack splits with fixed part `E'`
and moving part `N₁^∨ ⟶ N₀^∨`, then the virtual rank of `E` is that of `E'` plus the rank of `N₀`
minus the rank of `N₁`. -/
theorem IsSplitObstructionRestriction.virtualRank_eq {W M B B' F₀ : StackInGroupoids.{0}}
    {hW : IsDeligneMumford W} {hM : IsDeligneMumford M} {hB : IsAlgebraicStack B}
    {hB' : IsAlgebraicStack B'} {w : StackInGroupoids.Hom W M} {p : StackInGroupoids.Hom M B}
    {q : StackInGroupoids.Hom W B'} {r : StackInGroupoids.Hom B' B}
    {e : (w ≫ p : W.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅ q ≫ r}
    {E : RelativePerfectObstructionTheory p hM hB}
    {E' : RelativePerfectObstructionTheory q hW hB'}
    (pW : StackInGroupoids.Hom W F₀) (N₀ : StackFiniteLocallyFreeModule F₀)
    (N₁ : StackFiniteLocallyFreeModule W)
    (h : IsSplitObstructionRestriction hW hM hB hB' w p q r e E E'
      ((SheafOfModules.restrictScalars (structureSheafComparison W).hom).obj
        (stackFiniteLocallyFree_toEtale
          (stackFiniteLocallyFree_pullback pW (stackFiniteLocallyFree_dual N₀))))
      ((SheafOfModules.restrictScalars (structureSheafComparison W).hom).obj
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N₁))))
    (hpt : Nonempty (GeometricPoint W)) {r₁ r₀ t₁ t₀ c₀ c₁ : ℕ}
    (hE : E.HasRanks r₁ r₀) (hE' : E'.HasRanks t₁ t₀)
    (hN₀ : ∀ (x : F₀.toSchPseudofunctor.CoGrothendieck) (t : x.base), (N₀.pullback x).rank t = c₀)
    (hN₁ : ∀ (x : W.toSchPseudofunctor.CoGrothendieck) (t : x.base), (N₁.pullback x).rank t = c₁) :
    (r₀ : ℤ) - r₁ - c₀ = t₀ - t₁ - c₁ := by
  obtain ⟨K, u, v, d, hT, σ, -⟩ := (isSplitObstructionRestriction_iff _ _ _ _ _ _ _ _ _ _ _ _ _).1 h
  obtain ⟨x⟩ := hpt
  let _ := x.instField
  let _ := x.instIsAlgClosed
  have hT0 : IsDeligneMumford (schemeStack (Spec (CommRingCat.of x.K))) := schemeStack_isDeligneMumford _
  obtain ⟨y, hy⟩ := exists_point_geometricPointEtaleFiber hT0
    (𝟙 (schemeStack (Spec (CommRingCat.of x.K))).toSchPseudofunctor)
  let S := structureSheafCommRing (schemeStack (Spec (CommRingCat.of x.K))).toSchPseudofunctor
  have hnt : Nontrivial ((y.presheafFiber (A := CommRingCat.{1})).obj S.obj) :=
    (isField_stalkRing_specField y hy).nontrivial
  let _ : HasDerivedCategory.{1} (ModuleCat.{1} ((y.presheafFiber (A := CommRingCat.{1})).obj
    S.obj)) := Stacks.ModuleCat.hasDerivedCategory
  let φW := inducedEtaleRingedToposMorphism x.point hW hT0
  let φM := inducedEtaleRingedToposMorphism (x.point.vcomp w) hM hT0
  let L := dmStackDerivedPullback x.point hW hT0
  obtain ⟨⟨hComm, hTri⟩, -⟩ := dmStackDerivedPullback_isTriangulated_isLE x.point hW hT0
  let _ : L.CommShift ℤ := hComm
  have : L.IsTriangulated := hTri
  let Φ := L ⋙ Stacks.derivedModuleFiber y S
  have hL : L = Sheaf.ringedToposTotalLeftPullback _ S φW := dmStackDerivedPullback_eq x.point hW hT0
  have hLM : dmStackDerivedPullback (x.point.vcomp w) hM hT0 =
      Sheaf.ringedToposTotalLeftPullback _ S φM := dmStackDerivedPullback_eq _ hM hT0
  obtain ⟨F, f₁, f₀, fz, ⟨eF⟩⟩ := exists_stalk_pullback_of_ranks S φW y E'.resolution E'.boundedBelow
    E'.boundedAbove E'.finiteLocallyFreeMinusOne E'.finiteLocallyFreeZero t₁ t₀ hE'.1 hE'.2
  obtain ⟨G, g₁, g₀, gz, ⟨eG⟩⟩ := exists_stalk_pullback_of_ranks S φM y E.resolution E.boundedBelow
    E.boundedAbove E.finiteLocallyFreeMinusOne E.finiteLocallyFreeZero r₁ r₀ hE.1 hE.2
  obtain ⟨A, a₀, az, ⟨eA⟩⟩ := exists_stalk_pullback_degreeZero S φW y _ c₀
    (etaleModuleHasRank_restrictScalars_toEtale hW _ c₀
      (stackFiniteLocallyFree_pullback_rank pW _ c₀ (stackFiniteLocallyFree_dual_rank N₀ c₀ hN₀)))
  obtain ⟨B₁, b₀, bz, ⟨eB⟩⟩ := exists_stalk_pullback_degreeZero S φW y _ c₁
    (etaleModuleHasRank_restrictScalars_toEtale hW _ c₁ (stackFiniteLocallyFree_dual_rank N₁ c₁ hN₁))
  let θ := fun Z => (Stacks.derivedModuleFiber y S).mapIso ((eqToIso hL).app Z)
  have hadd : Φ.Additive := inferInstance
  have hbp : PreservesBinaryBiproduct (DerivedCategory.Q.obj E'.resolution) K Φ :=
    preservesBinaryBiproduct_of_preservesBiproduct _ _ _
  have key := rank_sub_eq_of_biprod_distTriang (Φ.mapTriangle.obj (Triangle.mk u v d))
    (Φ.map_distinguished _ hT) ((Φ.mapBiprod (DerivedCategory.Q.obj E'.resolution) K).symm ≪≫ Φ.mapIso σ) F G A B₁ t₁ t₀ r₁ r₀ c₀ c₁
    f₁ f₀ fz g₁ g₀ gz a₀ az b₀ bz ⟨θ _ ≪≫ eF⟩
    ⟨(Stacks.derivedModuleFiber y S).mapIso
      ((dmDerivedPullbackCompIso w x.point hM hW hT0).symm.app _ ≪≫ (eqToIso hLM).app _) ≪≫ eG⟩
    ⟨θ _ ≪≫ eA⟩ ⟨(Φ.commShiftIso (1 : ℤ)).app _ ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso (θ _ ≪≫ eB)⟩
  omega

end HodgeAtoms
