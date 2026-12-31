module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalSchemeChart
public import HodgeAtoms.Nodes.Concepts.FiniteLocallyFreeProjectionFormula
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.tangent_index.scheme_derived_pullback_strong_all_universes
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import HodgeAtoms.Nodes.«def».SchemeModulePullbackDerivation
public import HodgeAtoms.Nodes.«def».SchemeModuleDerivedAdjunction_public.derivedAdjunction
import HodgeAtoms.Nodes.Concepts.FiniteLocallyFreeProjectionFormula.api
import StacksFrontier.CategoryTheory.Monoidal.ProjectionFormulaComparisonMap
import StacksFrontier.CategoryTheory.Adjunction.CounitHomExt
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.scheme_derived_tensor_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.native_derived_pullback_iso_stacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.adjunction_tensor_map_eq_finite_locally_free_projection_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.tensor_compat_chart_family
import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.ProjectionMapAlongEquivalences
import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPushforward.ProjectionFormula
import StacksFrontier.AlgebraicGeometry.BaseChange.TorIndependence.BaseChangeAffineBaseCoherence
import StacksFrontier.AlgebraicGeometry.Duality.ProjectiveSpace.DualizingTwistChart
import TauCeti.Topology.Sheaves.Cohomology.Instances
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleLocalSpace
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafificationTensor
import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.BifunctorReductionMachinery.TotalComplexDescent

public section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

universe u v

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "L[" f "]" =>
  @Functor.totalLeftDerived _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    _
    (AlgebraicGeometry.Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose

set_option quotPrecheck false in
local notation "R[" f "]" =>
  Stacks.Duality.derivedPushforward f

open scoped MonoidalCategory

/-- Orientation step for the projection morphism: in braided monoidal categories,
for a braided strong monoidal left adjoint `L` with right adjoint `R`, if the
projection map `K ⊗ R(M) ⟶ R(L(K) ⊗ M)` is an isomorphism, then the projection
morphism `R(M) ⊗ K ⟶ R(M ⊗ L(K))` is an isomorphism. The two differ only by the
braidings in the source and target categories. -/
private theorem isIso_finiteLocallyFreeProjectionFormula_of_isIso_projectionMap
    {C : Type u} {D : Type v}
    [Category.{u} C] [Category.{v} D]
    [MonoidalCategory C] [MonoidalCategory D]
    [BraidedCategory C] [BraidedCategory D]
    (L : C ⥤ D) [L.Braided] (R : D ⥤ C) (adj : L ⊣ R)
    (K : C) (M : D) [IsIso ((Stacks.CategoryTheory.Adjunction.projectionMap adj) K M)] :
    IsIso (HodgeAtoms.Nodes.Concepts.finiteLocallyFreeProjectionFormula L R adj M K) := by
  have hbraid :
      L.map (β_ K (R.obj M)).hom ≫ (Functor.Monoidal.μIso L (R.obj M) K).inv
        = (Functor.Monoidal.μIso L K (R.obj M)).inv ≫
            (β_ (L.obj K) (L.obj (R.obj M))).hom := by
    have hb := Functor.LaxBraided.braided (F := L) K (R.obj M)
    simp only [← Functor.Monoidal.μIso_hom] at hb
    have h := congrArg (fun f => (Functor.Monoidal.μIso L K (R.obj M)).inv ≫ f ≫
      (Functor.Monoidal.μIso L (R.obj M) K).inv) hb
    simpa only [Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
      Iso.hom_inv_id_assoc, Category.comp_id, Category.id_comp] using h
  have h_eq :
      (β_ K (R.obj M)).hom ≫
          HodgeAtoms.Nodes.Concepts.finiteLocallyFreeProjectionFormula L R adj M K
        = (Stacks.CategoryTheory.Adjunction.projectionMap adj) K M ≫ R.map (β_ (L.obj K) M).hom := by
    apply Stacks.Adjunction.hom_ext_of_map_comp_counit adj
    have hL : L.map ((β_ K (R.obj M)).hom ≫
            HodgeAtoms.Nodes.Concepts.finiteLocallyFreeProjectionFormula L R adj M K) ≫
          adj.counit.app (M ⊗ L.obj K)
        = L.map (β_ K (R.obj M)).hom ≫ (Functor.Monoidal.μIso L (R.obj M) K).inv ≫
            (MonoidalCategory.tensorHom (adj.counit.app M) (𝟙 (L.obj K))) := by
      rw [L.map_comp, Category.assoc,
        HodgeAtoms.Nodes.Concepts.finiteLocallyFreeProjectionFormula_transpose]
    have hR : L.map ((Stacks.CategoryTheory.Adjunction.projectionMap adj) K M ≫ R.map (β_ (L.obj K) M).hom) ≫
          adj.counit.app (M ⊗ L.obj K)
        = (Functor.Monoidal.μIso L K (R.obj M)).inv ≫ (L.obj K ◁ adj.counit.app M) ≫
            (β_ (L.obj K) M).hom := by
      have hnat := adj.counit.naturality (β_ (L.obj K) M).hom
      simp only [Functor.comp_map, Functor.id_map] at hnat
      rw [L.map_comp, Category.assoc, hnat, ← Category.assoc,
        (Stacks.CategoryTheory.Adjunction.map_projectionMap_comp_counit adj), Category.assoc,
        ← Functor.Monoidal.μIso_inv]
    rw [hL, hR,
      ← Category.assoc (L.map (β_ K (R.obj M)).hom)
        (Functor.Monoidal.μIso L (R.obj M) K).inv
        (MonoidalCategory.tensorHom (adj.counit.app M) (𝟙 (L.obj K))),
      hbraid, Category.assoc]
    simp only [Functor.id_obj]
    rw [BraidedCategory.braiding_naturality_right, MonoidalCategory.tensorHom_id]
  have hfin : HodgeAtoms.Nodes.Concepts.finiteLocallyFreeProjectionFormula L R adj M K
      = (β_ K (R.obj M)).inv ≫ (Stacks.CategoryTheory.Adjunction.projectionMap adj) K M ≫
          R.map (β_ (L.obj K) M).hom := by
    rw [← h_eq, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  rw [hfin]
  infer_instance

attribute [local instance] HodgeAtoms.Stack.preservesSheafificationForgetAddCommGrpCatInst
attribute [local instance] HodgeAtoms.Stack.wEqualsLocallyBijectiveAddCommGrpCatInst
attribute [local instance] Stacks.SheafOfModules.wEqualsLocallyBijective_opens

/-- On a nodal scheme chart with affine base, the canonical derived projection
morphism for the chart family, with a locally free source coefficient placed in
degree zero and a quasi-coherent base coefficient placed in degree zero, is an
isomorphism. -/
@[blueprint "obstruction_nodal_chart_projection_iso"]
theorem obstructionNodalChartProjectionIso
    {X S : StackInGroupoids.{0}} (π : StackInGroupoids.Hom X S)
    (U : NodalSchemeChart π) [IsAffine U.base]
    (V : U.curve.Modules) [V.IsLocallyFree]
    (J : U.base.Modules) [J.IsQuasicoherent] :
    letI : MonoidalCategory (DerivedCategory U.curve.Modules) := schemeDerivedMonoidal U.curve
    letI : MonoidalCategory (DerivedCategory U.base.Modules) := schemeDerivedMonoidal U.base
    letI : (L[U.family]).OplaxMonoidal := schemeDerivedPullbackOplax U.family
    let hStrong := schemeDerivedPullbackStrongAllUniverses U.family
    letI : ∀ A B, IsIso (Functor.OplaxMonoidal.δ L[U.family] A B) := hStrong.1
    letI : IsIso (Functor.OplaxMonoidal.η L[U.family]) := hStrong.2
    letI : (L[U.family]).Monoidal := Functor.Monoidal.ofOplaxMonoidal (L[U.family])
    IsIso (HodgeAtoms.Nodes.Concepts.finiteLocallyFreeProjectionFormula
      (L[U.family]) (R[U.family]) (AlgebraicGeometry.Scheme.Modules.derivedAdjunction U.family)
      ((DerivedCategory.singleFunctor U.curve.Modules 0).obj V)
      ((DerivedCategory.singleFunctor U.base.Modules 0).obj J)) := by
  letI : MonoidalCategory (DerivedCategory U.curve.Modules) :=
    schemeDerivedMonoidal U.curve
  letI : MonoidalCategory (DerivedCategory U.base.Modules) :=
    schemeDerivedMonoidal U.base
  letI : (L[U.family]).OplaxMonoidal := schemeDerivedPullbackOplax U.family
  let hStrong := schemeDerivedPullbackStrongAllUniverses U.family
  letI : ∀ A B, IsIso (Functor.OplaxMonoidal.δ L[U.family] A B) := hStrong.1
  letI : IsIso (Functor.OplaxMonoidal.η L[U.family]) := hStrong.2
  letI : (L[U.family]).Monoidal := Functor.Monoidal.ofOplaxMonoidal (L[U.family])
  show IsIso (HodgeAtoms.Nodes.Concepts.finiteLocallyFreeProjectionFormula
    (L[U.family]) (R[U.family])
    (AlgebraicGeometry.Scheme.Modules.derivedAdjunction U.family)
    ((DerivedCategory.singleFunctor U.curve.Modules 0).obj V)
    ((DerivedCategory.singleFunctor U.base.Modules 0).obj J))
  let adjP : L[U.family] ⊣ R[U.family] :=
    AlgebraicGeometry.Scheme.Modules.derivedAdjunction U.family
  let μ : MonoidalCategory.tensor (DerivedCategory U.base.Modules) ⋙ L[U.family] ⟶
      (L[U.family].prod L[U.family]) ⋙
        MonoidalCategory.tensor (DerivedCategory U.curve.Modules) :=
    { app := fun z => Functor.OplaxMonoidal.δ (L[U.family]) z.1 z.2
      naturality := by
        intro z z' f
        exact (Functor.OplaxMonoidal.δ_natural (L[U.family]) f.1 f.2).symm }
  have hμ : ∀ X Y : DerivedCategory U.base.Modules,
      μ.app (X, Y) = Functor.OplaxMonoidal.δ (L[U.family]) X Y := fun X Y => rfl
  let νC : MonoidalCategory.tensor (DerivedCategory U.base.Modules) ⋙
        CategoryTheory.Functor.id _ ≅
      (CategoryTheory.Functor.id _).prod (CategoryTheory.Functor.id _) ⋙
        Functor.uncurry.obj
          (Stacks.DerivedTensor.RingedSite.derivedTensorProductFunctor
            U.base.sheaf) :=
    schemeDerivedTensorComparison U.base
  let νD : MonoidalCategory.tensor (DerivedCategory U.curve.Modules) ⋙
        CategoryTheory.Functor.id _ ≅
      (CategoryTheory.Functor.id _).prod (CategoryTheory.Functor.id _) ⋙
        Functor.uncurry.obj
          (Stacks.DerivedTensor.RingedSite.derivedTensorProductFunctor
            U.curve.sheaf) :=
    schemeDerivedTensorComparison U.curve
  obtain ⟨c0, hc0⟩ :=
    HodgeAtoms.SchemeEtaleZariski.exists_derivedPullback_counit U.family
  let cIso := c0.symm
  have hcompat : Stacks.Cohomology.AbstractKunnethMap.TensorCompat
      (Stacks.Cohomology.AbstractKunnethMap.compTensor
        νC.hom
        (Stacks.Cohomology.DerivedProjectionFormula.pullbackTensorComparison
          U.family.toLRSHom.toShHom))
      (Stacks.Cohomology.AbstractKunnethMap.compTensor μ
        νD.hom) cIso.hom :=
    tensorCompat_chartFamily U.family c0 hc0
  haveI : TauCeti.AlgebraicGeometry.PrestableFamily U.family := U.prestable
  have hStacks := Stacks.AlgebraicGeometry.isIso_adjunctionTensorMap_of_quasicoherent
    U.family
    ((DerivedCategory.singleFunctor U.curve.Modules 0).obj V)
    (fun j => Stacks.Duality.isQuasicoherent_homology_singleFunctor_obj_of_degree V
      (SheafOfModules.instIsQuasicoherentOfIsLocallyFree V) 0 j)
    ((DerivedCategory.singleFunctor U.base.Modules 0).obj J)
    (fun j => Stacks.Duality.isQuasicoherent_homology_singleFunctor_obj_of_degree J
      inferInstance 0 j)
  have hEqC : (CategoryTheory.Functor.id
      (DerivedCategory U.base.Modules)).IsEquivalence :=
    {}
  have hEqD : (CategoryTheory.Functor.id
      (DerivedCategory U.curve.Modules)).IsEquivalence :=
    {}
  rw [← HodgeAtoms.Stack.adjunctionTensorMap_eq_finiteLocallyFreeProjectionFormula
    (L[U.family]) (R[U.family]) adjP μ hμ
    ((DerivedCategory.singleFunctor U.curve.Modules 0).obj V)
    ((DerivedCategory.singleFunctor U.base.Modules 0).obj J)]
  exact (@Stacks.Cohomology.AbstractKunnethMap.isIso_adjunctionTensorMap_iff_of_tensorCompat
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ adjP _ _
    (Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction
      U.family.toLRSHom.toShHom)
    (CategoryTheory.Functor.id _) (CategoryTheory.Functor.id _)
    cIso νC νD μ
    (Stacks.Cohomology.DerivedProjectionFormula.pullbackTensorComparison
      U.family.toLRSHom.toShHom) hEqC hEqD hcompat _ _).mpr hStacks

end HodgeAtoms.Stack
