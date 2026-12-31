module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.shiftedLinePullback
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.shiftedLinePullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleIdIso.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.ringed_topos_cochain_compatibility
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child1
public import StacksFrontier.Algebra.Homology.TotalSingleRow
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.Zero
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison_of_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

public noncomputable section

open CategoryTheory
open CategoryTheory.Sheaf
open CategoryTheory.Limits
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open scoped MonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance]
  instAdditiveSheafOfModulesAlgebraicSpaceEtaleObjectToSchPseudofunctorEtaleRingCatSheafStructureSheafCommRingModulePullback
  instHasLeftDerivedFunctorHomotopyCategoryIntSheafOfModulesAlgebraicSpaceEtaleObjectToSchPseudofunctorEtaleRingCatSheafStructureSheafCommRingUpDerivedCategoryCompMapHomotopyCategoryModulePullbackQhQuasiIso
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX

private theorem single_chase {D : Type*} [Category* D] {a b c d e f g h : D}
    {c1 : a ⟶ b} {sE : b ⟶ c} {t : c ⟶ d} {j : d ⟶ e} {τ : a ⟶ f} {i : f ⟶ e} {c0 : f ⟶ g}
    {T' : b ⟶ g} {sI : g ⟶ d} {I' : g ⟶ h} {s1 : h ⟶ e}
    (e1 : sE ≫ t = T' ≫ sI) (e2 : sI ≫ j = I' ≫ s1) (e4 : τ ≫ c0 = c1 ≫ T')
    (hm : c0 ≫ I' ≫ s1 = i) : (c1 ≫ sE) ≫ t ≫ j = τ ≫ i := by
  rw [← hm, reassoc_of% e4, Category.assoc, reassoc_of% e1, e2]

private theorem id_chase {D : Type*} [Category* D] {a b c d e f : D}
    {lq : a ⟶ b} {cu : b ⟶ c} {fa : c ⟶ c} {qF : c ⟶ d} {Qg : d ⟶ e} {Qhg : c ⟶ f}
    {qS : f ⟶ e} {iq : b ⟶ f} {iQ : a ⟶ e} {qSi : e ⟶ f}
    (h1 : fa = 𝟙 c) (h2 : qF ≫ Qg = Qhg ≫ qS) (h3 : cu ≫ Qhg = iq)
    (h4 : lq ≫ iq = iQ ≫ qSi) (h5 : qSi ≫ qS = 𝟙 e) :
    (lq ≫ cu ≫ fa ≫ qF) ≫ Qg = iQ := by
  simp only [h1, Category.id_comp, Category.assoc, h2]
  rw [reassoc_of% h3, reassoc_of% h4, h5, Category.comp_id]

/-- H_MAIN: the cochain comparison of the identity morphism, on a single complex. -/
private theorem cochainComparison_id_single (X : StackInGroupoids.{u}) (M : Mod[X]) :
    (ringedToposPullbackCochainComparison Ring[X] Ring[X]
        (Sheaf.RingedToposMorphism.id (Ring[X]))).app
        ((HomologicalComplex.single (Mod[X]) (ComplexShape.up ℤ) (-1)).obj M) ≫
        DerivedCategory.Q.map
          ((NatIso.mapHomologicalComplex (modulePullbackIdIso.{u + 1} (Ring[X]))
              (ComplexShape.up ℤ)).hom.app
            ((HomologicalComplex.single (Mod[X]) (ComplexShape.up ℤ) (-1)).obj M) ≫
            (Functor.mapHomologicalComplexIdIso (Mod[X]) (ComplexShape.up ℤ)).hom.app
              ((HomologicalComplex.single (Mod[X]) (ComplexShape.up ℤ) (-1)).obj M)) =
      (totalPullbackIdentityComparison Ring[X]).hom.app
        (DerivedCategory.Q.obj
          ((HomologicalComplex.single (Mod[X]) (ComplexShape.up ℤ) (-1)).obj M)) := by
  rw [ringedToposPullbackCochainComparison_app]
  refine id_chase ?_ (DerivedCategory.quotientCompQhIso_hom_naturality _).symm
    (totalPullbackIdentityComparison_counit Ring[X]
      ((HomologicalComplex.single (Mod[X]) (ComplexShape.up ℤ) (-1)).obj M))
    ((totalPullbackIdentityComparison Ring[X]).hom.naturality
      ((DerivedCategory.quotientCompQhIso (Mod[X])).inv.app
        ((HomologicalComplex.single (Mod[X]) (ComplexShape.up ℤ) (-1)).obj M)))
    ((DerivedCategory.quotientCompQhIso (Mod[X])).inv_hom_id_app
      ((HomologicalComplex.single (Mod[X]) (ComplexShape.up ℤ) (-1)).obj M))
  rw [Functor.mapHomotopyCategoryFactors_hom_app]
  exact CategoryTheory.Functor.map_id _ _

/-- For a Deligne–Mumford stack `X`, the shifted line pullback of the module-pullback
identity comparison along the identity square of `X` is the component of the derived
pullback identity comparison at the degree `-1` single functor of `M`. -/
theorem shiftedLinePullback_id (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X)
    (M : Mod[X]) :
    shiftedLinePullback
        (E[Pseudofunctor.StrongTrans.id X.toSchPseudofunctor,hX,hX]) M M
        ((etaleModuleIdIso X hX).hom.app M) =
      (HodgeAtoms.Stack.dmDerivedPullbackIdentityIso X hX).hom.app
        ((DerivedCategory.singleFunctor (Mod[X]) (-1)).obj M) := by
  classical
  have hid := HodgeAtoms.etaleModuleIdIso_eq X hX
  have hId := HodgeAtoms.Stack.dmDerivedPullbackIdentityIso_eq hX
  have hnat : ∀ {Φ Ψ : Mod[X] ⥤ Mod[X]} [Φ.Additive] [Ψ.Additive] (α : Φ ⟶ Ψ) (q : ℤ)
      (M : Mod[X]),
      (HomologicalComplex.singleMapHomologicalComplex Φ (ComplexShape.up ℤ) q).hom.app M ≫
          (HomologicalComplex.single (Mod[X]) (ComplexShape.up ℤ) q).map (α.app M) =
        (NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app
            ((HomologicalComplex.single (Mod[X]) (ComplexShape.up ℤ) q).obj M) ≫
          (HomologicalComplex.singleMapHomologicalComplex Ψ (ComplexShape.up ℤ) q).hom.app M :=
    fun {Φ Ψ} _ _ α q M =>
      Stacks.StacksDraft.TotalSingleRow.singleMapHomologicalComplex_naturality α q M
  have hX₀ : (CochainComplex.singleFunctor (Mod[X]) (-1)).obj M =
      (HomologicalComplex.single (Mod[X]) (ComplexShape.up ℤ) (-1)).obj M := rfl
  have hAA : (NatTrans.mapHomologicalComplex
        (modulePullbackTwoIso.{u + 1} (etaleRingedToposIdentityIso X hX)).hom
          (ComplexShape.up ℤ)).app
        ((HomologicalComplex.single (Mod[X]) (ComplexShape.up ℤ) (-1)).obj M) =
      (NatIso.mapHomologicalComplex
        (modulePullbackTwoIso.{u + 1} (etaleRingedToposIdentityIso X hX))
          (ComplexShape.up ℤ)).hom.app
        ((HomologicalComplex.single (Mod[X]) (ComplexShape.up ℤ) (-1)).obj M) := rfl
  have hBB : (NatTrans.mapHomologicalComplex
        (modulePullbackIdIso.{u + 1} (Ring[X])).hom (ComplexShape.up ℤ)).app
        ((HomologicalComplex.single (Mod[X]) (ComplexShape.up ℤ) (-1)).obj M) =
      (NatIso.mapHomologicalComplex
        (modulePullbackIdIso.{u + 1} (Ring[X])) (ComplexShape.up ℤ)).hom.app
        ((HomologicalComplex.single (Mod[X]) (ComplexShape.up ℤ) (-1)).obj M) := rfl
  rw [hid, hId]
  simp only [Iso.trans_hom, NatTrans.comp_app]
  change shiftedLinePullback _ M M _ =
    (totalPullbackTwoMorphismComparison (etaleRingedToposIdentityIso X hX)).hom.app
        (DerivedCategory.Q.obj ((HomologicalComplex.single (Mod[X]) (ComplexShape.up ℤ) (-1)).obj M)) ≫
      (totalPullbackIdentityComparison Ring[X]).hom.app
        (DerivedCategory.Q.obj ((HomologicalComplex.single (Mod[X]) (ComplexShape.up ℤ) (-1)).obj M))
  unfold shiftedLinePullback
  rw [Functor.map_comp, ← DerivedCategory.Q_map_single_map,
    ← DerivedCategory.Q_map_single_map]
  unfold ringedToposSinglePullbackComparison
  rw [derivedSingleCochainComparison_eq_public]
  have e1 := congrArg DerivedCategory.Q.map
    (hnat ((modulePullbackTwoIso.{u + 1} (etaleRingedToposIdentityIso X hX)).hom) (-1) M)
  have e2 := congrArg DerivedCategory.Q.map
    (hnat ((modulePullbackIdIso.{u + 1} (Ring[X])).hom) (-1) M)
  rw [Functor.map_comp, Functor.map_comp] at e1 e2
  have e4 := ringedToposCochainComparison_twoIso (R := Ring[X]) (S := Ring[X])
    (f := E[Pseudofunctor.StrongTrans.id X.toSchPseudofunctor,hX,hX])
    (f' := Sheaf.RingedToposMorphism.id (Ring[X])) (etaleRingedToposIdentityIso X hX)
    ((HomologicalComplex.single (Mod[X]) (ComplexShape.up ℤ) (-1)).obj M)
  have hm := cochainComparison_id_single X M
  rw [Functor.map_comp] at hm
  have hs : (HomologicalComplex.singleMapHomologicalComplex (𝟭 (Mod[X])) (ComplexShape.up ℤ) (-1)).hom.app M =
      (Functor.mapHomologicalComplexIdIso (Mod[X]) (ComplexShape.up ℤ)).hom.app
        ((HomologicalComplex.single (Mod[X]) (ComplexShape.up ℤ) (-1)).obj M) := by
    first
    | (rw [HomologicalComplex.singleMapHomologicalComplex_id_hom_app]; rfl)
    | (ext; simp [HomologicalComplex.singleMapHomologicalComplex_id_hom_app])
  rw [hs] at e2
  exact single_chase e1 e2 e4 hm

/-- The shifted line pullback is the degree -1 single-pullback comparison followed by
the shifted pullback map. -/
theorem shiftedLinePullback_def
    {C D : Type u} [SmallCategory.{u} C] [SmallCategory.{u} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify K AddCommGrpCat.{u}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {R : Sheaf J CommRingCat.{u}} {S : Sheaf K CommRingCat.{u}}
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf R))]
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf S))]
    (g : Sheaf.RingedToposMorphism R S)
    (M : SheafOfModules.{u} (ringCatSheaf R))
    (N : SheafOfModules.{u} (ringCatSheaf S))
    (β : (Sheaf.modulePullback R S g).obj M ⟶ N) :
    shiftedLinePullback g M N β =
      ringedToposSinglePullbackComparison g (-1) M ≫
        (DerivedCategory.singleFunctor _ (-1)).map β := by
  rfl

end HodgeAtoms
