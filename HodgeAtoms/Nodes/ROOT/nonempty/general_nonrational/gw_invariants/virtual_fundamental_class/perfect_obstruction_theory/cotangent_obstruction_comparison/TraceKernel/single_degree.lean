module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.etaleNodalTraceDuality.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.pullback_top_homology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.ringed_topos_cochain_compatibility
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.ringedToposSinglePullbackComparisonTwo
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api.dmEtaleDerivedTwoMorphism_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso.api
public noncomputable section

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "K[" f "," hS "," hX "]" => ringedToposTotalLeftPullback _ _ (E[f,hS,hX])
/-- The comparison to ordinary pullback on a single complex in any degree
is compatible with composition of DM stack maps. -/
@[blueprint "HodgeAtoms.Stack.dmTraceKernel_singleCompAtDegree"]
theorem dmTraceKernel_singleCompAtDegree
    {X Y Z : StackInGroupoids.{u}}
    (k : StackInGroupoids.Hom Y X) (i : StackInGroupoids.Hom Z Y)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (j : ℤ) (M : Mod[X]) :
    (dmDerivedPullbackCompIso k i hX hY hZ).hom.app ((DerivedCategory.singleFunctor (Mod[X]) j).obj M) ≫
      (K[i,hY,hZ]).map (ringedToposSinglePullbackComparison E[k,hX,hY] j M) ≫
      ringedToposSinglePullbackComparison E[i,hY,hZ] j
        ((modulePullback (Ring[X]) (Ring[Y]) E[k,hX,hY]).obj M) =
      ringedToposSinglePullbackComparison E[i.vcomp k,hX,hZ] j M ≫
        (DerivedCategory.singleFunctor (Mod[Z]) j).map ((etaleModuleCompIso k i hX hY hZ).hom.app M) := by
  let u := E[k,hX,hY]
  let v := E[i,hY,hZ]
  let w := E[i.vcomp k,hX,hZ]
  let a : RingedToposMorphism.Iso w (RingedToposMorphism.comp u v) :=
    etaleRingedToposCompositionIso k i hX hY hZ
  let U := modulePullback (Ring[X]) (Ring[Y]) u
  let V := modulePullback (Ring[Y]) (Ring[Z]) v
  let W := modulePullback (Ring[X]) (Ring[Z]) w
  let Wc := modulePullback (Ring[X]) (Ring[Z]) (RingedToposMorphism.comp u v)
  letI : U.Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso (Ring[X]) (Ring[Y]) u).choose
  letI : (U.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (Mod[X]) (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso (Ring[X]) (Ring[Y]) u).choose_spec.2
  letI : V.Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso (Ring[Y]) (Ring[Z]) v).choose
  letI : (V.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (Mod[Y]) (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso (Ring[Y]) (Ring[Z]) v).choose_spec.2
  letI : W.Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso (Ring[X]) (Ring[Z]) w).choose
  letI : (W.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (Mod[X]) (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso (Ring[X]) (Ring[Z]) w).choose_spec.2
  letI : Wc.Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso (Ring[X]) (Ring[Z])
      (RingedToposMorphism.comp u v)).choose
  letI : (Wc.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (Mod[X]) (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso (Ring[X]) (Ring[Z])
      (RingedToposMorphism.comp u v)).choose_spec.2
  have hcomp :
      (totalPullbackCompositionComparison.{u + 1} u v).hom.app ((DerivedCategory.singleFunctor (Mod[X]) j).obj M) ≫
        (K[i,hY,hZ]).map (ringedToposSinglePullbackComparison u j M) ≫
        ringedToposSinglePullbackComparison v j (U.obj M) =
      ringedToposSinglePullbackComparison (RingedToposMorphism.comp u v) j M ≫
        (DerivedCategory.singleFunctor (Mod[Z]) j).map ((modulePullbackCompIso.{u + 1} u v).hom.app M) := by
    exact HodgeAtoms.Stack.derivedSingleCochainComparison_composition
      U V Wc
      (K[k,hX,hY]) (K[i,hY,hZ])
      (ringedToposTotalLeftPullback _ _ (RingedToposMorphism.comp u v))
      (ringedToposPullbackCochainComparison (Ring[X]) (Ring[Y]) u)
      (ringedToposPullbackCochainComparison (Ring[Y]) (Ring[Z]) v)
      (ringedToposPullbackCochainComparison (Ring[X]) (Ring[Z])
        (RingedToposMorphism.comp u v))
      (totalPullbackCompositionComparison.{u + 1} u v).hom
      (modulePullbackCompIso.{u + 1} u v)
      (ringedToposCochainComparison_comp u v)
      j M
  have hiso :
      (totalPullbackTwoMorphismComparison.{u + 1} a).hom.app ((DerivedCategory.singleFunctor (Mod[X]) j).obj M) ≫
        ringedToposSinglePullbackComparison (RingedToposMorphism.comp u v) j M =
      ringedToposSinglePullbackComparison w j M ≫
        (DerivedCategory.singleFunctor (Mod[Z]) j).map ((modulePullbackTwoIso.{u + 1} a).hom.app M) := by
    exact HodgeAtoms.Stack.derivedSingleCochainComparison_iso
      W Wc
      (K[i.vcomp k,hX,hZ])
      (ringedToposTotalLeftPullback _ _ (RingedToposMorphism.comp u v))
      (ringedToposPullbackCochainComparison (Ring[X]) (Ring[Z]) w)
      (ringedToposPullbackCochainComparison (Ring[X]) (Ring[Z])
        (RingedToposMorphism.comp u v))
      (totalPullbackTwoMorphismComparison.{u + 1} a).hom
      (modulePullbackTwoIso.{u + 1} a)
      (ringedToposCochainComparison_twoIso a)
      j M
  rw [dmDerivedPullbackCompIso_eq]
  simp only [Iso.trans_hom, NatTrans.comp_app, Category.assoc]
  rw [hcomp]
  rw [← Category.assoc]
  rw [hiso]
  rw [Category.assoc]
  rw [← Functor.map_comp]
  rw [etaleModuleCompIso_hom_app]

local notation "P(" m ")" => modulePullback _ _ m
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- The comparison on single complexes respects 2-isomorphisms in any degree. -/
@[blueprint "HodgeAtoms.Stack.dmTraceKernel_singleTwoAtDegree"]
theorem dmTraceKernel_singleTwoAtDegree {X Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hC : IsDeligneMumford Y)
    {a b : StackInGroupoids.Hom Y X}
    (κ : Cell(Y, X; a, b)) (j : ℤ) (ω : Mod[X]) :
    (dmEtaleDerivedTwoMorphism hX (hC) κ).hom.app
        ((DerivedCategory.singleFunctor (Mod[X]) j).obj ω) ≫
      ringedToposSinglePullbackComparison E[b, hX, hC] j ω =
    ringedToposSinglePullbackComparison E[a, hX, hC] j ω ≫
      (DerivedCategory.singleFunctor (Mod[Y]) j).map
        ((etaleModuleTwoIso κ hX (hC)).hom.app ω) := by
  letI : (Sheaf.modulePullback (Ring[X]) (Ring[Y])
      E[a, hX, hC]).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (Ring[X]) (Ring[Y])
      E[a, hX, hC]).choose
  letI : ((Sheaf.modulePullback (Ring[X]) (Ring[Y])
      E[a, hX, hC]).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (Ring[X])
      (Ring[Y]) E[a, hX, hC]).choose_spec.2
  letI : (Sheaf.modulePullback (Ring[X]) (Ring[Y])
      E[b, hX, hC]).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (Ring[X]) (Ring[Y])
      E[b, hX, hC]).choose
  letI : ((Sheaf.modulePullback (Ring[X]) (Ring[Y])
      E[b, hX, hC]).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (Ring[X])
      (Ring[Y]) E[b, hX, hC]).choose_spec.2
  have hraw := HodgeAtoms.Stack.ringedToposSinglePullbackComparison_two
    (etaleRingedToposTwoCellIso hX (hC) κ) j ω
    (𝟙 ((P(E[b, hX, hC])).obj ω))
  have hraw' : (dmEtaleDerivedTwoMorphism hX (hC) κ).hom.app
        ((DerivedCategory.singleFunctor (Mod[X]) j).obj ω) ≫
      ringedToposSinglePullbackComparison E[b, hX, hC] j ω ≫
        (DerivedCategory.singleFunctor (Mod[Y]) j).map
          (𝟙 ((P(E[b, hX, hC])).obj ω)) =
    ringedToposSinglePullbackComparison E[a, hX, hC] j ω ≫
      (DerivedCategory.singleFunctor (Mod[Y]) j).map
        ((etaleModuleTwoIso κ hX (hC)).hom.app ω ≫
          𝟙 ((P(E[b, hX, hC])).obj ω)) := by
    rw [dmEtaleDerivedTwoMorphism_eq hX (hC) κ, etaleModuleTwoIso_eq κ hX hC]
    exact hraw
  simpa only [Functor.map_comp, CategoryTheory.Functor.map_id,
    Category.comp_id, Category.id_comp] using hraw'

end HodgeAtoms.Stack
