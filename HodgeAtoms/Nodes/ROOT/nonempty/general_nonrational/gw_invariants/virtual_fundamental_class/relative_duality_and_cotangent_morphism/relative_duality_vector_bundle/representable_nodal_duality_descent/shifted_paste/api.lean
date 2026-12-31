module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.pullback_top_homology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.shiftedLinePullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.single_comp.api
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.triangle_refl
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.shiftedLinePullback

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "K[" f "," hS "," hX "]" => ringedToposTotalLeftPullback _ _ (E[f,hS,hX])
local notation "Shift[" X "]" => DerivedCategory.singleFunctor (Mod[X]) (-1)

/-- The shifted-line pullback maps paste along the derived triangle comparison. -/
theorem shiftedPaste
    {X Y Z : StackInGroupoids.{u}}
    (k : StackInGroupoids.Hom Y X) (i : StackInGroupoids.Hom Z Y)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (M : Mod[X]) (N : Mod[Y]) (O : Mod[Z])
    (a : (modulePullback (Ring[X]) (Ring[Y]) E[k,hX,hY]).obj M ⟶ N)
    (b : (modulePullback (Ring[Y]) (Ring[Z]) E[i,hY,hZ]).obj N ⟶ O)
    (c : (modulePullback (Ring[X]) (Ring[Z]) E[i.vcomp k,hX,hZ]).obj M ⟶ O)
    (h : (etaleModuleCompIso k i hX hY hZ).hom.app M ≫
      (modulePullback (Ring[Y]) (Ring[Z]) E[i,hY,hZ]).map a ≫ b = c) :
    (dmEtaleDerivedTriangleComparison k i (i.vcomp k) (Iso.refl _) hY hX hZ).inv.app
        ((Shift[X]).obj M) ≫
      (K[i,hY,hZ]).map (shiftedLinePullback E[k,hX,hY] M N a) ≫
      shiftedLinePullback E[i,hY,hZ] N O b =
    shiftedLinePullback E[i.vcomp k,hX,hZ] M O c := by
  let u := E[k,hX,hY]
  let v := E[i,hY,hZ]
  let w := E[i.vcomp k,hX,hZ]
  let U := modulePullback (Ring[X]) (Ring[Y]) u
  let V := modulePullback (Ring[Y]) (Ring[Z]) v
  let W := modulePullback (Ring[X]) (Ring[Z]) w
  rw [triangleRefl k i hX hY hZ, Iso.symm_inv]
  unfold shiftedLinePullback
  rw [Functor.map_comp]
  rw [Category.assoc
    ((K[i,hY,hZ]).map (ringedToposSinglePullbackComparison u (-1) M))
    ((K[i,hY,hZ]).map ((Shift[Y]).map a))
    ((ringedToposSinglePullbackComparison v (-1) N) ≫ ((Shift[Z]).map b))]
  rw [← Category.assoc
    ((K[i,hY,hZ]).map ((Shift[Y]).map a))
    (ringedToposSinglePullbackComparison v (-1) N)
    ((Shift[Z]).map b)]
  rw [HodgeAtoms.Stack.singleComparison_naturality v (-1) a]
  rw [Category.assoc
    (ringedToposSinglePullbackComparison v (-1) (U.obj M))
    ((Shift[Z]).map (V.map a))
    ((Shift[Z]).map b)]
  rw [← Category.assoc
    ((K[i,hY,hZ]).map (ringedToposSinglePullbackComparison u (-1) M))
    (ringedToposSinglePullbackComparison v (-1) (U.obj M))
    (((Shift[Z]).map (V.map a)) ≫ ((Shift[Z]).map b))]
  rw [← Category.assoc
    ((dmDerivedPullbackCompIso k i hX hY hZ).hom.app ((Shift[X]).obj M))
    ((K[i,hY,hZ]).map (ringedToposSinglePullbackComparison u (-1) M) ≫
      ringedToposSinglePullbackComparison v (-1) (U.obj M))
    (((Shift[Z]).map (V.map a)) ≫ ((Shift[Z]).map b))]
  rw [singleComp k i hX hY hZ M]
  rw [Category.assoc
    (ringedToposSinglePullbackComparison w (-1) M)
    ((Shift[Z]).map ((etaleModuleCompIso k i hX hY hZ).hom.app M))
    (((Shift[Z]).map (V.map a)) ≫ ((Shift[Z]).map b))]
  rw [← Category.assoc
    ((Shift[Z]).map ((etaleModuleCompIso k i hX hY hZ).hom.app M))
    ((Shift[Z]).map (V.map a))
    ((Shift[Z]).map b)]
  rw [← Functor.map_comp]
  rw [← Functor.map_comp]
  rw [Category.assoc]
  rw [h]

end HodgeAtoms
