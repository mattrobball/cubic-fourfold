module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalTraceDescentSystem
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.shiftedLinePullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceDataUnique.refinementCompatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.shiftedLinePullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalSquareLineGluing.chartOverlapBase
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.api.hcomp
import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws.pasted_cell

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.pasted_square_at
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.line_face
public section

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option backward.isDefEq.respectTransparency false

local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "Shift[" X "]" => DerivedCategory.singleFunctor (Mod[X]) (-1)
local notation "eqCell" h:arg =>
  @CategoryTheory.eqToIso (@Quiver.Hom SchPseudofunctor _ _ _)
    (Bicategory.homCategory (B := SchPseudofunctor) _ _) _ _ h

local notation "Cell[" Y "," X ";" f "," g "]" =>
  @Iso _ (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
/-- The shifted trace-line comparison respects pasting up to the prescribed
isomorphisms on the curve and base legs of a Cartesian diagram. -/
theorem nodalShiftedLine_roofFace
    {X S Y T Z W : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} {q : StackInGroupoids.Hom Y T} {r : StackInGroupoids.Hom Z W}
    {k : StackInGroupoids.Hom Y X} {g : StackInGroupoids.Hom T S}
    {i : StackInGroupoids.Hom Z Y} {j : StackInGroupoids.Hom W T}
    {o : StackInGroupoids.Hom Z X} {v : StackInGroupoids.Hom W S}
    (sq₁ : Square[Y.toSchPseudofunctor; k, q; f, g])
    (sq₂ : Square[Z.toSchPseudofunctor; i, r; q, j])
    (outer : Square[Z.toSchPseudofunctor; o, r; f, v])
    (curveCell : Cell[Z,X;i.vcomp k,o])
    (baseCell : Cell[W,S;j.vcomp g,v])
    (hcoh : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) curveCell f ≪≫
        cartesianSquareCell outer =
      (Pseudofunctor.StrongTrans.associator i k f ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i (cartesianSquareCell sq₁) ≪≫
        (Pseudofunctor.StrongTrans.associator i q g).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (cartesianSquareCell sq₂) g ≪≫
        Pseudofunctor.StrongTrans.associator r j g) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r baseCell)
    {tr : SchemeNodalTraceFamily.{u}} (system : NodalTraceDescentSystem tr)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W)
    (hf : hasAffineNodalSchemeCharts f) (hq : hasAffineNodalSchemeCharts q)
    (hr : hasAffineNodalSchemeCharts r) :
    (dmEtaleDerivedTriangleComparison k i o curveCell hY hX hZ).hom.app
        ((Shift[X]).obj (system.descent f hX hS hf).data.line) ≫
      shiftedLinePullback E[o,hX,hZ] _ _ (system.lineBaseChange outer hX hS hZ hW hf hr).hom =
    (dmStackDerivedPullback i hY hZ).map
        (shiftedLinePullback E[k,hX,hY] _ _ (system.lineBaseChange sq₁ hX hS hY hT hf hq).hom) ≫
      shiftedLinePullback E[i,hY,hZ] _ _
        (system.lineBaseChange sq₂ hY hT hZ hW hq hr).hom := by

  obtain ⟨paste, hcell⟩ := exists_pastedSquareAt sq₁ sq₂
  have he := (system.twoCell paste outer baseCell curveCell
    (by rw [hcell]; exact hcoh) hX hS hZ hW hf hr).1
  have hp := (system.pasting sq₁ sq₂ paste (by
    rw [rightAdjointSquare_hcomp_iso_paste, hcell]; rfl) hX hS hY hT hZ hW hf hq hr).1
  let L := (system.descent f hX hS hf).data.line
  have H := dmEtaleDerivedTriangleComparison_singlePullback k i o curveCell hX hY hZ L
  dsimp only at H
  have H' := (Iso.app (dmEtaleDerivedTriangleComparison k i o curveCell
    hY hX hZ) ((Shift[X]).obj L)).inv_comp_eq.mp H
  have hmod := (Iso.app (etaleModuleTwoIso curveCell hX hZ) L).inv_comp_eq.mpr
    (hp.trans he.symm)
  have hn := ringedToposSinglePullbackComparison_naturality E[i,hY,hZ] (-1)
    (system.lineBaseChange sq₁ hX hS hY hT hf hq).hom
  rw [← Category.assoc] at hmod
  have hm := congrArg (Shift[Z]).map hmod
  rw [Functor.map_comp, Functor.map_comp _ _ (system.lineBaseChange sq₂ hY hT hZ hW hq hr).hom] at hm
  have e₀ := shiftedLinePullback_def.{u+1} E[o,hX,hZ] L _
    (system.lineBaseChange outer hX hS hZ hW hf hr).hom
  have e₁ := (congrArg (dmStackDerivedPullback i hY hZ).map
    (shiftedLinePullback_def.{u+1} E[k,hX,hY] L _
      (system.lineBaseChange sq₁ hX hS hY hT hf hq).hom)).trans
        ((dmStackDerivedPullback i hY hZ).map_comp _ _)
  have e₂ := shiftedLinePullback_def.{u+1} E[i,hY,hZ] _ _
    (system.lineBaseChange sq₂ hY hT hZ hW hq hr).hom
  exact line_chase e₀ e₁ e₂ H' hn hm

end HodgeAtoms
