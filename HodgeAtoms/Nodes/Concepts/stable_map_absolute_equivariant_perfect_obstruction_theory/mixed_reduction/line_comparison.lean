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
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.line_roof.api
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
/-- A comparison of dualizing lines through the trace lines of a common
curve transports to the comparison through the trace lines on the overlap.
This applies also to the action face by using the identity of a single trace. -/
theorem shiftedLineRoofComparison
    {X S X₂ S₂ Y T Z W : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} {f₂ : StackInGroupoids.Hom X₂ S₂}
    {k : StackInGroupoids.Hom Y X} {g : StackInGroupoids.Hom T S}
    {q : StackInGroupoids.Hom Y T}
    {i : StackInGroupoids.Hom Z Y} {j : StackInGroupoids.Hom W T}
    {r : StackInGroupoids.Hom Z W}
    {kOuter : StackInGroupoids.Hom Z X} {gOuter : StackInGroupoids.Hom W S}
    {k₂ : StackInGroupoids.Hom Y X₂} {g₂ : StackInGroupoids.Hom T S₂}
    {kOuter₂ : StackInGroupoids.Hom Z X₂} {gOuter₂ : StackInGroupoids.Hom W S₂}
    (sq₁ : Square[Y.toSchPseudofunctor; k, q; f, g])
    (sq₂ : Square[Z.toSchPseudofunctor; i, r; q, j])
    (outer : Square[Z.toSchPseudofunctor; kOuter, r; f, gOuter])
    (curveCell : Cell[Z,X;i.vcomp k,kOuter])
    (baseCell : Cell[W,S;j.vcomp g,gOuter])
    (hcoh : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) curveCell f ≪≫
        cartesianSquareCell outer =
      (Pseudofunctor.StrongTrans.associator i k f ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i (cartesianSquareCell sq₁) ≪≫
        (Pseudofunctor.StrongTrans.associator i q g).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (cartesianSquareCell sq₂) g ≪≫
        Pseudofunctor.StrongTrans.associator r j g) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r baseCell)
    (sq₁₂ : Square[Y.toSchPseudofunctor; k₂, q; f₂, g₂])
    (outer₂ : Square[Z.toSchPseudofunctor; kOuter₂, r; f₂, gOuter₂])
    (curveCell₂ : Cell[Z,X₂;i.vcomp k₂,kOuter₂])
    (baseCell₂ : Cell[W,S₂;j.vcomp g₂,gOuter₂])
    (hcoh₂ : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) curveCell₂ f₂ ≪≫
        cartesianSquareCell outer₂ =
      (Pseudofunctor.StrongTrans.associator i k₂ f₂ ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i (cartesianSquareCell sq₁₂) ≪≫
        (Pseudofunctor.StrongTrans.associator i q g₂).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (cartesianSquareCell sq₂) g₂ ≪≫
        Pseudofunctor.StrongTrans.associator r j g₂) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r baseCell₂)
    (hX₂ : IsDeligneMumford X₂) (hS₂ : IsDeligneMumford S₂)

    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W)
    (hf : hasAffineNodalSchemeCharts f) (hf₂ : hasAffineNodalSchemeCharts f₂)
    (hq : hasAffineNodalSchemeCharts q) (hr : hasAffineNodalSchemeCharts r)
    {tr tr₂ : SchemeNodalTraceFamily.{u}}
    (A : NodalTraceDescentSystem tr) (B : NodalTraceDescentSystem tr₂) :
    let H := (Shift[X]).obj (A.descent f hX hS hf).data.line
    let H₂ := (Shift[X₂]).obj (B.descent f₂ hX₂ hS₂ hf₂).data.line
    let l := shiftedLinePullback E[k,hX,hY] _ _ (A.lineBaseChange sq₁ hX hS hY hT hf hq).hom
    let l₂ := shiftedLinePullback E[k₂,hX₂,hY] _ _ (B.lineBaseChange sq₁₂ hX₂ hS₂ hY hT hf₂ hq).hom
    let m := shiftedLinePullback E[i,hY,hZ] _ _ (A.lineBaseChange sq₂ hY hT hZ hW hq hr).hom
    let m₂ := shiftedLinePullback E[i,hY,hZ] _ _ (B.lineBaseChange sq₂ hY hT hZ hW hq hr).hom
    let o := shiftedLinePullback E[kOuter,hX,hZ] _ _ (A.lineBaseChange outer hX hS hZ hW hf hr).hom
    let o₂ := shiftedLinePullback E[kOuter₂,hX₂,hZ] _ _
      (B.lineBaseChange outer₂ hX₂ hS₂ hZ hW hf₂ hr).hom
    let ξ := dmEtaleDerivedTriangleComparison k i kOuter curveCell hY hX hZ
    let ξ₂ := dmEtaleDerivedTriangleComparison k₂ i kOuter₂ curveCell₂ hY hX₂ hZ
    let J := dmStackDerivedPullback i hY hZ
    ∀ (b : (Shift[Y]).obj (A.descent q hY hT hq).data.line ⟶
          (Shift[Y]).obj (B.descent q hY hT hq).data.line)
      (c : (Shift[Z]).obj (A.descent r hZ hW hr).data.line ⟶
          (Shift[Z]).obj (B.descent r hZ hW hr).data.line)
      (y : (dmStackDerivedPullback k hX hY).obj H ⟶ (dmStackDerivedPullback k₂ hX₂ hY).obj H₂),
      y ≫ l₂ = l ≫ b → J.map b ≫ m₂ = m ≫ c →
      (ξ.inv.app H ≫ J.map y ≫ ξ₂.hom.app H₂) ≫ o₂ = o ≫ c := by
  intro H H₂ l l₂ m m₂ o o₂ ξ ξ₂ J b c y hy hb
  have hx : ξ.hom.app H ≫ o = J.map l ≫ m :=
    nodalShiftedLine_roofFace sq₁ sq₂ outer curveCell baseCell hcoh A hX hS hY hT hZ hW hf hq hr
  have hx₂ : ξ₂.hom.app H₂ ≫ o₂ = J.map l₂ ≫ m₂ :=
    nodalShiftedLine_roofFace sq₁₂ sq₂ outer₂ curveCell₂ baseCell₂ hcoh₂ B hX₂ hS₂ hY hT hZ hW hf₂ hq hr
  rw [Category.assoc, Category.assoc, hx₂, ← Category.assoc (J.map y), ← J.map_comp,
    hy, J.map_comp, Category.assoc (J.map l), hb, ← Category.assoc (J.map l), ← hx,
    Category.assoc (ξ.hom.app H), Iso.inv_hom_id_app_assoc]

end HodgeAtoms
