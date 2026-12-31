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

private theorem line_chase {D : Type*} [Category* D] {A A' B B₀ B₁ C P Q : D}
    {t : A ⟶ A'} {ho : A' ⟶ C} {so : A' ⟶ B} {mo : B ⟶ C}
    {h₁ : A ⟶ P} {sk : A ⟶ Q} {b : Q ⟶ P} {h₂ : P ⟶ C} {si : P ⟶ B₁} {m₂ : B₁ ⟶ C}
    {si₀ : Q ⟶ B₀} {mb : B₀ ⟶ B₁} {mt : B ⟶ B₀}
    (eo : ho = so ≫ mo) (e₁ : h₁ = sk ≫ b) (e₂ : h₂ = si ≫ m₂)
    (H : sk ≫ si₀ = t ≫ so ≫ mt) (hn : b ≫ si = si₀ ≫ mb) (hm : mt ≫ mb ≫ m₂ = mo) :
    t ≫ ho = h₁ ≫ h₂ := by
  rw [eo, e₁, e₂, ← hm, Category.assoc, reassoc_of% hn, reassoc_of% H]

/-- For strictly commuting nodal squares, the comparison of shifted dualizing
lines along a pasted square is the composite of the two comparisons. -/
theorem nodalShiftedLine_face
    {X S Y T Z W : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} {q : StackInGroupoids.Hom Y T} {r : StackInGroupoids.Hom Z W}
    {k : StackInGroupoids.Hom Y X} {g : StackInGroupoids.Hom T S}
    {i : StackInGroupoids.Hom Z Y} {j : StackInGroupoids.Hom W T}
    {o : StackInGroupoids.Hom Z X} {v : StackInGroupoids.Hom W S}
    (sq₁ : Square[Y.toSchPseudofunctor; k, q; f, g])
    (sq₂ : Square[Z.toSchPseudofunctor; i, r; q, j])
    (outer : Square[Z.toSchPseudofunctor; o, r; f, v])
    (a : i.vcomp k = o) (b : j.vcomp g = v)
    {c : k.vcomp f = q.vcomp g} {d : i.vcomp q = r.vcomp j} {e : o.vcomp f = r.vcomp v}
    (hc : cartesianSquareCell sq₁ = eqCell c)
    (hd : cartesianSquareCell sq₂ = eqCell d)
    (he : cartesianSquareCell outer = eqCell e)
    {tr : SchemeNodalTraceFamily.{u}} (system : NodalTraceDescentSystem tr)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W)
    (hf : hasAffineNodalSchemeCharts f) (hq : hasAffineNodalSchemeCharts q)
    (hr : hasAffineNodalSchemeCharts r) :
    (dmEtaleDerivedTriangleComparison k i o (eqToIso a) hY hX hZ).hom.app
        ((Shift[X]).obj (system.descent f hX hS hf).data.line) ≫
      shiftedLinePullback E[o,hX,hZ] _ _ (system.lineBaseChange outer hX hS hZ hW hf hr).hom =
    (dmStackDerivedPullback i hY hZ).map
        (shiftedLinePullback E[k,hX,hY] _ _ (system.lineBaseChange sq₁ hX hS hY hT hf hq).hom) ≫
      shiftedLinePullback E[i,hY,hZ] _ _
        (system.lineBaseChange sq₂ hY hT hZ hW hq hr).hom := by
  subst o v
  let L := (system.descent f hX hS hf).data.line
  have hcell : cartesianSquareCell outer = @asIso _ _ _ _
      (Bicategory.rightAdjointSquare.hcomp (B := SchPseudofunctor.{u})
        (cartesianSquareCell sq₁).hom (cartesianSquareCell sq₂).hom)
      (HodgeAtoms.Stack.isIsoRightAdjointSquareHcomp (𝓑 := SchPseudofunctor.{u})
        (cartesianSquareCell sq₁).hom (cartesianSquareCell sq₂).hom) := by
    rw [rightAdjointSquare_hcomp_iso_paste, he, hc, hd]
    exact (pastedCell_eqToIso c d e).symm
  have hp := (system.pasting sq₁ sq₂ outer hcell hX hS hY hT hZ hW hf hq hr).1
  have H := dmEtaleDerivedTriangleComparison_singlePullback k i (i.vcomp k) (eqToIso rfl)
    hX hY hZ L
  have hτ : ((etaleModuleCompIso k i hX hY hZ).symm ≪≫
      etaleModuleTwoIso (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
        (rfl : i.vcomp k = i.vcomp k)) hX hZ).inv.app L =
      (etaleModuleCompIso k i hX hY hZ).hom.app L := by
    rw [eqToIso_refl, etaleModuleTwoIso_refl, Iso.trans_refl]
    rfl
  dsimp only at H
  rw [hτ] at H
  have H' := (Iso.app (dmEtaleDerivedTriangleComparison k i (i.vcomp k) (eqToIso rfl)
    hY hX hZ) ((Shift[X]).obj L)).inv_comp_eq.mp H
  have hn := ringedToposSinglePullbackComparison_naturality E[i,hY,hZ] (-1)
    (system.lineBaseChange sq₁ hX hS hY hT hf hq).hom
  have hm := congrArg (Shift[Z]).map hp
  rw [Functor.map_comp, Functor.map_comp] at hm
  have e₀ := shiftedLinePullback_def.{u+1} E[i.vcomp k,hX,hZ] L _
    (system.lineBaseChange outer hX hS hZ hW hf hr).hom
  have e₁ := (congrArg (dmStackDerivedPullback i hY hZ).map
    (shiftedLinePullback_def.{u+1} E[k,hX,hY] L _
      (system.lineBaseChange sq₁ hX hS hY hT hf hq).hom)).trans
        ((dmStackDerivedPullback i hY hZ).map_comp _ _)
  have e₂ := shiftedLinePullback_def.{u+1} E[i,hY,hZ] _ _
    (system.lineBaseChange sq₂ hY hT hZ hW hq hr).hom
  exact line_chase e₀ e₁ e₂ H' hn hm

end HodgeAtoms
