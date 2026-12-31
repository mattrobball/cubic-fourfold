module

public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.line_roof.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.shiftedLinePullback.finite_locally_free.api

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
/-- The two line comparisons at an invariant family cancel, so that
the action on the shifted dualizing line is the identity. -/
theorem bigJFixed_line_translation
    {X S Y T Z W : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S}
    {k : StackInGroupoids.Hom Y X} {g : StackInGroupoids.Hom T S}
    {q : StackInGroupoids.Hom Y T}
    {i : StackInGroupoids.Hom Z Y} {j : StackInGroupoids.Hom W T}
    {r : StackInGroupoids.Hom Z W}
    {kOuter : StackInGroupoids.Hom Z X} {gOuter : StackInGroupoids.Hom W S}
    {k₂ : StackInGroupoids.Hom Y X} {g₂ : StackInGroupoids.Hom T S}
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
    (sq₁₂ : Square[Y.toSchPseudofunctor; k₂, q; f, g₂])
    (curveCell₂ : Cell[Z,X;i.vcomp k₂,kOuter])
    (baseCell₂ : Cell[W,S;j.vcomp g₂,gOuter])
    (hcoh₂ : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) curveCell₂ f ≪≫
        cartesianSquareCell outer =
      (Pseudofunctor.StrongTrans.associator i k₂ f ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i (cartesianSquareCell sq₁₂) ≪≫
        (Pseudofunctor.StrongTrans.associator i q g₂).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (cartesianSquareCell sq₂) g₂ ≪≫
        Pseudofunctor.StrongTrans.associator r j g₂) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r baseCell₂)
    {tr : SchemeNodalTraceFamily.{u}} (system : NodalTraceDescentSystem tr)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W)
    (hf : hasAffineNodalSchemeCharts f) (hq : hasAffineNodalSchemeCharts q)
    (hr : hasAffineNodalSchemeCharts r) :
    let H := (Shift[X]).obj (system.descent f hX hS hf).data.line
    let ξ := dmEtaleDerivedTriangleComparison k i kOuter curveCell hY hX hZ
    let ξ₂ := dmEtaleDerivedTriangleComparison k₂ i kOuter curveCell₂ hY hX hZ
    ∀ (η : (dmStackDerivedPullback k hX hY).obj H ⟶ (dmStackDerivedPullback k₂ hX hY).obj H),
      η ≫ shiftedLinePullback E[k₂,hX,hY] _ _ (system.lineBaseChange sq₁₂ hX hS hY hT hf hq).hom =
        shiftedLinePullback E[k,hX,hY] _ _ (system.lineBaseChange sq₁ hX hS hY hT hf hq).hom →
      ξ.inv.app H ≫ (dmStackDerivedPullback i hY hZ).map η ≫ ξ₂.hom.app H = 𝟙 _ := by
  intro H ξ ξ₂ η he
  have hfree : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))
      (system.descent f hX hS hf).data.line := by
    have := (system.descent f hX hS hf).data.invertible
    exact ⟨inferInstance, inferInstance⟩
  let l := shiftedLinePullback E[kOuter,hX,hZ] _ _ (system.lineBaseChange outer hX hS hZ hW hf hr).hom
  have : IsIso l := shiftedLinePullback_isIso_of_finiteLocallyFree E[kOuter,hX,hZ] _ _
    (system.lineBaseChange outer hX hS hZ hW hf hr) hfree
  have h := nodalShiftedLine_roofFace sq₁ sq₂ outer curveCell baseCell hcoh system
    hX hS hY hT hZ hW hf hq hr
  have h₂ := nodalShiftedLine_roofFace sq₁₂ sq₂ outer curveCell₂ baseCell₂ hcoh₂ system
    hX hS hY hT hZ hW hf hq hr
  rw [← cancel_mono l, Category.id_comp, Category.assoc, Category.assoc, h₂,
    ← Category.assoc ((dmStackDerivedPullback i hY hZ).map η), ← Functor.map_comp, he,
    ← h, Iso.inv_hom_id_app_assoc]

end HodgeAtoms
