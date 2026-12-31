module

public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

/-- Transport an automorphism `θ : prF^* M ≅ prF^* M` to a linearization isomorphism
`prF^* M ≅ (trivialDmStackGroupAction G F).smul^* M` using `trivialDmStackGroupAction_smul_eq_proj`. -/
def trivialActionLinIso {S : Scheme.{u}} (G : Grp (Over S))
    (F : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hF : IsDeligneMumford (StackOver.ofSlice F.val F.property.1 F.property.2).X)
    (hGF : IsDeligneMumford (groupSchemeActionProduct G.X
      (StackOver.ofSlice F.val F.property.1 F.property.2)).X)
    {M : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing
        (StackOver.ofSlice F.val F.property.1 F.property.2).X.toSchPseudofunctor))}
    (θ : (dmModulePullback
        (groupSchemeActionProjectionPseudofunctor G.X
          (StackOver.ofSlice F.val F.property.1 F.property.2)) hF hGF).obj M ≅
      (dmModulePullback
        (groupSchemeActionProjectionPseudofunctor G.X
          (StackOver.ofSlice F.val F.property.1 F.property.2)) hF hGF).obj M) :
    (dmModulePullback
        (groupSchemeActionProjectionPseudofunctor G.X
          (StackOver.ofSlice F.val F.property.1 F.property.2)) hF hGF).obj M ≅
      (dmModulePullback (trivialDmStackGroupAction G F).smul hF hGF).obj M :=
  θ ≪≫ eqToIso (congrArg (fun k => (dmModulePullback k hF hGF).obj M)
    (trivialDmStackGroupAction_smul_eq_proj G F).symm)

theorem trivialActionLinIso_heq {S : Scheme.{u}} (G : Grp (Over S))
    (F : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hF : IsDeligneMumford (StackOver.ofSlice F.val F.property.1 F.property.2).X)
    (hGF : IsDeligneMumford (groupSchemeActionProduct G.X
      (StackOver.ofSlice F.val F.property.1 F.property.2)).X)
    {M : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing
        (StackOver.ofSlice F.val F.property.1 F.property.2).X.toSchPseudofunctor))}
    (θ : (dmModulePullback
        (groupSchemeActionProjectionPseudofunctor G.X
          (StackOver.ofSlice F.val F.property.1 F.property.2)) hF hGF).obj M ≅
      (dmModulePullback
        (groupSchemeActionProjectionPseudofunctor G.X
          (StackOver.ofSlice F.val F.property.1 F.property.2)) hF hGF).obj M) :
    HEq (trivialActionLinIso G F hF hGF θ) θ := by
  have aux : ∀ {C : Type (u + 2)} [Category.{u + 1} C] {X Y Z : C} (e : X ≅ Y) (h : Y = Z),
      HEq (e ≪≫ eqToIso h) e := fun e h => by subst h; simp
  exact aux θ _

/-- The transported linearization is, up to transport, `θ`, as a morphism. -/
theorem trivialActionLinIso_hom_heq {S : Scheme.{u}} (G : Grp (Over S))
    (F : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hF : IsDeligneMumford (StackOver.ofSlice F.val F.property.1 F.property.2).X)
    (hGF : IsDeligneMumford (groupSchemeActionProduct G.X
      (StackOver.ofSlice F.val F.property.1 F.property.2)).X)
    {M : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing
        (StackOver.ofSlice F.val F.property.1 F.property.2).X.toSchPseudofunctor))}
    (θ : (dmModulePullback
        (groupSchemeActionProjectionPseudofunctor G.X
          (StackOver.ofSlice F.val F.property.1 F.property.2)) hF hGF).obj M ≅
      (dmModulePullback
        (groupSchemeActionProjectionPseudofunctor G.X
          (StackOver.ofSlice F.val F.property.1 F.property.2)) hF hGF).obj M) :
    HEq (trivialActionLinIso G F hF hGF θ).hom θ.hom := by
  have aux : ∀ {C : Type (u + 2)} [Category.{u + 1} C] {X Y Z : C} (e : X ≅ Y) (h : Y = Z),
      HEq (e ≪≫ eqToIso h).hom e.hom := fun e h => by subst h; simp
  exact aux θ _

/-- The inverse of the transported linearization is, up to transport, the inverse of `θ`. -/
theorem trivialActionLinIso_inv_heq {S : Scheme.{u}} (G : Grp (Over S))
    (F : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hF : IsDeligneMumford (StackOver.ofSlice F.val F.property.1 F.property.2).X)
    (hGF : IsDeligneMumford (groupSchemeActionProduct G.X
      (StackOver.ofSlice F.val F.property.1 F.property.2)).X)
    {M : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing
        (StackOver.ofSlice F.val F.property.1 F.property.2).X.toSchPseudofunctor))}
    (θ : (dmModulePullback
        (groupSchemeActionProjectionPseudofunctor G.X
          (StackOver.ofSlice F.val F.property.1 F.property.2)) hF hGF).obj M ≅
      (dmModulePullback
        (groupSchemeActionProjectionPseudofunctor G.X
          (StackOver.ofSlice F.val F.property.1 F.property.2)) hF hGF).obj M) :
    HEq (trivialActionLinIso G F hF hGF θ).inv θ.inv := by
  have aux : ∀ {C : Type (u + 2)} [Category.{u + 1} C] {X Y Z : C} (e : X ≅ Y) (h : Y = Z),
      HEq (e ≪≫ eqToIso h).inv e.inv := fun e h => by subst h; simp
  exact aux θ _

end HodgeAtoms
