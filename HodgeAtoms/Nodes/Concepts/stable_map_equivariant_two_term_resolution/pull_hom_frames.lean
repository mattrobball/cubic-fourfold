module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.Free.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import StacksFrontier.AlgebraicGeometry.Descent.PullbackSectionsSheaf.HomPresheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_transport
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackFreeComp

public section
universe u
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open Stacks.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- The free module with basis `I` on `X`. -/
local notation3 "fr[" X ", " I "]" => SheafOfModules.free (R := Scheme.ringCatSheaf X) I
/-- The identification of the pullback of the free module with the free module. -/
local notation3 "pf[" f ", " I "]" =>
  SheafOfModules.pullbackObjFreeIso (Scheme.Hom.toRingCatSheafHom f) I

/-- Pulling back a morphism out of the pulled back free module, read as a morphism out of the free
module. -/
theorem freeIso_inv_comp_pullHom {P T T' : Scheme.{u}} (b : T' ⟶ T) (t : T ⟶ P) (t' : T' ⟶ P)
    (w : b ≫ t = t') (I : Type u) (V : P.Modules)
    (φ : (Scheme.Modules.pullback t).obj fr[P, I] ⟶ (Scheme.Modules.pullback t).obj V) :
    pf[t', I].inv ≫ (Pseudofunctor.LocallyDiscreteOpToCat.pullHom
        (F := modulePullbackPseudofunctor) φ b t' t' w w :
        (Scheme.Modules.pullback t').obj fr[P, I] ⟶ (Scheme.Modules.pullback t').obj V) =
      pf[b, I].inv ≫ (Scheme.Modules.pullback b).map (pf[t, I].inv ≫ φ) ≫
        (Scheme.Modules.pullbackComp b t).hom.app V ≫
          (Scheme.Modules.pullbackCongr w).hom.app V := by
  subst w
  refine (congrArg (fun k => pf[b ≫ t, I].inv ≫ k)
    (modulePullbackPseudofunctor_pullHom b t (b ≫ t) rfl fr[P, I] V φ)).trans ?_
  have h : (Scheme.Modules.pullbackComp b t).app fr[P, I] ≪≫ pf[b ≫ t, I] =
      (Scheme.Modules.pullback b).mapIso pf[t, I] ≪≫ pf[b, I] :=
    Iso.ext (Stacks.SheafOfModules.pullbackComp_hom_app_free_comp_pullbackObjFreeIso_hom
      t.toRingCatSheafHom b.toRingCatSheafHom I)
  have h' : pf[b ≫ t, I].inv ≫ (Scheme.Modules.pullbackComp b t).inv.app fr[P, I] =
      pf[b, I].inv ≫ (Scheme.Modules.pullback b).map pf[t, I].inv := congrArg Iso.inv h
  have hc : (Scheme.Modules.pullbackCongr (rfl : b ≫ t = b ≫ t)).inv.app fr[P, I] = 𝟙 _ := by
    simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_inv]
    rfl
  refine (congrArg (fun k => pf[b ≫ t, I].inv ≫ k)
    ((congrArg (fun k => k ≫ _) hc).trans (Category.id_comp _))).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (fun k => k ≫ _) h').trans ?_)
  refine (Category.assoc _ _ _).trans (congrArg (fun k => pf[b, I].inv ≫ k) ?_)
  refine (Category.assoc _ _ _).symm.trans (congrArg (fun k => k ≫ _) ?_)
  exact ((Scheme.Modules.pullback b).map_comp _ _).symm

/-- Changing the basis of the free module commutes with pulling back morphisms out of the pulled
back free module. -/
theorem pullHom_change_basis {P T T' : Scheme.{u}} (b : T' ⟶ T) (t : T ⟶ P) (t' : T' ⟶ P)
    (w : b ≫ t = t') (I : Type u) (V : P.Modules) (g : fr[T, I] ≅ fr[T, I])
    (g' : fr[T', I] ≅ fr[T', I])
    (hg : (Scheme.Modules.pullback b).map g.hom ≫ pf[b, I].hom = pf[b, I].hom ≫ g'.hom)
    (φ : (Scheme.Modules.pullback t).obj fr[P, I] ⟶ (Scheme.Modules.pullback t).obj V) :
    (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := modulePullbackPseudofunctor)
        (pf[t, I].hom ≫ g.inv ≫ pf[t, I].inv ≫ φ) b t' t' w w :
        (Scheme.Modules.pullback t').obj fr[P, I] ⟶ (Scheme.Modules.pullback t').obj V) =
      pf[t', I].hom ≫ g'.inv ≫ pf[t', I].inv ≫
        (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := modulePullbackPseudofunctor)
          φ b t' t' w w :
          (Scheme.Modules.pullback t').obj fr[P, I] ⟶ (Scheme.Modules.pullback t').obj V) := by
  refine (Iso.inv_comp_eq pf[t', I]).mp ?_
  refine (freeIso_inv_comp_pullHom b t t' w I V _).trans ?_
  have h1 : pf[t, I].inv ≫ pf[t, I].hom ≫ g.inv ≫ pf[t, I].inv ≫ φ =
      g.inv ≫ pf[t, I].inv ≫ φ := Iso.inv_hom_id_assoc _ _
  refine (congrArg (fun k => pf[b, I].inv ≫ (Scheme.Modules.pullback b).map k ≫ _) h1).trans ?_
  refine (framePull_precomp b I ((Scheme.Modules.pullback t).obj V) _ g g' (pf[t, I].inv ≫ φ)
    _ hg).trans ?_
  exact congrArg (fun k => g'.inv ≫ k) (freeIso_inv_comp_pullHom b t t' w I V φ).symm

end HodgeAtoms.Stack
