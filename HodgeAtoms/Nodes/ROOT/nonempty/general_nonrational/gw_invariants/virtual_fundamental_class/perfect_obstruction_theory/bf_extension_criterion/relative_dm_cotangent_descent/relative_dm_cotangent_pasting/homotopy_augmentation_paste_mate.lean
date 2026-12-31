module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.homotopy_augmentation_paste_helpers

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf Bicategory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace RelativeDmCotangentPresentationMap

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

set_option backward.isDefEq.respectTransparency false in
/-- Mate of a pasted comparison: if `c` is the factorisation cell `σP`, followed
by `e` and `ℓ`, then its transpose evaluated on a section `kk` and restricted
along `r` is the transpose of `ℓ` evaluated on `e` of the unit of `kk`,
restricted along the pasted map. -/
public theorem homotopyPasteHen2Mate
    {XA XM XB : SemiSimplexCategoryᵒᵖ ⥤ Spaces.AlgSpace.{u}}
    {π : XM ⟶ XA} {p : XB ⟶ XM} {m : XB ⟶ XA}
    {σP : RingedToposMorphism.Iso (Ringed m) ((Ringed π).comp (Ringed p))}
    (hm : m = p ≫ π)
    (hσPβ : σP.toGeometricIso.beta =
        eqToIso (congrArg (fun m => (Ringed m).geometric.R) hm) ≪≫
          (@Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
          (SimplicialSpaceEtaleSite.pullbackFunctorCompIso π p) (Type (u + 1)) _
          (SimplicialSpaceEtaleSite.topology XA) (SimplicialSpaceEtaleSite.topology XM)
          (SimplicialSpaceEtaleSite.topology XB)
          (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism π).1
          (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism p).1
          (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism (p ≫ π)).1).symm)
    {Q : Sheaf (SimplicialSpaceEtaleSite.topology XA) (Type (u + 1))}
    {B : Sheaf (SimplicialSpaceEtaleSite.topology XM) (Type (u + 1))}
    {target : Sheaf (SimplicialSpaceEtaleSite.topology XB) (Type (u + 1))}
    (e : (Ringed π).geometric.L.obj Q ⟶ B) (ℓ : (Ringed p).geometric.L.obj B ⟶ target)
    (c : (Ringed m).geometric.L.obj Q ⟶ target)
    (hc : c = σP.toGeometricIso.alpha.hom.app Q ≫ (Ringed p).geometric.L.map e ≫ ℓ)
    {U : SimplicialSpaceEtaleSite XA} {W : SimplicialSpaceEtaleSite XB}
    (r : W ⟶ SimplicialSpaceEtaleSite.pullbackObj m U)
    (kk : Q.obj.obj (Opposite.op U)) :
    target.obj.map r.op
        ((((Ringed m).geometric.adj.homEquiv Q target) c).hom.app (Opposite.op U) kk) =
      target.obj.map
        (r ≫ (eqToIso (congrArg (fun m => SimplicialSpaceEtaleSite.pullbackObj m U) hm)).hom ≫
          (SimplicialSpaceEtaleSite.pullbackFunctorCompIso π p).inv.app U).op
        ((((Ringed p).geometric.adj.homEquiv B target) ℓ).hom.app
          (Opposite.op (SimplicialSpaceEtaleSite.pullbackObj π U))
          (e.hom.app (Opposite.op (SimplicialSpaceEtaleSite.pullbackObj π U))
            ((((Ringed π).geometric.adj.unit.app Q).hom.app (Opposite.op U)) kk))) := by
  have hbeta : ∀ s : ((((Ringed π).comp (Ringed p)).geometric.R.obj target).obj.obj
        (Opposite.op U)),
      target.obj.map r.op ((σP.toGeometricIso.beta.inv.app target).hom.app
          (Opposite.op U) s) =
        target.obj.map
          (r ≫ (eqToIso (congrArg (fun m => SimplicialSpaceEtaleSite.pullbackObj m U) hm)).hom ≫
            (SimplicialSpaceEtaleSite.pullbackFunctorCompIso π p).inv.app U).op s := by
    intro s
    subst hm
    rw [hσPβ]
    erw [Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, NatTrans.comp_app, Category.comp_id,
      Functor.sheafPushforwardContinuousComp'_hom_app_hom_app, eqToIso_refl, Iso.refl_hom,
      Category.id_comp]
    erw [op_comp, Functor.map_comp]
    rfl
  have hσ := geometricIso_homEquiv_whiskerLeft σP.toGeometricIso (Q := Q) (target := target)
    ((Ringed p).geometric.L.map e ≫ ℓ)
  have hsplit : ∀ φ : (Ringed p).geometric.L.obj ((Ringed π).geometric.L.obj Q) ⟶ target,
      ((Ringed π).geometric.adj.comp (Ringed p).geometric.adj).homEquiv Q target φ =
        (Ringed π).geometric.adj.homEquiv Q ((Ringed p).geometric.R.obj target)
          ((Ringed p).geometric.adj.homEquiv ((Ringed π).geometric.L.obj Q) target φ) := by
    intro φ
    rw [Adjunction.comp_homEquiv]
    rfl
  have hcomp : ((Ringed π).comp (Ringed p)).geometric.adj.homEquiv Q target
        ((Ringed p).geometric.L.map e ≫ ℓ) =
      (Ringed π).geometric.adj.homEquiv Q ((Ringed p).geometric.R.obj target)
        (e ≫ (Ringed p).geometric.adj.homEquiv B target ℓ) :=
    (hsplit ((Ringed p).geometric.L.map e ≫ ℓ)).trans
      (congrArg ((Ringed π).geometric.adj.homEquiv Q ((Ringed p).geometric.R.obj target))
        ((Ringed p).geometric.adj.homEquiv_naturality_left e ℓ))
  have hmorph : ((Ringed m).geometric.adj.homEquiv Q target) c =
      (Ringed π).geometric.adj.homEquiv _ _
          (e ≫ (Ringed p).geometric.adj.homEquiv B target ℓ) ≫
        σP.toGeometricIso.beta.inv.app target := by
    rw [hc]
    exact hσ.trans (congrArg (· ≫ σP.toGeometricIso.beta.inv.app target) hcomp)
  rw [hmorph]
  exact hbeta _

end RelativeDmCotangentPresentationMap

end HodgeAtoms.Stack
