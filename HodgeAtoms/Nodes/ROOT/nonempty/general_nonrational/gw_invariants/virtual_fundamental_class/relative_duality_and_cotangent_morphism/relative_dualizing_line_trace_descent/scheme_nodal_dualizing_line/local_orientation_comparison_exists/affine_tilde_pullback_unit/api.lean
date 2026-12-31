module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import all TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.AffineTildeComposition

public section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace HodgeAtoms

universe u

private theorem tildePullbackComparison_eq {A B : CommRingCat.{u}} (φ : A ⟶ B) :
    TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso φ = Stacks.AlgebraicGeometry.pullbackTildeIso A B φ := by
  have hΓ : TauCeti.AlgebraicGeometry.pushforwardCompModuleSpecΓFunctorIso φ =
      Stacks.AlgebraicGeometry.pushforwardΓIso A B φ := by
    apply Iso.ext
    ext N x
    exact TauCeti.AlgebraicGeometry.pushforwardCompModuleSpecΓFunctorIso_hom_app_apply φ N x
  refine Stacks.AlgebraicGeometry.eq_pullbackTildeIso_of_conjugateEquiv A B φ _ ?_
  rw [← hΓ]
  exact Stacks.CategoryTheory.conjugateEquiv_leftAdjointUniq_ofNatIsoRight_hom
    ((tilde.adjunction (R := A)).comp (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)))
    (TauCeti.AlgebraicGeometry.pushforwardCompModuleSpecΓFunctorIso φ)
    ((ModuleCat.extendRestrictScalarsAdj φ.hom).comp (tilde.adjunction (R := B)))

/-- At the identity ring map, the comparison of pullback of associated sheaves with
extension of scalars, followed by the tensor left-unit isomorphism, is the pullback unit.
This follows from StacksFrontier's `AlgebraicGeometry.pullbackTildeIso_id` after
identifying its comparison of global sections with TauCeti's. -/
@[blueprint "affine_tilde_pullback_unit"]
theorem affineTildePullbackUnit {A : CommRingCat.{u}} (M : ModuleCat.{u} A) :
    (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
        (CommRingCat.ofHom (algebraMap A A))).app M ≪≫
        (tilde.functor A).mapIso (ModuleCat.extendScalarsAlgebraMapIso (S := A) M) ≪≫
        (tilde.functor A).mapIso (TensorProduct.lid A M).toModuleIso =
      (Scheme.Modules.pullbackCongr (Spec.map_id (R := A))).app ((tilde.functor A).obj M) ≪≫
        (Scheme.Modules.pullbackId (Spec A)).app ((tilde.functor A).obj M) := by
  let T := tilde.functor A
  let e := (ModuleCat.extendScalarsId A).app M
  let c := ModuleCat.extendScalarsAlgebraMapIso (S := A) M
  let l := (TensorProduct.lid A M).toModuleIso
  have hL : e = c ≪≫ l := by
    apply Iso.ext
    apply (Iso.inv_eq_inv e (c ≪≫ l)).1
    apply ModuleCat.hom_ext
    ext m
    change e.inv m = c.inv (l.inv m)
    have hl : l.inv m = (1 : A) ⊗ₜ[A] m := TensorProduct.lid_symm_apply (R := A) m
    exact (ModuleCat.extendScalarsId_inv_app_apply M m).trans
      ((congrArg (fun x => c.inv x) hl).trans
        (ModuleCat.extendScalarsAlgebraMapIso_inv_tmul M (1 : A) m)).symm
  have component {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D] (F : C ⥤ D)
      {G : D ⥤ D} (v : G ≅ 𝟭 D) {H : C ⥤ C} (w : H ≅ 𝟭 C) (X : C) :
      ((Functor.isoWhiskerLeft F v ≪≫ F.rightUnitor ≪≫ F.leftUnitor.symm ≪≫
          Functor.isoWhiskerRight w.symm F).app X) ≪≫ F.mapIso (w.app X) =
        v.app (F.obj X) := by
    apply Iso.ext
    simp only [Iso.app_hom, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
      Functor.whiskerLeft_app, Functor.rightUnitor_hom_app, Iso.symm_hom,
      Functor.leftUnitor_inv_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
      Functor.mapIso_hom, Category.assoc, Category.id_comp, ← Functor.map_comp,
      Iso.inv_hom_id_app]
    rw [F.map_id ((𝟭 C).obj X)]
    exact (congrArg (fun k => v.hom.app (F.obj X) ≫ k)
      (Category.id_comp (𝟙 (F.obj X)))).trans (Category.comp_id _)
  let v := (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso (𝟙 A)).app M
  have h := congrArg (fun t => t.app M) ((tildePullbackComparison_eq (𝟙 A)).trans (Stacks.AlgebraicGeometry.pullbackTildeIso_id A))
  calc
    _ = v ≪≫ T.mapIso (c ≪≫ l) :=
      congrArg (fun t => v ≪≫ t) (T.mapIso_trans c l).symm
    _ = v ≪≫ T.mapIso e := congrArg (fun t => v ≪≫ T.mapIso t) hL.symm
    _ = (Stacks.AlgebraicGeometry.pullbackSpecMapIdIso A).app (T.obj M) :=
      (congrArg (fun t => t ≪≫ T.mapIso e) h).trans
        (component T (Stacks.AlgebraicGeometry.pullbackSpecMapIdIso A) (ModuleCat.extendScalarsId A) M)
    _ = _ := NatIso.trans_app (Scheme.Modules.pullbackCongr (Spec.map_id (R := A)))
      (Scheme.Modules.pullbackId (Spec A)) (T.obj M)

end HodgeAtoms
