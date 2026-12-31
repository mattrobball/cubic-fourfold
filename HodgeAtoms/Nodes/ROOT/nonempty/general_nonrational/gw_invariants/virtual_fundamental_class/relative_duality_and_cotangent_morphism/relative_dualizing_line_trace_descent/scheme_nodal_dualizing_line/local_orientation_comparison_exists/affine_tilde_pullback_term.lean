module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import StacksFrontier.AlgebraicGeometry.PolarizedAlgebraization.PullbackCoherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_tilde_pullback_unit.api

public section

open CategoryTheory AlgebraicGeometry Scheme.Modules
open scoped TensorProduct

namespace HodgeAtoms

universe u

/-- The iterated affine pullback of a chart term at the identity ring map transports
the chart isomorphism along equality of the chart maps, with scalar extension
implemented by insertion of `1` in the tensor product. -/
@[blueprint "affine_tilde_pullback_term"]
theorem affineTildePullbackTerm {A : CommRingCat.{u}} {W : Scheme.{u}}
    (f : Spec A ⟶ W) {E : W.Modules} {M : ModuleCat.{u} A}
    (e : (pullback f).obj E ≅ (tilde.functor A).obj M) :
    let ρ := Spec.map (CommRingCat.ofHom (algebraMap A A))
    ∀ (h : f = ρ ≫ f),
      (pullbackComp ρ f).symm.app E ≪≫ (pullback ρ).mapIso e ≪≫
        (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
          (CommRingCat.ofHom (algebraMap A A))).app M ≪≫
        (tilde.functor A).mapIso (ModuleCat.extendScalarsAlgebraMapIso (S := A) M) =
      ((pullbackCongr h).app E).symm ≪≫ e ≪≫
        (tilde.functor A).mapIso (TensorProduct.lid A M).symm.toModuleIso := by
  intro ρ h
  let F := tilde.functor A
  let L := (TensorProduct.lid A M).toModuleIso
  let U := (pullbackCongr (Spec.map_id (R := A))).app (F.obj M) ≪≫
    (pullbackId (Spec A)).app (F.obj M)
  let P := (pullbackComp ρ f).symm.app E
  let Q := (pullback ρ).mapIso e
  have termUnit {r : Spec A ⟶ Spec A} (hr : r = 𝟙 _) (h' : f = r ≫ f) :
      (pullbackComp r f).symm.app E ≪≫
          (pullback r).mapIso e ≪≫
          (pullbackCongr hr).app (F.obj M) ≪≫ (pullbackId (Spec A)).app (F.obj M) =
        ((pullbackCongr h').app E).symm ≪≫ e := by
    subst r
    apply Iso.ext
    have hNat : (pullback (𝟙 (Spec A))).map e.hom ≫ (pullbackId (Spec A)).hom.app (F.obj M) =
        (pullbackId (Spec A)).hom.app ((pullback f).obj E) ≫ e.hom :=
      (pullbackId (Spec A)).hom.naturality e.hom
    simp only [Iso.app_hom, Iso.symm_hom, Iso.trans_hom, Functor.mapIso_hom,
      Stacks.PolarizedAlgebraization.pullbackCongr_hom_app_eq_eqToHom,
      eqToHom_refl]
    rw [Category.id_comp ((pullbackId (Spec A)).hom.app (F.obj M)), hNat,
      ← Category.assoc, pseudofunctor_right_unitality_app f E]
    have hc : (pullbackCongr h').app E =
        eqToIso (congrArg (fun g : Spec A ⟶ W => (pullback g).obj E) h') := by
      apply Iso.ext
      rw [Iso.app_hom, Stacks.PolarizedAlgebraization.pullbackCongr_hom_app_eq_eqToHom, eqToIso.hom]
    rw [hc, eqToIso.inv]
  let t := (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
    (CommRingCat.ofHom (algebraMap A A))).app M
  let b := F.mapIso (ModuleCat.extendScalarsAlgebraMapIso (S := A) M)
  have cancelL : F.mapIso L ≪≫ F.mapIso L.symm = Iso.refl _ := by
    rw [← F.mapIso_trans, Iso.self_symm_id, Functor.mapIso_refl]
  have hLeft : (t ≪≫ b ≪≫ F.mapIso L) ≪≫ F.mapIso L.symm = t ≪≫ b := by
    rw [Iso.trans_assoc t, Iso.trans_assoc b, cancelL, Iso.trans_refl]
  have hScalar : t ≪≫ b = U ≪≫ F.mapIso L.symm :=
    hLeft.symm.trans (congrArg (fun j => j ≪≫ F.mapIso L.symm) (affineTildePullbackUnit M))
  have hu : P ≪≫ Q ≪≫ U = ((pullbackCongr h).app E).symm ≪≫ e :=
    termUnit (Spec.map_id (R := A)) h
  calc
    _ = P ≪≫ Q ≪≫ U ≪≫ F.mapIso L.symm :=
      congrArg (fun k => P ≪≫ Q ≪≫ k) hScalar
    _ = (P ≪≫ Q ≪≫ U) ≪≫ F.mapIso L.symm :=
      ((Iso.trans_assoc P (Q ≪≫ U) (F.mapIso L.symm)).trans
        (congrArg (fun k => P ≪≫ k) (Iso.trans_assoc Q U (F.mapIso L.symm)))).symm
    _ = _ := (congrArg (fun k => k ≪≫ F.mapIso L.symm) hu).trans (Iso.trans_assoc _ _ _)

end HodgeAtoms
