module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection.laws
public import TauCeti.CategoryTheory.Monoidal.Rigid.DoubleDual
import TauCeti.Algebra.Category.ModuleCat.Sheaf.InternalHom.Basic

public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.dual_ends
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.dual_exact
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.reflect_exact
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension.ranks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_perfect_pullback_chart_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.grr_etale_frames
public section
open CategoryTheory Opposite MonoidalCategory MonoidalClosed
open scoped TensorProduct
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w
set_option backward.isDefEq.respectTransparency false in
theorem evaluateSheafDualSection_doubleDual
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} (M : SheafOfModules.{w} (ringCatSheaf R)) (W : C)
    (x : M.val.obj (op W)) (s : M.dual.val.obj (op W)) :
    evaluateSheafDualSection R M.dual W s ((TauCeti.doubleDualMap M).val.app (op W) x) =
      evaluateSheafDualSection R M W x s := by
  let F := SheafOfModules.forget (ringCatSheaf R)
  let O := 𝟙_ (SheafOfModules.{w} (ringCatSheaf R))
  let d := TauCeti.doubleDualMap M
  have h :
      M.dual.val ◁ d.val ≫ Functor.LaxMonoidal.μ F M.dual M.dual.dual ≫
          ((ihom.ev M.dual).app O).val =
      (β_ M.dual.val M.val).hom ≫ Functor.LaxMonoidal.μ F M M.dual ≫
          ((ihom.ev M).app O).val := by
    have h₁ := Functor.LaxMonoidal.μ_natural_right F M.dual d
    have h₂ := Functor.LaxBraided.braided (F := F) M.dual M
    have h₃ := congrArg (fun m => F.map m) (TauCeti.whiskerLeft_doubleDualMap_comp_ev M)
    rw [Functor.map_comp, Functor.map_comp] at h₃
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₃).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans (Category.assoc _ _ _))))))
  have H := congrArg (fun k => k.app (op W)) h
  simp only [PresheafOfModules.comp_app] at H
  have hw : (M.dual.val ◁ d.val).app (op W) (s ⊗ₜ[R.obj.obj (op W)] x) =
      s ⊗ₜ[R.obj.obj (op W)] d.val.app (op W) x :=
    ModuleCat.MonoidalCategory.whiskerLeft_apply (R := R.obj.obj (op W))
      (M.dual.val.obj (op W)) (d.val.app (op W)) s x
  have hb : (β_ M.dual.val M.val).hom.app (op W) (s ⊗ₜ[R.obj.obj (op W)] x) =
      x ⊗ₜ[R.obj.obj (op W)] s :=
    ModuleCat.MonoidalCategory.braiding_hom_apply (R := R.obj.obj (op W))
      (M := M.dual.val.obj (op W)) (N := M.val.obj (op W)) s x
  have ht := congrArg (fun k => k (s ⊗ₜ[R.obj.obj (op W)] x)) H
  simp only [ModuleCat.comp_apply, hw, hb] at ht
  rw [evaluateSheafDualSection_eq, evaluateSheafDualSection_eq]
  exact (SheafOfModules.ihom_ev_app_tmul M.dual O W s (d.val.app (op W) x)).symm.trans
    (ht.trans (SheafOfModules.ihom_ev_app_tmul M O W x s))

end HodgeAtoms.Stack


namespace HodgeAtoms
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false in
theorem coneSpecialization_dualTranspose {W : StackInGroupoids.{0}}
    (M U P : DifferentialStackModules W)
    (hM : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing W.toSchPseudofunctor)) M)
    (e : U ≅ M) (d : P ≅ M.dual) :
    ∃ u : U ≅ P.dual, ∀ (Z : AlgebraicSpaceEtaleObject W.toSchPseudofunctor)
      (v : U.val.obj (op Z)) (t : P.val.obj (op Z)),
      evaluateSheafDualSection (structureSheafCommRing W.toSchPseudofunctor) P Z t
        (u.hom.val.app (op Z) v) =
      evaluateSheafDualSection (structureSheafCommRing W.toSchPseudofunctor) M Z
        (e.hom.val.app (op Z) v) (d.hom.val.app (op Z) t) := by
  have : IsIso (TauCeti.dualTensorIhom M) :=
    isIso_dualTensorIhom_of_isFiniteLocallyFree (structureSheafCommRing W.toSchPseudofunctor) M hM
  let : ExactPairing M.dual M := TauCeti.exactPairingOfIsIsoDualTensorIhom
  have : IsIso (TauCeti.doubleDualMap M) := TauCeti.isIso_doubleDualMap_of_exactPairing M.dual
  let O := SheafOfModules.unit (ringCatSheaf (structureSheafCommRing W.toSchPseudofunctor))
  refine ⟨e ≪≫ asIso (TauCeti.doubleDualMap M) ≪≫ asIso ((pre d.hom).app O), ?_⟩
  intro Z v t
  exact (evaluateSheafDualSection_pre d.hom t
    ((TauCeti.doubleDualMap M).val.app (op Z) (e.hom.val.app (op Z) v))).trans
      (evaluateSheafDualSection_doubleDual M Z _ _)
end HodgeAtoms

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pretriangulated CategoryTheory.Limits
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option autoImplicit false
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
open TauCeti.SheafOfModules (ringCatSheaf)
set_option backward.isDefEq.respectTransparency false in
theorem coneSpecialization_dualInclusion {W : StackInGroupoids.{0}}
    {M U P A D Y : DifferentialStackModules W}
    (e : U ≅ M) (d : D ≅ M.dual) (ε : D ≅ P)
    (u : U ≅ P.dual) (hu : ∀ (Z : AlgebraicSpaceEtaleObject W.toSchPseudofunctor)
      (v : U.val.obj (op Z)) (t : P.val.obj (op Z)),
      evaluateSheafDualSection (structureSheafCommRing W.toSchPseudofunctor) P Z t
        (u.hom.val.app (op Z) v) =
      evaluateSheafDualSection (structureSheafCommRing W.toSchPseudofunctor) M Z
        (e.hom.val.app (op Z) v) ((ε.symm ≪≫ d).hom.val.app (op Z) t))
    (g : Y ⟶ P) (a : A ≅ Y.dual) (j : U ⟶ A)
    (hj : j ≫ a.hom = u.hom ≫ (pre g).app (SheafOfModules.unit _)) :
    ∀ (Z : AlgebraicSpaceEtaleObject W.toSchPseudofunctor)
      (v : U.val.obj (op Z)) (t : Y.val.obj (op Z)),
      evaluateSheafDualSection (structureSheafCommRing W.toSchPseudofunctor) Y Z t
        (a.hom.val.app (op Z) (j.val.app (op Z) v)) =
      evaluateSheafDualSection (structureSheafCommRing W.toSchPseudofunctor) M Z
        (e.hom.val.app (op Z) v) (d.hom.val.app (op Z) (ε.inv.val.app (op Z) (g.val.app (op Z) t))) := by
  intro Z v t
  have hv := congrArg (fun m => m.val.app (op Z) v) hj
  exact (congrArg (fun s => evaluateSheafDualSection (structureSheafCommRing W.toSchPseudofunctor)
    Y Z t s) hv).trans
    ((evaluateSheafDualSection_pre g t (u.hom.val.app (op Z) v)).trans (hu Z v _))

@[blueprint "HodgeAtoms.coneSpecialization_dualPairing"]
theorem coneSpecialization_dualPairing
    {k : Type} [Field k] {W : StackOver (Spec (CommRingCat.of k))}
    (hW : IsSeparatedDMFiniteType W) (N U A Q : StackFiniteLocallyFreeModule W.X)
    (X Y P : DifferentialStackModules W.X)
    (hX : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing W.X.toSchPseudofunctor)) X)
    (hY : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing W.X.toSchPseudofunctor)) Y)
    (ε : (SheafOfModules.restrictScalars (structureSheafComparison W.X).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N)) ≅ P)
    (f : X ⟶ Y) (g : Y ⟶ P) (zero : f ≫ g = 0)
    (hs : (ShortComplex.mk f g zero).ShortExact) :
    let R := SheafOfModules.restrictScalars.{1} (structureSheafComparison W.X).hom
    ∀ (a : R.obj (stackFiniteLocallyFree_toEtale A) ≅ Y.dual)
      (q' : R.obj (stackFiniteLocallyFree_toEtale Q) ≅ X.dual)
      (e : R.obj (stackFiniteLocallyFree_toEtale U) ≅ R.obj (stackFiniteLocallyFree_toEtale N))
      (d : R.obj (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N)) ≅
        (R.obj (stackFiniteLocallyFree_toEtale N)).dual),
    ∃ (j : U.carrier ⟶ A.carrier) (p' : A.carrier ⟶ Q.carrier) (h : j ≫ p' = 0)
      (eN : R.obj (stackFiniteLocallyFree_toEtale U) ≅ P.dual),
      Nonempty (Limits.IsLimit (Limits.KernelFork.ofι j h)) ∧
      (∀ x : W.X.toSchPseudofunctor.CoGrothendieck, IsAffine x.base →
        Function.Surjective (p'.val.app (Opposite.op x))) ∧
      R.map (stackFiniteLocallyFree_toEtaleMap j) ≫ a.hom =
        eN.hom ≫ (MonoidalClosed.pre g).app (SheafOfModules.unit _) ∧
      R.map (stackFiniteLocallyFree_toEtaleMap p') ≫ q'.hom =
        a.hom ≫ (MonoidalClosed.pre f).app (SheafOfModules.unit _) ∧
      ∀ (Z : AlgebraicSpaceEtaleObject W.X.toSchPseudofunctor)
        (v : (R.obj (stackFiniteLocallyFree_toEtale U)).val.obj (op Z))
        (t : Y.val.obj (op Z)),
        evaluateSheafDualSection (structureSheafCommRing W.X.toSchPseudofunctor)
          Y Z t
          (a.hom.val.app (op Z) ((R.map (stackFiniteLocallyFree_toEtaleMap j)).val.app (op Z) v)) =
        evaluateSheafDualSection (structureSheafCommRing W.X.toSchPseudofunctor)
          (R.obj (stackFiniteLocallyFree_toEtale N)) Z (e.hom.val.app (op Z) v)
          (d.hom.val.app (op Z) (ε.inv.val.app (op Z) (g.val.app (op Z) t))) := by
  intro R a q' e d
  have hN : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing W.X.toSchPseudofunctor))
      (R.obj (stackFiniteLocallyFree_toEtale N)) := by
    let : CategoryTheory.Limits.HasPullbacks (AlgebraicSpaceEtaleObject W.X.toSchPseudofunctor) :=
      etaleSite_hasPullbacks W.X.toSchPseudofunctor
    obtain ⟨q0,h0,h0'⟩ := stackFiniteLocallyFree_toEtale_finiteLocalFrames hW.1 N
    have : q0.IsLocallyFreeData := h0
    have : q0.IsFiniteType := h0'
    exact restrictScalarsIso_isFiniteLocallyFree (structureSheafComparison W.X)
      (stackFiniteLocallyFree_toEtale N) ⟨q0.isLocallyFree,q0.isFinitePresentation⟩
  obtain ⟨u,hu⟩ := coneSpecialization_dualTranspose (W := W.X) _ _ P hN e (ε.symm ≪≫ d)
  have hP := (coneSpecialization_dualSub (W := W.X) hW.1 N P ε).1
  obtain ⟨j,p',h,z,he,hj,hp⟩ := coneSpecialization_dualLift (k := k) (W := W) hW U A Q
    (ShortComplex.mk f g zero) hs hX hY hP u a q'
  have hr := coneSpecialization_reflectExact hW U A Q j p' h z he
  refine ⟨j,p',h,u,hr.1,hr.2,hj,hp,?_⟩
  exact coneSpecialization_dualInclusion (W := W.X) e d ε u hu g a
    (R.map (stackFiniteLocallyFree_toEtaleMap j)) hj

end HodgeAtoms
