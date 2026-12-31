module
public import HodgeAtoms.Nodes.def.chow.virtual_localization.descended_moving_bundle.vertical_conormal
public import HodgeAtoms.Nodes.def.vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod_fst.api
public import HodgeAtoms.Nodes.def.vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod_snd
import HodgeAtoms.Nodes.def.chow.vector_bundle_flat_pullback_injective.chart_hyperplane_exists.of_trans_identity
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped MonoidalCategory Classical
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
theorem coneSpecialization_axisProjection {T : Scheme.{0}} {V W : FiniteLocallyFreeSheaf T}
    (p : V ⟶ W) (s : Γ(V.obj, ⊤)) (θ : Γ(W.dual.obj, ⊤)) :
    (verticalEvaluation V s).app ⊤ ((FiniteLocallyFreeSheaf.dualFunctor.map p.op).hom.app ⊤ θ) =
      (verticalEvaluation W (p.hom.app ⊤ s)).app ⊤ θ := by
  suffices (FiniteLocallyFreeSheaf.dualFunctor.map p.op).hom ≫ verticalEvaluation V s =
      verticalEvaluation W (p.hom.app ⊤ s) from
    congrArg (fun f => Scheme.Modules.Hom.app f ⊤ θ) this
  have h : (Scheme.Modules.unitHomEquivTop W.obj).symm (p.hom.app ⊤ s) =
      (Scheme.Modules.unitHomEquivTop V.obj).symm s ≫ p.hom := by
    apply (Scheme.Modules.unitHomEquivTop W.obj).symm_apply_eq.mpr
    rw [Scheme.Modules.unitHomEquivTop_comp, Equiv.apply_symm_apply]
  unfold verticalEvaluation
  rw [h, MonoidalClosed.pre_map]
  simp only [NatTrans.comp_app, Category.assoc]
  rfl
set_option quotPrecheck false in
local notation "S(" Q "," x "," b ")" =>
  ((Scheme.Modules.pullbackId (x).base).hom.app ((Q).pullback x).obj).app ⊤
    (((Q).pullbackIso x).hom.app (op (Over.mk (𝟙 x))) b)
theorem coneSpecialization_axisIdentity {X : StackInGroupoids.{0}}
    (Q U : StackFiniteLocallyFreeModule X) (x : X.toSchPseudofunctor.CoGrothendieck)
    (b : (stackFiniteLocallyFree_biprod Q U).carrier.val.obj (op x)) :
    let L := stackFiniteLocallyFree_biprod Q U
    let V := Q.pullback x
    let W := U.pullback x
    S(L,x,b) = (show Γ((V ⊞ W).obj, ⊤) from b) := by
  intro L V W
  have cancel (M : StackFiniteLocallyFreeModule X) (s : Γ((M.pullback x).obj, ⊤)) :
      S(M,x,(M.pullbackIso x).inv.app (op (Over.mk (𝟙 x)))
        (((Scheme.Modules.pullbackId x.base).inv.app (M.pullback x).obj).app ⊤ s)) = s := by
    exact (congrArg (fun g => ((Scheme.Modules.pullbackId x.base).hom.app (M.pullback x).obj).app ⊤
      (g.app (op (Over.mk (𝟙 x))) (((Scheme.Modules.pullbackId x.base).inv.app
        (M.pullback x).obj).app ⊤ s))) (M.pullbackIso x).inv_hom_id).trans
          (congrArg (fun a => Scheme.Modules.Hom.app a ⊤ s)
            ((Scheme.Modules.pullbackId x.base).inv_hom_id_app _))
  have h := stackFiniteLocallyFree_ofTrans_identity_slice
    (fun y => Q.pullback y ⊞ U.pullback y)
    (fun f => finiteLocallyFree_pullbackBiprodIso f.base (Q.pullback _) (U.pullback _) ≪≫
      biprod.mapIso (stackFiniteLocallyFree_trans Q f) (stackFiniteLocallyFree_trans U f))
    (stackFiniteLocallyFree_biprod_trans_id Q U)
    (fun f g => stackFiniteLocallyFree_biprod_trans_comp Q U f g) x
  let t : Γ((V ⊞ W).obj, ⊤) := b
  have he : (L.pullbackIso x).inv.app (op (Over.mk (𝟙 x)))
      (((Scheme.Modules.pullbackId x.base).inv.app (L.pullback x).obj).app ⊤ t) = b :=
    congrArg (fun a => a.hom t) h
  exact (congrArg (fun a => S(L,x,a)) he.symm).trans (cancel L t)

theorem coneSpecialization_axisBiprod {X : StackInGroupoids.{0}}
    (Q U : StackFiniteLocallyFreeModule X) (x : X.toSchPseudofunctor.CoGrothendieck)
    (b : (stackFiniteLocallyFree_biprod Q U).carrier.val.obj (op x)) :
    let L := stackFiniteLocallyFree_biprod Q U
    let V := Q.pullback x
    let W := U.pullback x
    let p := stackFiniteLocallyFree_biprod_fst Q U
    let q := stackFiniteLocallyFree_biprod_snd Q U
    (∀ θ : Γ(V.dual.obj, ⊤), (verticalEvaluation (L.pullback x) S(L,x,b)).app ⊤
      ((FiniteLocallyFreeSheaf.dualFunctor.map (biprod.fst : V ⊞ W ⟶ V).op).hom.app ⊤ θ) =
        (verticalEvaluation V S(Q,x,p.val.app (op x) b)).app ⊤ θ) ∧
    (∀ θ : Γ(W.dual.obj, ⊤), (verticalEvaluation (L.pullback x) S(L,x,b)).app ⊤
      ((FiniteLocallyFreeSheaf.dualFunctor.map (biprod.snd : V ⊞ W ⟶ W).op).hom.app ⊤ θ) =
        (verticalEvaluation W S(U,x,q.val.app (op x) b)).app ⊤ θ) := by
  intro L V W p q
  have cancel (M : StackFiniteLocallyFreeModule X) (s : Γ((M.pullback x).obj, ⊤)) :
      S(M,x,(M.pullbackIso x).inv.app (op (Over.mk (𝟙 x)))
        (((Scheme.Modules.pullbackId x.base).inv.app (M.pullback x).obj).app ⊤ s)) = s := by
    exact (congrArg (fun g => ((Scheme.Modules.pullbackId x.base).hom.app (M.pullback x).obj).app ⊤
      (g.app (op (Over.mk (𝟙 x))) (((Scheme.Modules.pullbackId x.base).inv.app
        (M.pullback x).obj).app ⊤ s))) (M.pullbackIso x).inv_hom_id).trans
          (congrArg (fun a => Scheme.Modules.Hom.app a ⊤ s)
            ((Scheme.Modules.pullbackId x.base).inv_hom_id_app _))
  have hb := coneSpecialization_axisIdentity Q U x b
  dsimp only at hb
  constructor
  · intro θ
    refine (coneSpecialization_axisProjection (biprod.fst : V ⊞ W ⟶ V) S(L,x,b) θ).trans ?_
    unfold p
    rw [hb, stackFiniteLocallyFree_biprod_fst_app]
    exact congrArg (fun z => (verticalEvaluation V z).app ⊤ θ) (cancel Q _).symm
  · intro θ
    refine (coneSpecialization_axisProjection (biprod.snd : V ⊞ W ⟶ W) S(L,x,b) θ).trans ?_
    unfold q
    rw [hb, stackFiniteLocallyFree_biprod_snd_app]
    exact congrArg (fun z => (verticalEvaluation W z).app ⊤ θ) (cancel U _).symm
end HodgeAtoms.Stack
