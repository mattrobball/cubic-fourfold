module
public import HodgeAtoms.Nodes.def.chow.virtual_localization.descended_moving_bundle.vertical_conormal
import HodgeAtoms.Nodes.def.vector_bundle_projective_completion_chart_package.stack_carrier_projection_naturality
public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open Pseudofunctor.CoGrothendieck (map)
open scoped MonoidalCategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
variable {W : StackInGroupoids.{0}}
set_option quotPrecheck false in
local notation "S(" Q "," x "," b ")" =>
  ((Scheme.Modules.pullbackId (x).base).hom.app ((Q).pullback x).obj).app ⊤
    (((Q).pullbackIso x).hom.app (op (Over.mk (𝟙 x))) b)
set_option quotPrecheck false in
local notation "P(" Q "," k "," θ ")" =>
  (dualPullbackIsoOfIso (k).base _ _ (stackFiniteLocallyFree_trans Q k)).hom.app ⊤
    (Scheme.Hom.pullbackSections (k).base _ ⊤ θ)

theorem coneSpecialization_axisDual (Q : StackFiniteLocallyFreeModule W)
    {z x : W.toSchPseudofunctor.CoGrothendieck} (k : z ⟶ x)
    (θ : Γ((Q.pullback x).dual.obj, ⊤)) (b : Q.carrier.val.obj (op x)) :
    (verticalEvaluation (Q.pullback z) S(Q,z,Q.carrier.val.map k.op b)).app ⊤ P(Q,k,θ) =
      k.base.appTop ((verticalEvaluation (Q.pullback x) S(Q,x,b)).app ⊤ θ) := by
  let c (x : W.toSchPseudofunctor.CoGrothendieck) :
      Γ((Q.pullback x).obj, ⊤) ≃ Q.carrier.val.obj (op x) :=
    { toFun := fun s => (Q.pullbackIso x).inv.app (op (Over.mk (𝟙 x)))
        (((Scheme.Modules.pullbackId x.base).inv.app (Q.pullback x).obj).app ⊤ s)
      invFun := fun t => ((Scheme.Modules.pullbackId x.base).hom.app (Q.pullback x).obj).app ⊤
        ((Q.pullbackIso x).hom.app (op (Over.mk (𝟙 x))) t)
      left_inv := by
        intro s
        have h := congrArg (fun a => a.app (op (Over.mk (𝟙 x)))
          (((Scheme.Modules.pullbackId x.base).inv.app (Q.pullback x).obj).app ⊤ s)) (Q.pullbackIso x).inv_hom_id
        exact (congrArg (fun z => ((Scheme.Modules.pullbackId x.base).hom.app (Q.pullback x).obj).app ⊤ z) h).trans
          (congrArg (fun a => Scheme.Modules.Hom.app a ⊤ s)
            ((Scheme.Modules.pullbackId x.base).inv_hom_id_app _))
      right_inv := by
        intro t
        have h := congrArg (fun a => Scheme.Modules.Hom.app a ⊤
          ((Q.pullbackIso x).hom.app (op (Over.mk (𝟙 x))) t))
            ((Scheme.Modules.pullbackId x.base).hom_inv_id_app (Q.pullback x).obj)
        exact (congrArg (fun z => (Q.pullbackIso x).inv.app (op (Over.mk (𝟙 x))) z) h).trans
          (congrArg (fun a => a.app (op (Over.mk (𝟙 x))) t) (Q.pullbackIso x).hom_inv_id) }
  have h := verticalEvaluation_baseChange k.base _ _ (stackFiniteLocallyFree_trans Q k)
    S(Q,x,b) S(Q,z,Q.carrier.val.map k.op b) (by
      apply (c z).injective
      refine (stackFiniteLocallyFree_carrierProjection_naturality Q k.op S(Q,x,b)).trans ?_
      change Q.carrier.val.map k.op (c x ((c x).symm b)) =
        c z ((c z).symm (Q.carrier.val.map k.op b))
      erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply])
  refine (congrArg (fun g => Scheme.Modules.Hom.app g ⊤
    (k.base.pullbackSections (Q.pullback x).dual.obj ⊤ θ)) h.symm).trans ?_
  refine Eq.trans (congrArg (fun a => (Scheme.Modules.pullbackObjUnitIso k.base).hom.app ⊤ a)
    (Scheme.Hom.pullbackSections_naturality k.base _ ⊤
      (verticalEvaluation (Q.pullback x) S(Q,x,b)) θ)) ?_
  have hw := Scheme.Hom.pullbackObjUnitIso_hom_app_pullbackSections_ε k.base ⊤
    ((verticalEvaluation (Q.pullback x) S(Q,x,b)).app ⊤ θ)
  simp only [Scheme.Modules.sectionsFunctor_ε] at hw
  exact hw
end HodgeAtoms.Stack
