module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.restriction

/-!
# The chart-realization restriction map of an identity arrow

New-layer restatement (all schemes of a universe `u`, no base; algebraic spaces are TauCeti's
`AlgSpace`) of the old `chartRealizationRestrictionIdentity` (stated there over `Spec ℂ` at
universe 0; nothing in it uses the complex numbers).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The restriction map selected for the identity arrow on a chart is the identity map on the
chart-realization fibre. -/
@[blueprint "def.stack_layer.users.obstruction_theory.restriction_identity"]
theorem chartRealizationRestrictionIdentity (X : AlgSpace.{u}) (Z : Scheme.{u})
    (g : X ⟶ AlgSpace.ofScheme.obj Z)
    (N : Z.Modules) (hN : N.IsQuasicoherent)
    (A : (InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))ᵒᵖ) :
    chartRealizationRestriction X Z g N hN A A (𝟙 A) =
      𝟙 (AddCommGrpCat.of (chartRealizationFibre X Z g N hN A)) := by
  have hk : AlgSpace.ofScheme.preimage ((Opposite.unop A).chart.inv ≫ (𝟙 A).unop.hom.φ ≫
      (Opposite.unop A).chart.hom) = 𝟙 (Opposite.unop A).U := by
    apply CategoryTheory.Functor.map_injective AlgSpace.ofScheme
    simp only [CategoryTheory.Functor.map_preimage, CategoryTheory.Functor.map_id]
    rw [show (𝟙 A).unop.hom.φ = 𝟙 (Opposite.unop A).object.V from rfl]
    cat_disch
  unfold chartRealizationRestriction
  generalize hcl : chartRealizationRestriction._proof_3 X Z g A A (𝟙 A) = hb
  clear hcl
  revert hb
  rw [hk]
  intro hb
  dsimp only
  ext x
  simp only [AddCommGrpCat.hom_ofHom, ConcreteCategory.id_apply]
  show (ModuleCat.Hom.hom
      (((Scheme.Modules.pullbackPushforwardAdjunction (𝟙 (Opposite.unop A).U)).unit.app
            ((Scheme.Modules.pullback
              (schemeChartToBase (Opposite.unop A) (HodgeAtoms.Stack.ofPresheafHom g.hom))).obj
              N) ≫
          (Scheme.Modules.pushforward (𝟙 (Opposite.unop A).U)).map
            ((Scheme.Modules.pullbackComp (𝟙 (Opposite.unop A).U)
                  (schemeChartToBase (Opposite.unop A) (HodgeAtoms.Stack.ofPresheafHom g.hom))).app
                N ≪≫
              (Scheme.Modules.pullbackCongr hb).app N).hom).val.app
            (Opposite.op ⊤))).toAddMonoidHom x = x
  have hcmp :
      ((Scheme.Modules.pullbackComp (𝟙 (Opposite.unop A).U)
            (schemeChartToBase (Opposite.unop A) (HodgeAtoms.Stack.ofPresheafHom g.hom))).app
          N ≪≫
        (Scheme.Modules.pullbackCongr hb).app N).hom =
      (Scheme.Modules.pullbackId (Opposite.unop A).U).hom.app
        ((Scheme.Modules.pullback
          (schemeChartToBase (Opposite.unop A) (HodgeAtoms.Stack.ofPresheafHom g.hom))).obj N) := by
    rw [Scheme.Modules.pullbackCongr]
    simp only [Iso.trans_hom, Iso.app_hom, eqToIso.hom, eqToHom_app]
    have h := congrArg (fun τ => τ.app N)
      (Scheme.Modules.pseudofunctor_right_unitality
        (schemeChartToBase (Opposite.unop A) (HodgeAtoms.Stack.ofPresheafHom g.hom)))
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app,
      eqToHom_app] at h
    simp at h
    have hq : eqToHom (Functor.congr_obj (hb ▸ rfl) N) =
        eqToHom (Functor.congr_obj
          (by simp : Scheme.Modules.pullback (𝟙 (Opposite.unop A).U ≫
                schemeChartToBase (Opposite.unop A) (HodgeAtoms.Stack.ofPresheafHom g.hom)) =
              Scheme.Modules.pullback
                (schemeChartToBase (Opposite.unop A) (HodgeAtoms.Stack.ofPresheafHom g.hom))) N) := by
      congr 1
    rw [hq, ← h]
    simp only [← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]
  have hmap :
      (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 (Opposite.unop A).U)).unit.app
          ((Scheme.Modules.pullback
            (schemeChartToBase (Opposite.unop A) (HodgeAtoms.Stack.ofPresheafHom g.hom))).obj
            N) ≫
        (Scheme.Modules.pushforward (𝟙 (Opposite.unop A).U)).map
          (((Scheme.Modules.pullbackComp (𝟙 (Opposite.unop A).U)
                (schemeChartToBase (Opposite.unop A) (HodgeAtoms.Stack.ofPresheafHom g.hom))).app
              N ≪≫
            (Scheme.Modules.pullbackCongr hb).app N).hom) =
      (Scheme.Modules.pushforwardId (Opposite.unop A).U).inv.app
        ((Scheme.Modules.pullback
          (schemeChartToBase (Opposite.unop A) (HodgeAtoms.Stack.ofPresheafHom g.hom))).obj N) := by
    rw [hcmp]
    have hUC := unit_conjugateEquiv Adjunction.id
      (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 (Opposite.unop A).U))
      (Scheme.Modules.pullbackId (Opposite.unop A).U).hom
      ((Scheme.Modules.pullback
        (schemeChartToBase (Opposite.unop A) (HodgeAtoms.Stack.ofPresheafHom g.hom))).obj N)
    rw [Scheme.Modules.conjugateEquiv_pullbackId_hom] at hUC
    simpa using hUC.symm
  rw [hmap]
  rfl

end HodgeAtoms.Stack
