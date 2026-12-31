module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_bilinear
public import Mathlib.Algebra.Category.Grp.FilteredColimits

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

set_option backward.isDefEq.respectTransparency false

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

variable {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}

/-- On underlying sheaves of types, the braiding of sheaves of modules makes the canonical
sectionwise tensor pairing commute with swapping the inputs and tensor factors. -/
@[blueprint "module_tensor_pairing_braiding"]
theorem moduleTensorPairingBraiding
    (S : Sheaf K CommRingCat.{w})
    (A B : SheafOfModules.{w} (ringCatSheaf S)) :
    letI : K.HasSheafCompose (forget₂ CommRingCat RingCat.{w}) := inferInstance
    letI : HasWeakSheafify K AddCommGrpCat.{w} := inferInstance
    letI : K.WEqualsLocallyBijective AddCommGrpCat.{w} := inferInstance
    moduleTensorBilinearSheafMap S A B ≫
      (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
        sheafCompose K (forget AddCommGrpCat.{w})).map (β_ A B).hom =
    (β_ ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
            sheafCompose K (forget AddCommGrpCat.{w})).obj A)
        ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
            sheafCompose K (forget AddCommGrpCat.{w})).obj B)).hom ≫
      moduleTensorBilinearSheafMap S B A := by
  have hAux :
      ∀ [hComp : K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [hWeak : HasWeakSheafify K AddCommGrpCat.{w}]
        [hLocallyBijective : K.WEqualsLocallyBijective AddCommGrpCat.{w}],
        moduleTensorBilinearSheafMap S A B ≫
          (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
            sheafCompose K (forget AddCommGrpCat.{w})).map (β_ A B).hom =
        (β_ ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
                sheafCompose K (forget AddCommGrpCat.{w})).obj A)
            ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
                sheafCompose K (forget AddCommGrpCat.{w})).obj B)).hom ≫
          moduleTensorBilinearSheafMap S B A := by
    intro hComp hWeak hLocallyBijective
    have sheafAdjEqS :
        TauCeti.SheafOfModules.sheafificationForgetAdjunction S =
          PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf S).obj) := by
      apply Adjunction.ext_counit
      ext P
      rw [TauCeti.SheafOfModules.sheafificationForgetAdjunction_counit_app,
        TauCeti.SheafOfModules.sheafificationIso_hom]
    have hb_eval : ∀ (A B : SheafOfModules.{w} (ringCatSheaf S)) (W : Dᵒᵖ)
        (a : A.val.obj W) (b : B.val.obj W),
        ((moduleTensorBilinearSheafMap S A B).hom.app W) (a, b) =
          (Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf S)) A B).app W
            (a ⊗ₜ[S.obj.obj W] b) := by
      intro A B W a b
      rw [TauCeti.SheafOfModules.forget_μ, sheafAdjEqS]
      rfl
    have hfor := (TauCeti.SheafOfModules.forgetLaxBraided S).braided A B
    apply Sheaf.hom_ext
    ext W x
    rcases x with ⟨a, b⟩
    have hpt := congrArg (fun f => f.app W (a ⊗ₜ[S.obj.obj W] b)) hfor
    simp only [PresheafOfModules.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply] at hpt
    change (((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
        sheafCompose K (forget AddCommGrpCat.{w})).map (β_ A B).hom).hom.app W
          ((moduleTensorBilinearSheafMap S A B).hom.app W (a, b))) =
        (moduleTensorBilinearSheafMap S B A).hom.app W
          (((β_ ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
              sheafCompose K (forget AddCommGrpCat.{w})).obj A)
            ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
              sheafCompose K (forget AddCommGrpCat.{w})).obj B)).hom.hom.app W (a, b)))
    rw [hb_eval]
    have hswap : ((β_ ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
          sheafCompose K (forget AddCommGrpCat.{w})).obj A)
        ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
          sheafCompose K (forget AddCommGrpCat.{w})).obj B)).hom.hom.app W (a, b)) =
        (b, a) := by
      apply Prod.ext
      · have h1 := congr_fun (congr_arg
          (fun ψ => (ConcreteCategory.hom (ψ.hom.app W) : _ → _))
          (CartesianMonoidalCategory.braiding_hom_fst
            (C := Sheaf K (Type w))
            ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
              sheafCompose K (forget AddCommGrpCat.{w})).obj A)
            ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
              sheafCompose K (forget AddCommGrpCat.{w})).obj B))) (a, b)
        exact h1
      · have h2 := congr_fun (congr_arg
          (fun ψ => (ConcreteCategory.hom (ψ.hom.app W) : _ → _))
          (CartesianMonoidalCategory.braiding_hom_snd
            (C := Sheaf K (Type w))
            ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
              sheafCompose K (forget AddCommGrpCat.{w})).obj A)
            ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
              sheafCompose K (forget AddCommGrpCat.{w})).obj B))) (a, b)
        exact h2
    rw [hswap, hb_eval]
    -- The underlying map of `β_ A B` sectionwise is the presheaf braiding.
    have hmapEq : ∀ (z : ((A ⊗ B).val).obj W),
        ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
          sheafCompose K (forget AddCommGrpCat.{w})).map (β_ A B).hom).hom.app W z =
          ((SheafOfModules.forget (ringCatSheaf S)).map (β_ A B).hom).app W z := fun _ => rfl
    rw [hmapEq, hpt]
    congr 1
  exact hAux

end CategoryTheory.Sheaf
