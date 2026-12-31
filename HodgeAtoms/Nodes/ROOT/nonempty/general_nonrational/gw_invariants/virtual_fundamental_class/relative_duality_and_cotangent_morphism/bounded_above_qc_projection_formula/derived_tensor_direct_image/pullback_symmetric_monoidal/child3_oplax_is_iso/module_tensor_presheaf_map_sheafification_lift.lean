module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_bilinear
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-- A map from the sectionwise tensor product of presheaf modules extends across sheafification,
and its values on pure tensors determine the induced map on the sheaf tensor product. -/
@[blueprint "module_tensor_presheaf_map_sheafification_lift"]
theorem moduleTensorPresheafMapSheafificationLift
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w})
    (M N P : SheafOfModules.{w} (ringCatSheaf R))
    (q : M.val ⊗ N.val ⟶ P.val)
    (t : (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
        sheafCompose J (forget AddCommGrpCat.{w})).obj M ⊗
      (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
        sheafCompose J (forget AddCommGrpCat.{w})).obj N ⟶
      (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
        sheafCompose J (forget AddCommGrpCat.{w})).obj P)
    (hq : ∀ (V : Cᵒᵖ) (m : M.val.obj V) (n : N.val.obj V),
      (q.app V).hom (m ⊗ₜ[R.obj.obj V] n) =
        (t.hom.app V).hom (m, n)) :
    ∃ g : M ⊗ N ⟶ P,
      moduleTensorBilinearSheafMap R M N ≫
        (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
          sheafCompose J (forget AddCommGrpCat.{w})).map g = t := by
  classical
  set S := PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj) with hS
  set qh : (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).obj (M.val ⊗ N.val) ⟶ P :=
    (S.homEquiv (M.val ⊗ N.val) P).symm q with hqdef
  -- The transpose of `q` back-transposes to `q`.
  have hE : S.homEquiv (M.val ⊗ N.val) P qh = q := by
    rw [hqdef]
    exact Equiv.apply_symm_apply (S.homEquiv (M.val ⊗ N.val) P) q
  -- Hence the unit composed with the transpose is `q` again (the two sides are
  -- definitionally the adjunction transpose).
  have hunit : S.unit.app (M.val ⊗ N.val) ≫
      (SheafOfModules.forget (ringCatSheaf R) ⋙
        PresheafOfModules.restrictScalars (𝟙 (ringCatSheaf R).obj)).map qh = q :=
    hE
  -- The two presentations of the sheafification adjunction agree.
  have adjEq : TauCeti.SheafOfModules.sheafificationForgetAdjunction R =
      PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj) := by
    apply Adjunction.ext_counit
    ext K
    rw [TauCeti.SheafOfModules.sheafificationForgetAdjunction_counit_app,
      TauCeti.SheafOfModules.sheafificationIso_hom]
  have hET : (TauCeti.SheafOfModules.sheafificationForgetAdjunction R).homEquiv
      (M.val ⊗ N.val) P qh = q := by
    rw [adjEq]
    exact hE
  -- The forgetful tensor comparison of `forget` followed by `g` is `q`: this is the
  -- adjunction transpose of `q`, read through `tensorUnderlyingIso`.
  have hcomp : Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf R)) M N ≫
      (SheafOfModules.forget (ringCatSheaf R)).map
        ((M.tensorUnderlyingIso N).hom ≫ qh) = q := by
    rw [TauCeti.SheafOfModules.forget_μ_comp_map, ← CategoryTheory.Category.assoc,
      Iso.inv_hom_id, Category.id_comp]
    exact hET
  -- The sectionwise action of the pure-tensor pairing.
  have hBil : ∀ (V : Cᵒᵖ) (y : ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
        sheafCompose J (forget AddCommGrpCat.{w})).obj M ⊗
      (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
        sheafCompose J (forget AddCommGrpCat.{w})).obj N).obj.obj V),
      (ConcreteCategory.hom ((moduleTensorBilinearSheafMap R M N).hom.app V)) y =
        (ConcreteCategory.hom ((M.tensorUnderlyingIso N).inv.val.app V))
          ((ConcreteCategory.hom
              (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
                (M.val ⊗ N.val)).app V))
            ((ConcreteCategory.hom
                  ((fst
                      ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
                          sheafCompose J (forget AddCommGrpCat.{w})).obj M)
                    ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
                        sheafCompose J (forget AddCommGrpCat.{w})).obj N)).hom.app
                V))
              y ⊗ₜ[↑(R.obj.obj V)]
            (ConcreteCategory.hom
                ((snd
                    ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
                        sheafCompose J (forget AddCommGrpCat.{w})).obj M)
                  ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
                      sheafCompose J (forget AddCommGrpCat.{w})).obj N)).hom.app
              V))
            y)) := by
    intro V y
    simp only [moduleTensorBilinearSheafMap, ObjectProperty.homMk_hom]
    rfl
  refine ⟨(M.tensorUnderlyingIso N).hom ≫ qh, ?_⟩
  -- Reduce the equation of sheaves of types to sections.
  apply Sheaf.hom_ext
  ext W x
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    TypeCat.Fun.toFun_apply, ConcreteCategory.comp_apply]
  -- The section `x` of the product sheaf is a pair of sections.
  obtain ⟨m, n⟩ := x
  rw [hBil]
  -- Pointwise, the product projections pick the components of the pair.
  rw [show (ConcreteCategory.hom
        ((fst
            ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
                sheafCompose J (forget AddCommGrpCat.{w})).obj M)
          ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
              sheafCompose J (forget AddCommGrpCat.{w})).obj N)).hom.app
      W)) (m, n) = m from rfl,
    show (ConcreteCategory.hom
        ((snd
            ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
                sheafCompose J (forget AddCommGrpCat.{w})).obj M)
          ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
              sheafCompose J (forget AddCommGrpCat.{w})).obj N)).hom.app
      W)) (m, n) = n from rfl]
  -- The chain unit → tensor identification → transpose acts on the pure tensor as `q`.
  have hcompSec : ModuleCat.Hom.hom
      ((S.unit.app (M.val ⊗ N.val) ≫ (M.tensorUnderlyingIso N).inv.val ≫
        ((M.tensorUnderlyingIso N).hom ≫ qh).val).app W)
      (m ⊗ₜ[↑(R.obj.obj W)] n) =
      ModuleCat.Hom.hom (q.app W) (m ⊗ₜ[↑(R.obj.obj W)] n) := by
    have h := congrArg
      (fun k : (M.val ⊗ N.val) ⟶ P.val =>
        ModuleCat.Hom.hom (k.app W) (m ⊗ₜ[↑(R.obj.obj W)] n)) hcomp
    rw [TauCeti.SheafOfModules.forget_μ, SheafOfModules.forget_map, Functor.map_comp] at h
    rw [adjEq] at h
    exact h
  -- The action of the forgetful functor on `g` is the action of its underlying map.
  have e1 : (ConcreteCategory.hom
      (((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
          sheafCompose J (forget AddCommGrpCat.{w})).map
        ((M.tensorUnderlyingIso N).hom ≫ qh)).hom.app W))
      ((ConcreteCategory.hom ((M.tensorUnderlyingIso N).inv.val.app W))
        ((ConcreteCategory.hom
            (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
              (M.val ⊗ N.val)).app W))
          (m ⊗ₜ[↑(R.obj.obj W)] n))) =
      ModuleCat.Hom.hom
        ((S.unit.app (M.val ⊗ N.val) ≫ (M.tensorUnderlyingIso N).inv.val ≫
          ((M.tensorUnderlyingIso N).hom ≫ qh).val).app W)
        (m ⊗ₜ[↑(R.obj.obj W)] n) := rfl
  rw [e1, hcompSec]
  exact hq W m n

end CategoryTheory.Sheaf
