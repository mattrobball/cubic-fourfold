module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_mu_presheaf_app
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- For a ringed-topos morphism φ and sheaves of S-modules M and N, the sectionwise morphisms moduleDirectImageLaxMonoidalMuPresheafApp φ M N V commute with restriction maps. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_mu_presheaf_naturality"]
theorem moduleDirectImageLaxMonoidalMuPresheafNaturality
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S)
    (M N : SheafOfModules.{w} (ringCatSheaf S))
    {V W : Cᵒᵖ} (g : V ⟶ W) :
    (((moduleDirectImage φ).obj M).val ⊗ ((moduleDirectImage φ).obj N).val).map g ≫
      (ModuleCat.restrictScalars (((ringCatSheaf R).obj.map g).hom)).map
        (moduleDirectImageLaxMonoidalMuPresheafApp φ M N W) =
    moduleDirectImageLaxMonoidalMuPresheafApp φ M N V ≫
      ((moduleDirectImage φ).obj (M ⊗ N)).val.map g := by
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro m n
  have htensor :=
    PresheafOfModulesOfCommRing.Monoidal.tensorObj_map_tmul
      (M₁ := ((moduleDirectImage φ).obj M).val)
      (M₂ := ((moduleDirectImage φ).obj N).val) g m n
  simp +instances [ModuleCat.hom_comp, LinearMap.comp_apply,
    moduleDirectImageLaxMonoidalMuPresheafApp, ModuleCat.restrictScalars,
    ModuleCat.RestrictScalars.map', ModuleCat.hom_ofHom]
  erw [htensor]
  have : Module (R.obj.obj W)
      ((ModuleCat.restrictScalars (((ringCatSheaf R).obj.map g).hom)).obj
        (((moduleDirectImage φ).obj (M ⊗ N)).val.obj W)) :=
    inferInstanceAs (Module ((ringCatSheaf R).obj.obj W)
      ((ModuleCat.restrictScalars (((ringCatSheaf R).obj.map g).hom)).obj
        (((moduleDirectImage φ).obj (M ⊗ N)).val.obj W)))
  erw [TensorProduct.lift.tmul']
  erw [TensorProduct.lift.tmul]
  simp +instances [moduleDirectImageLaxMonoidalMuBilinear, moduleDirectImageLaxMonoidalMuBilinearFun]
  let _ : PreservesLimitsOfSize.{0, 0} φ.geometric.R := φ.geometric.adj.rightAdjoint_preservesLimits
  let _ : PreservesFiniteProducts φ.geometric.R := inferInstance
  let _ : φ.geometric.R.Monoidal := Functor.Monoidal.ofChosenFiniteProducts φ.geometric.R
  let XM := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
    sheafCompose K (forget AddCommGrpCat.{w})).obj M
  let XN := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
    sheafCompose K (forget AddCommGrpCat.{w})).obj N
  let ψ := Functor.LaxMonoidal.μ φ.geometric.R XM XN ≫
    φ.geometric.R.map (moduleTensorBilinearSheafMap S M N)
  have hnat := ConcreteCategory.congr_hom (CC := fun X ↦ X) (ψ.hom.naturality g) (m, n)
  simp only [ConcreteCategory.comp_apply] at hnat
  have hpair :
      ((φ.geometric.R.obj XM ⊗ φ.geometric.R.obj XN).obj.map g) (m, n) =
        ((φ.geometric.R.obj XM).obj.map g m, (φ.geometric.R.obj XN).obj.map g n) := rfl
  have hmapM :
      (φ.geometric.R.obj XM).obj.map g m =
        ((moduleDirectImage φ).obj M).val.map g m := rfl
  have hmapN :
      (φ.geometric.R.obj XN).obj.map g n =
        ((moduleDirectImage φ).obj N).val.map g n := rfl
  have hψapp (U : Cᵒᵖ) (x) :
      (ConcreteCategory.hom (ψ.hom.app U)) x =
        (ConcreteCategory.hom ((φ.geometric.R.map (moduleTensorBilinearSheafMap S M N)).hom.app U))
          ((ConcreteCategory.hom ((Functor.LaxMonoidal.μ φ.geometric.R XM XN).hom.app U)) x) := rfl
  have hmapT (x : ((moduleDirectImage φ).obj (M ⊗ N)).val.obj V) :
      (ConcreteCategory.hom
          ((φ.geometric.R.obj
              ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
                sheafCompose K (forget AddCommGrpCat)).obj (M ⊗ N))).obj.map g)) x =
        (ConcreteCategory.hom (((moduleDirectImage φ).obj (M ⊗ N)).val.map g)) x := rfl
  rw [hpair, hmapM, hmapN, hψapp, hψapp, hmapT] at hnat
  exact hnat

end CategoryTheory.Sheaf
