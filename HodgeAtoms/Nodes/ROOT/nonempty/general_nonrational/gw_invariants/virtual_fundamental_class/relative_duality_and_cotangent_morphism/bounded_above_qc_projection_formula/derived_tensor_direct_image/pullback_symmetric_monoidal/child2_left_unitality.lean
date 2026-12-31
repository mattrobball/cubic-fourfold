module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_epsilon
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_mu
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_ring_map.api

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

set_option backward.isDefEq.respectTransparency false

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- For a ringed-topos morphism φ, the lax monoidal unit and tensor comparisons of moduleDirectImage φ satisfy left unitality on sheaves of S-modules. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_left_unitality"]
theorem moduleDirectImageLaxMonoidalLeftUnitality
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S)
    (M : SheafOfModules.{w} (ringCatSheaf S)) :
    (λ_ ((moduleDirectImage φ).obj M)).hom =
      (moduleDirectImageLaxMonoidalEpsilon φ ▷ (moduleDirectImage φ).obj M) ≫
        moduleDirectImageLaxMonoidalMu φ (𝟙_ (SheafOfModules.{w} (ringCatSheaf S))) M ≫
        (moduleDirectImage φ).map (λ_ M).hom := by
  have unit_val_eq :
      (𝟙_ (SheafOfModules.{w} (ringCatSheaf R))).val =
        𝟙_ (PresheafOfModules.{w} (ringCatSheaf R).obj) := rfl
  have iso_inv_eq :
      (TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf R)
          (𝟙_ (SheafOfModules.{w} (ringCatSheaf R)))).inv =
        (TauCeti.SheafOfModules.sheafificationUnitIso R).inv := by
    simpa [TauCeti.SheafOfModules.tensorUnit_eq R, TauCeti.SheafOfModules.sheafification_ε] using
      TauCeti.SheafOfModules.sheafificationIso_unit_inv R
  have tensor_prefix :
      ((𝟙_ (SheafOfModules.{w} (ringCatSheaf R))).tensorUnderlyingIso
          ((moduleDirectImage φ).obj M)).hom =
        ((TauCeti.SheafOfModules.sheafificationUnitIso R).inv ⊗ₘ
            (TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf R)
              ((moduleDirectImage φ).obj M)).inv) ≫
          Functor.LaxMonoidal.μ
            (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj))
            (𝟙_ (PresheafOfModules.{w} (ringCatSheaf R).obj))
            ((moduleDirectImage φ).obj M).val := by
    simp only [SheafOfModules.tensorUnderlyingIso_hom, iso_inv_eq]
    rfl
  rw [SheafOfModules.leftUnitor_hom_eq]
  slice_lhs 1 2 => rw [← tensor_prefix]
  rw [moduleDirectImageLaxMonoidalMu, ← tensorHom_id]
  slice_rhs 1 2 => rw [SheafOfModules.tensorUnderlyingIso_naturality]
  rw [Category.assoc, Category.assoc, Category.assoc]
  refine (cancel_epi
      (((𝟙_ (SheafOfModules.{w} (ringCatSheaf R))).tensorUnderlyingIso
          ((moduleDirectImage φ).obj M)).hom)).mpr ?_
  rw [TauCeti.SheafOfModules.sheafificationIso_hom]
  rw [← Adjunction.homEquiv_counit
      (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj))]
  conv_rhs => rw [← Category.assoc]
  rw [← Adjunction.homEquiv_naturality_left_symm
      (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj))]
  rw [← Adjunction.homEquiv_naturality_right_symm
      (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj))]
  refine (Equiv.apply_eq_iff_eq
      ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).homEquiv _ _).symm).mpr ?_
  apply PresheafOfModules.hom_ext
  intro V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul r m =>
    simp only [PresheafOfModules.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply]
    conv_lhs =>
      arg 1
      arg 1
      change PresheafOfModules.Hom.app' (λ_ ((moduleDirectImage φ).obj M).val).hom V
    rw [PresheafOfModulesOfCommRing.leftUnitor_hom_app]
    conv_lhs =>
      change ((λ_ (PresheafOfModulesOfCommRing.obj ((moduleDirectImage φ).obj M).val V)).hom :
        _ → _) (r ⊗ₜ[↑(R.obj.obj V)] m)
    erw [ModuleCat.MonoidalCategory.leftUnitor_hom_apply]
    conv_rhs =>
      arg 2
      arg 2
      arg 1
      arg 1
      change PresheafOfModules.Hom.app'
        ((moduleDirectImageLaxMonoidalEpsilon φ).val ⊗ₘ
          (SheafOfModules.Hom.val (𝟙 ((moduleDirectImage φ).obj M)))) V
    rw [PresheafOfModulesOfCommRing.tensorHom_app]
    conv_rhs =>
      arg 2
      arg 2
      change (PresheafOfModules.Hom.app' (moduleDirectImageLaxMonoidalEpsilon φ).val V) r ⊗ₜ[↑(R.obj.obj V)]
        (PresheafOfModules.Hom.app' (SheafOfModules.Hom.val (𝟙 ((moduleDirectImage φ).obj M))) V) m
    conv_rhs =>
      arg 2
      arg 2
      arg 3
      change m
    conv_rhs =>
      arg 2
      change moduleDirectImageLaxMonoidalMuBilinearFun φ
        (𝟙_ (SheafOfModules.{w} (ringCatSheaf S))) M V
        ((PresheafOfModules.Hom.app' (moduleDirectImageLaxMonoidalEpsilon φ).val V) r) m
    unfold moduleDirectImageLaxMonoidalMuBilinearFun
    conv_rhs =>
      arg 1
      arg 1
      change PresheafOfModules.Hom.app
        (SheafOfModules.Hom.val ((moduleDirectImage φ).map (λ_ M).hom)) V
    let : PreservesLimitsOfSize.{0, 0} φ.geometric.R :=
      φ.geometric.adj.rightAdjoint_preservesLimits
    let : PreservesFiniteProducts φ.geometric.R := inferInstance
    let : φ.geometric.R.Monoidal := Functor.Monoidal.ofChosenFiniteProducts φ.geometric.R
    let under := SheafOfModules.toSheaf (ringCatSheaf S) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})
    let SR := (sheafCompose K (forget CommRingCat.{w})).obj S
    let X1 := under.obj (𝟙_ (SheafOfModules.{w} (ringCatSheaf S)))
    let XM := under.obj M
    have hX1 : X1 = SR := rfl
    have h_under :
        moduleTensorBilinearSheafMap S (𝟙_ (SheafOfModules.{w} (ringCatSheaf S))) M ≫
          under.map (λ_ M).hom =
        moduleSheafScalarAction S M := by
      have iso_inv_S :
          (TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf S)
              (𝟙_ (SheafOfModules.{w} (ringCatSheaf S)))).inv =
            (TauCeti.SheafOfModules.sheafificationUnitIso S).inv := by
        simpa [TauCeti.SheafOfModules.tensorUnit_eq S, TauCeti.SheafOfModules.sheafification_ε] using
          TauCeti.SheafOfModules.sheafificationIso_unit_inv S
      have tensor_prefix_S :
          ((𝟙_ (SheafOfModules.{w} (ringCatSheaf S))).tensorUnderlyingIso M).hom =
            ((TauCeti.SheafOfModules.sheafificationUnitIso S).inv ⊗ₘ
                (TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf S) M).inv) ≫
              Functor.LaxMonoidal.μ
                (PresheafOfModules.sheafification (𝟙 (ringCatSheaf S).obj))
                (𝟙_ (PresheafOfModules.{w} (ringCatSheaf S).obj)) M.val := by
        simp only [SheafOfModules.tensorUnderlyingIso_hom, iso_inv_S]
        rfl
      have h_inv_comp :
          ((𝟙_ (SheafOfModules.{w} (ringCatSheaf S))).tensorUnderlyingIso M).inv ≫ (λ_ M).hom =
            ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf S).obj)).homEquiv _ _).symm
              (λ_ M.val).hom := by
        rw [SheafOfModules.leftUnitor_hom_eq]
        slice_lhs 2 3 => rw [← tensor_prefix_S]
        rw [Category.assoc, Iso.inv_hom_id_assoc, TauCeti.SheafOfModules.sheafificationIso_hom,
          ← Adjunction.homEquiv_counit
            (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf S).obj))]
      have h_unit_comp :
          (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf S).obj)).unit.app
              ((𝟙_ (SheafOfModules.{w} (ringCatSheaf S))).val ⊗ M.val) ≫
            (SheafOfModules.forget (ringCatSheaf S) ⋙
              PresheafOfModules.restrictScalars (𝟙 (ringCatSheaf S).obj)).map
              (((𝟙_ (SheafOfModules.{w} (ringCatSheaf S))).tensorUnderlyingIso M).inv ≫ (λ_ M).hom) =
            (λ_ M.val).hom := by
        rw [h_inv_comp]
        exact ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf S).obj)).homEquiv _ _).apply_symm_apply
          (λ_ M.val).hom
      apply InducedCategory.hom_ext
      ext U x
      let s : (ringCatSheaf S).obj.obj U := x.1
      let y : M.val.obj U := x.2
      have h_app := congrArg (fun f => (f.app U).hom (s ⊗ₜ[↑(S.obj.obj U)] y)) h_unit_comp
      simp only [PresheafOfModules.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply] at h_app
      have h_rhs : ((λ_ M.val).hom.app U).hom (s ⊗ₜ[↑(S.obj.obj U)] y) = s • y := by
        have happ' : (λ_ M.val).hom.app U = PresheafOfModules.Hom.app' (λ_ M.val).hom U := rfl
        rw [happ', PresheafOfModulesOfCommRing.leftUnitor_hom_app]
        change ((λ_ (PresheafOfModulesOfCommRing.obj M.val U)).hom : _ → _)
          (s ⊗ₜ[↑(S.obj.obj U)] y) = s • y
        erw [ModuleCat.MonoidalCategory.leftUnitor_hom_apply]
      exact h_app.trans h_rhs
    have h_push :
        Functor.LaxMonoidal.μ φ.geometric.R X1 XM ≫
          φ.geometric.R.map (moduleTensorBilinearSheafMap S
            (𝟙_ (SheafOfModules.{w} (ringCatSheaf S))) M) ≫
          φ.geometric.R.map (under.map (λ_ M).hom) =
        Functor.LaxMonoidal.μ φ.geometric.R SR XM ≫
          φ.geometric.R.map (moduleSheafScalarAction S M) := by
      rw [← φ.geometric.R.map_comp, h_under]
      rfl
    have hεapp : (PresheafOfModules.Hom.app' (moduleDirectImageLaxMonoidalEpsilon φ).val V) r =
        ((moduleDirectImageRingMap φ).hom.app V).hom r := rfl
    have h_app_push :=
      ConcreteCategory.congr_hom (CC := fun X => X)
        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom h_push) V)
        ((PresheafOfModules.Hom.app' (moduleDirectImageLaxMonoidalEpsilon φ).val V) r, m)
    conv_rhs =>
      change
        (ConcreteCategory.hom ((under ⋙ φ.geometric.R).map (λ_ M).hom |>.hom.app V))
          ((ConcreteCategory.hom
            ((Functor.LaxMonoidal.μ φ.geometric.R X1 XM ≫
              φ.geometric.R.map (moduleTensorBilinearSheafMap S
                (𝟙_ (SheafOfModules.{w} (ringCatSheaf S))) M)).hom.app V))
            ((PresheafOfModules.Hom.app' (moduleDirectImageLaxMonoidalEpsilon φ).val V) r, m))
    have h_comp_app :
        (ConcreteCategory.hom ((under ⋙ φ.geometric.R).map (λ_ M).hom |>.hom.app V))
          ((ConcreteCategory.hom
            ((Functor.LaxMonoidal.μ φ.geometric.R X1 XM ≫
              φ.geometric.R.map (moduleTensorBilinearSheafMap S
                (𝟙_ (SheafOfModules.{w} (ringCatSheaf S))) M)).hom.app V))
            ((PresheafOfModules.Hom.app' (moduleDirectImageLaxMonoidalEpsilon φ).val V) r, m)) =
        (ConcreteCategory.hom
          ((Functor.LaxMonoidal.μ φ.geometric.R X1 XM ≫
            φ.geometric.R.map (moduleTensorBilinearSheafMap S
              (𝟙_ (SheafOfModules.{w} (ringCatSheaf S))) M) ≫
            φ.geometric.R.map (under.map (λ_ M).hom)).hom.app V))
          ((PresheafOfModules.Hom.app' (moduleDirectImageLaxMonoidalEpsilon φ).val V) r, m) :=
      rfl
    rw [h_comp_app, h_app_push, hεapp, moduleDirectImageRingMap_def]
    rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

end CategoryTheory.Sheaf
