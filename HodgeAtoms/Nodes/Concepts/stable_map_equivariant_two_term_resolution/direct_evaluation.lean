module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3_oplax_is_iso.module_inverse_image_tensor_pairing_rhs_transpose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_bilinear.api.app_tmul

public noncomputable section
open CategoryTheory.Limits
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Sheaf CategoryTheory.MonoidalCategory Opposite HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped TensorProduct
namespace HodgeAtoms
/-- On a pure tensor, evaluating the direct image tensor comparison followed by
the left unitor gives the product of the evaluated scalar and section. -/
theorem directImageTensorEvaluation
    {C D : Type 1} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [HasSheafify J AddCommGrpCat.{1}] [J.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasSheafify K AddCommGrpCat.{1}] [K.WEqualsLocallyBijective AddCommGrpCat.{1}]
    {R : Sheaf J CommRingCat.{1}} {S : Sheaf K CommRingCat.{1}}
    (φ : RingedToposMorphism R S) (N : SheafOfModules.{1} (ringCatSheaf S)) {W : C} {U : D}
    (p : (φ.geometric.L.obj
      ((presheafToSheaf J (Type 1)).obj (yoneda.obj W))).obj.obj (op U)) :
    let G := moduleDirectImage φ
    letI := moduleDirectImageLaxMonoidal R S φ
    let O := 𝟙_ (SheafOfModules.{1} (ringCatSheaf S))
    let E := fun (M : SheafOfModules.{1} (ringCatSheaf S)) (x : (G.obj M).val.obj (op W)) =>
      show M.val.obj (op U) from evaluateDirectImageSection
        (F := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
          sheafCompose K (forget AddCommGrpCat.{1})).obj M) φ.geometric p x
    ∀ (a : (G.obj O).val.obj (op W)) (b : (G.obj N).val.obj (op W)),
      E N (((Functor.LaxMonoidal.μ G O N ≫ G.map (λ_ N).hom).val.app (op W))
        ((moduleTensorBilinearSheafMap R (G.obj O) (G.obj N)).hom.app (op W) (a,b))) =
        (show (ringCatSheaf S).obj.obj (op U) from E O a) • E N b := by
  intro G O E a b
  let SS := SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{1})
  let : PreservesLimitsOfSize.{0, 0} φ.geometric.R := φ.geometric.adj.rightAdjoint_preservesLimits
  let : PreservesFiniteProducts φ.geometric.R := inferInstance
  let : φ.geometric.R.Monoidal := Functor.Monoidal.ofChosenFiniteProducts φ.geometric.R
  have hμ : (moduleDirectImageLaxMonoidalMu φ O N).val.app (op W)
        ((moduleTensorBilinearSheafMap R (G.obj O) (G.obj N)).hom.app (op W) (a,b)) =
      (φ.geometric.R.map (moduleTensorBilinearSheafMap S O N)).hom.app (op W)
        ((Functor.LaxMonoidal.μ φ.geometric.R (SS.obj O) (SS.obj N)).hom.app (op W) (a,b)) :=
    ConcreteCategory.congr_hom (CC := fun X => X) (NatTrans.congr_app (congrArg InducedCategory.Hom.hom
      (RingedToposMorphism.bilinearSheafMap_comp_directImageMu R S φ O N)) (op W)) (a,b)
  have pair : evaluateDirectImageSection (F := SS.obj O ⊗ SS.obj N) φ.geometric p
        ((Functor.LaxMonoidal.μ φ.geometric.R (SS.obj O) (SS.obj N)).hom.app (op W) (a,b)) =
      (E O a, E N b) := by
    let F := SS.obj O
    let F' := SS.obj N
    have h1 := evaluateDirectImageSection_map φ.geometric (SemiCartesianMonoidalCategory.fst F F') p
      ((Functor.LaxMonoidal.μ φ.geometric.R F F').hom.app (op W) (a, b))
    have h2 := evaluateDirectImageSection_map φ.geometric (SemiCartesianMonoidalCategory.snd F F') p
      ((Functor.LaxMonoidal.μ φ.geometric.R F F').hom.app (op W) (a, b))
    let hR : @Functor.Monoidal (Sheaf K (Type 1)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory (Sheaf J (Type 1)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory φ.geometric.R :=
      Functor.Monoidal.ofChosenFiniteProducts φ.geometric.R
    have k1 : (φ.geometric.R.map (SemiCartesianMonoidalCategory.fst F F')).hom.app (op W)
        ((Functor.LaxMonoidal.μ φ.geometric.R F F').hom.app (op W) (a, b)) = a :=
      ConcreteCategory.congr_hom (CC := fun X => X) (NatTrans.congr_app
        (congrArg InducedCategory.Hom.hom (Functor.Monoidal.μ_fst φ.geometric.R F F')) (op W)) (a, b)
    have k2 : (φ.geometric.R.map (SemiCartesianMonoidalCategory.snd F F')).hom.app (op W)
        ((Functor.LaxMonoidal.μ φ.geometric.R F F').hom.app (op W) (a, b)) = b :=
      ConcreteCategory.congr_hom (CC := fun X => X) (NatTrans.congr_app
        (congrArg InducedCategory.Hom.hom (Functor.Monoidal.μ_snd φ.geometric.R F F')) (op W)) (a, b)
    rw [k1] at h1
    rw [k2] at h2
    exact Prod.ext h1.symm h2.symm

  refine (evaluateDirectImageSection_map φ.geometric (SS.map (λ_ N).hom) p
    ((moduleDirectImageLaxMonoidalMu φ O N).val.app (op W)
      ((moduleTensorBilinearSheafMap R (G.obj O) (G.obj N)).hom.app (op W) (a,b)))).trans ?_
  rw [hμ, evaluateDirectImageSection_map, pair]
  change (λ_ N).hom.val.app (op U)
    ((moduleTensorBilinearSheafMap S O N).hom.app (op U) (E O a, E N b)) = _
  rw [moduleTensorBilinearSheafMap_app_tmul]
  have iso_inv_S :
      (TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf S)
          (𝟙_ (SheafOfModules.{1} (ringCatSheaf S)))).inv =
        (TauCeti.SheafOfModules.sheafificationUnitIso S).inv := by
    simpa [TauCeti.SheafOfModules.tensorUnit_eq S, TauCeti.SheafOfModules.sheafification_ε] using
      TauCeti.SheafOfModules.sheafificationIso_unit_inv S
  have tensor_prefix_S :
      ((𝟙_ (SheafOfModules.{1} (ringCatSheaf S))).tensorUnderlyingIso N).hom =
        ((TauCeti.SheafOfModules.sheafificationUnitIso S).inv ⊗ₘ
            (TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf S) N).inv) ≫
          Functor.LaxMonoidal.μ
            (PresheafOfModules.sheafification (𝟙 (ringCatSheaf S).obj))
            (𝟙_ (PresheafOfModules.{1} (ringCatSheaf S).obj)) N.val := by
    simp only [SheafOfModules.tensorUnderlyingIso_hom, iso_inv_S]
    rfl
  have h_inv_comp :
      ((𝟙_ (SheafOfModules.{1} (ringCatSheaf S))).tensorUnderlyingIso N).inv ≫ (λ_ N).hom =
        ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf S).obj)).homEquiv _ _).symm
          (λ_ N.val).hom := by
    rw [SheafOfModules.leftUnitor_hom_eq]
    slice_lhs 2 3 => rw [← tensor_prefix_S]
    rw [Category.assoc, Iso.inv_hom_id_assoc, TauCeti.SheafOfModules.sheafificationIso_hom,
      ← Adjunction.homEquiv_counit
        (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf S).obj))]
  have h_unit_comp :
      (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf S).obj)).unit.app
          ((𝟙_ (SheafOfModules.{1} (ringCatSheaf S))).val ⊗ N.val) ≫
        (SheafOfModules.forget (ringCatSheaf S) ⋙
          PresheafOfModules.restrictScalars (𝟙 (ringCatSheaf S).obj)).map
          (((𝟙_ (SheafOfModules.{1} (ringCatSheaf S))).tensorUnderlyingIso N).inv ≫ (λ_ N).hom) =
        (λ_ N.val).hom := by
    rw [h_inv_comp]
    exact ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf S).obj)).homEquiv _ _).apply_symm_apply
      (λ_ N.val).hom
  let U := op U
  let s : (ringCatSheaf S).obj.obj U := E O a
  let y : N.val.obj U := E N b
  have h_app := congrArg (fun f => (f.app U).hom (s ⊗ₜ[↑(S.obj.obj U)] y)) h_unit_comp
  simp only [PresheafOfModules.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply] at h_app
  have h_rhs : ((λ_ N.val).hom.app U).hom (s ⊗ₜ[↑(S.obj.obj U)] y) = s • y := by
    have happ' : (λ_ N.val).hom.app U = PresheafOfModules.Hom.app' (λ_ N.val).hom U := rfl
    rw [happ', PresheafOfModulesOfCommRing.leftUnitor_hom_app]
    change ((λ_ (PresheafOfModulesOfCommRing.obj N.val U)).hom : _ → _)
      (s ⊗ₜ[↑(S.obj.obj U)] y) = s • y
    erw [ModuleCat.MonoidalCategory.leftUnitor_hom_apply]
  exact h_app.trans h_rhs

end HodgeAtoms
