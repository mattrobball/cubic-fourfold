module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.map_dual_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3_oplax_is_iso.module_inverse_image_tensor_pairing_rhs_transpose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_bilinear.api.app_tmul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_epsilon.api
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Restriction.Monoidal

/-!
# Evaluation of dual sections commutes with pullback of sections
-/

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w u

section Site

variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The value of the evaluation map on the pure tensor of a section and a dual section is the evaluation
of the dual section. -/
private theorem ev_pairing (R : Sheaf J CommRingCat.{w}) (M : SheafOfModules.{w} (ringCatSheaf R))
    (W : C) (s : M.val.obj (op W)) (x : (SheafOfModules.dual M).val.obj (op W)) :
    ((ihom.ev M).app (𝟙_ (SheafOfModules.{w} (ringCatSheaf R)))).val.app (op W)
        ((moduleTensorBilinearSheafMap R M (SheafOfModules.dual M)).hom.app (op W) (s, x)) =
      evaluateSheafDualSection R M W s x := by
  rw [evaluateSheafDualSection_eq]
  refine Eq.trans ?_ (SheafOfModules.ihom_ev_app_tmul (M := M)
    (N := 𝟙_ (SheafOfModules.{w} (ringCatSheaf R))) W s x)
  refine congrArg (((ihom.ev M).app (𝟙_ (SheafOfModules.{w} (ringCatSheaf R)))).val.app (op W)) ?_
  refine (moduleTensorBilinearSheafMap_app_tmul R M (SheafOfModules.dual M) (op W) s x).trans ?_
  rw [TauCeti.SheafOfModules.forget_μ, TauCeti.SheafOfModules.sheafificationForgetAdjunction_unit_app]
  rfl

/-- The pairing with the pure tensors is natural in both modules, on sections. -/
private theorem pairing_naturality (R : Sheaf J CommRingCat.{w})
    {M M' N N' : SheafOfModules.{w} (ringCatSheaf R)} (g : M ⟶ M') (h : N ⟶ N') (W : C)
    (m : M.val.obj (op W)) (n : N.val.obj (op W)) :
    (g ⊗ₘ h).val.app (op W) ((moduleTensorBilinearSheafMap R M N).hom.app (op W) (m, n)) =
      (moduleTensorBilinearSheafMap R M' N').hom.app (op W) (g.val.app (op W) m, h.val.app (op W) n) :=
  ConcreteCategory.congr_hom (CC := fun X => X)
    (NatTrans.congr_app (congrArg InducedCategory.Hom.hom (bilinearSheafMap_naturality R g h)) (op W))
    (m, n)

end Site

section Geometric

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- Evaluation of a pair of sections of a direct image is the pair of the evaluations. -/
private theorem evaluateDirectImageSection_pair (g : GeometricMorphism J K) (F F' : Sheaf K (Type w))
    {V : C} {U : D}
    (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
    (x : (g.R.obj F).obj.obj (op V)) (y : (g.R.obj F').obj.obj (op V)) :
    letI : PreservesLimitsOfSize.{0, 0} g.R := g.adj.rightAdjoint_preservesLimits
    letI : PreservesFiniteProducts g.R := inferInstance
    letI : g.R.Monoidal := Functor.Monoidal.ofChosenFiniteProducts g.R
    evaluateDirectImageSection (F := F ⊗ F') g p
        ((Functor.LaxMonoidal.μ g.R F F').hom.app (op V) (x, y)) =
      (evaluateDirectImageSection g p x, evaluateDirectImageSection g p y) := by
  letI : PreservesLimitsOfSize.{0, 0} g.R := g.adj.rightAdjoint_preservesLimits
  letI : PreservesFiniteProducts g.R := inferInstance
  letI : g.R.Monoidal := Functor.Monoidal.ofChosenFiniteProducts g.R
  have h1 := evaluateDirectImageSection_map g (SemiCartesianMonoidalCategory.fst F F') p
    ((Functor.LaxMonoidal.μ g.R F F').hom.app (op V) (x, y))
  have h2 := evaluateDirectImageSection_map g (SemiCartesianMonoidalCategory.snd F F') p
    ((Functor.LaxMonoidal.μ g.R F F').hom.app (op V) (x, y))
  letI hR : @Functor.Monoidal (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory g.R :=
    Functor.Monoidal.ofChosenFiniteProducts g.R
  have k1 : (g.R.map (SemiCartesianMonoidalCategory.fst F F')).hom.app (op V)
      ((Functor.LaxMonoidal.μ g.R F F').hom.app (op V) (x, y)) = x :=
    ConcreteCategory.congr_hom (CC := fun X => X) (NatTrans.congr_app
      (congrArg InducedCategory.Hom.hom (Functor.Monoidal.μ_fst g.R F F')) (op V)) (x, y)
  have k2 : (g.R.map (SemiCartesianMonoidalCategory.snd F F')).hom.app (op V)
      ((Functor.LaxMonoidal.μ g.R F F').hom.app (op V) (x, y)) = y :=
    ConcreteCategory.congr_hom (CC := fun X => X) (NatTrans.congr_app
      (congrArg InducedCategory.Hom.hom (Functor.Monoidal.μ_snd g.R F F')) (op V)) (x, y)
  rw [k1] at h1
  rw [k2] at h2
  exact Prod.ext h1.symm h2.symm

end Geometric

section Modules

variable {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasWeakSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  {R : Sheaf J CommRingCat.{u + 1}} {S : Sheaf K CommRingCat.{u + 1}}

/-- The pairing of the direct images with the pure tensors, on sections. -/
private theorem bilinearSheafMap_comp_directImageMu_app (φ : RingedToposMorphism R S)
    (X Y : SheafOfModules.{u + 1} (ringCatSheaf S)) (V : C)
    (a : ((moduleDirectImage φ).obj X).val.obj (op V)) (b : ((moduleDirectImage φ).obj Y).val.obj (op V)) :
    let SS := SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{u + 1})
    letI : PreservesLimitsOfSize.{0, 0} φ.geometric.R := φ.geometric.adj.rightAdjoint_preservesLimits
    letI : PreservesFiniteProducts φ.geometric.R := inferInstance
    letI : φ.geometric.R.Monoidal := Functor.Monoidal.ofChosenFiniteProducts φ.geometric.R
    (moduleDirectImageLaxMonoidalMu φ X Y).val.app (op V)
        ((moduleTensorBilinearSheafMap R ((moduleDirectImage φ).obj X) ((moduleDirectImage φ).obj Y)).hom.app
          (op V) (a, b)) =
      (φ.geometric.R.map (moduleTensorBilinearSheafMap S X Y)).hom.app (op V)
        ((Functor.LaxMonoidal.μ φ.geometric.R (SS.obj X) (SS.obj Y)).hom.app (op V) (a, b)) := by
  intro SS
  exact ConcreteCategory.congr_hom (CC := fun X => X) (NatTrans.congr_app (congrArg InducedCategory.Hom.hom
    (RingedToposMorphism.bilinearSheafMap_comp_directImageMu R S φ X Y)) (op V)) (a, b)

/-- The comparison of the pullback of a tensor product with the tensor product of the pullbacks sends the
value of the pure tensor of two sections to the pure tensor of their values. -/
private theorem pointValue_tensor (φ : RingedToposMorphism R S)
    (X Y : SheafOfModules.{u + 1} (ringCatSheaf R)) {V : C} {U : D}
    (p : (φ.geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
    (a : X.val.obj (op V)) (b : Y.val.obj (op V)) :
    letI : (modulePullback R S φ).Monoidal := modulePullbackMonoidal R S φ
    (Functor.OplaxMonoidal.δ (modulePullback R S φ) X Y).val.app (op U)
        (modulePullbackPointValue φ (X ⊗ Y) p
          ((moduleTensorBilinearSheafMap R X Y).hom.app (op V) (a, b))) =
      (moduleTensorBilinearSheafMap S ((modulePullback R S φ).obj X) ((modulePullback R S φ).obj Y)).hom.app
        (op U) (modulePullbackPointValue φ X p a, modulePullbackPointValue φ Y p b) := by
  letI : (modulePullback R S φ).Monoidal := modulePullbackMonoidal R S φ
  letI : (moduleDirectImage φ).LaxMonoidal := moduleDirectImageLaxMonoidal R S φ
  let P := modulePullback R S φ
  let G := moduleDirectImage φ
  let adj := modulePullbackDirectImageAdjunction R S φ
  let SR := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{u + 1})
  let SS := SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{u + 1})
  letI : PreservesLimitsOfSize.{0, 0} φ.geometric.R := φ.geometric.adj.rightAdjoint_preservesLimits
  letI : PreservesFiniteProducts φ.geometric.R := inferInstance
  letI : φ.geometric.R.Monoidal := Functor.Monoidal.ofChosenFiniteProducts φ.geometric.R
  have hδ : adj.homEquiv (X ⊗ Y) _ (Functor.OplaxMonoidal.δ P X Y) =
      (adj.unit.app X ⊗ₘ adj.unit.app Y) ≫ moduleDirectImageLaxMonoidalMu φ (P.obj X) (P.obj Y) :=
    (Equiv.apply_symm_apply _ _)
  refine (evaluateDirectImageSection_homEquiv φ (X ⊗ Y) _ (Functor.OplaxMonoidal.δ P X Y) p _).symm.trans
    ?_
  have hμ := bilinearSheafMap_comp_directImageMu_app φ (P.obj X) (P.obj Y) V
    ((adj.unit.app X).val.app (op V) a) ((adj.unit.app Y).val.app (op V) b)
  have h1 : ((adj.homEquiv (X ⊗ Y) _ (Functor.OplaxMonoidal.δ P X Y)).val.app (op V)).hom
        ((moduleTensorBilinearSheafMap R X Y).hom.app (op V) (a, b)) =
      (φ.geometric.R.map (moduleTensorBilinearSheafMap S (P.obj X) (P.obj Y))).hom.app (op V)
        ((Functor.LaxMonoidal.μ φ.geometric.R (SS.obj (P.obj X)) (SS.obj (P.obj Y))).hom.app (op V)
          ((adj.unit.app X).val.app (op V) a, (adj.unit.app Y).val.app (op V) b)) := by
    rw [hδ]
    refine Eq.trans ?_ hμ
    exact congrArg ((moduleDirectImageLaxMonoidalMu φ (P.obj X) (P.obj Y)).val.app (op V))
      (pairing_naturality R (adj.unit.app X) (adj.unit.app Y) V a b)
  refine (congrArg (evaluateDirectImageSection (F := SS.obj (P.obj X ⊗ P.obj Y)) φ.geometric p) h1).trans ?_
  refine (evaluateDirectImageSection_map φ.geometric
    (moduleTensorBilinearSheafMap S (P.obj X) (P.obj Y)) p _).trans ?_
  refine congrArg ((moduleTensorBilinearSheafMap S (P.obj X) (P.obj Y)).hom.app (op U)) ?_
  refine (evaluateDirectImageSection_pair φ.geometric (SS.obj (P.obj X)) (SS.obj (P.obj Y)) p _ _).trans ?_
  rw [modulePullbackPointValue_eq, modulePullbackPointValue_eq, modulePullbackUnitOnTypes_section,
    modulePullbackUnitOnTypes_section]

/-- The comparison of the pullback of the unit module with the unit module sends the value of a ring
section to the pulled back ring section. -/
theorem pointValue_unit (φ : RingedToposMorphism R S) {V : C} {U : D}
    (p : (φ.geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
    (c : (𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf R))).val.obj (op V)) :
    letI : (modulePullback R S φ).Monoidal := modulePullbackMonoidal R S φ
    (Functor.OplaxMonoidal.η (modulePullback R S φ)).val.app (op U)
        (modulePullbackPointValue φ (𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf R))) p c) =
      cotangentPulledBackRingSections φ.geometric φ.structureMap p c := by
  letI : (modulePullback R S φ).Monoidal := modulePullbackMonoidal R S φ
  letI : (moduleDirectImage φ).LaxMonoidal := moduleDirectImageLaxMonoidal R S φ
  let adj := modulePullbackDirectImageAdjunction R S φ
  have hη : adj.homEquiv _ _ (Functor.OplaxMonoidal.η (modulePullback R S φ)) =
      moduleDirectImageLaxMonoidalEpsilon φ := Equiv.apply_symm_apply _ _
  refine (evaluateDirectImageSection_homEquiv φ _ _
    (Functor.OplaxMonoidal.η (modulePullback R S φ)) p c).symm.trans ?_
  refine Eq.trans ?_ (evaluateDirectImageSection_ring φ.geometric φ.structureMap p c)
  refine congrArg (evaluateDirectImageSection
    (F := (sheafCompose K (forget CommRingCat.{u + 1})).obj S) φ.geometric p) ?_
  rw [hη]
  exact moduleDirectImageLaxMonoidalEpsilon_forget_app φ (op V) c

/-- Let `φ` be a morphism of ringed topoi, `N` a module on its target, `s` a section of `N` and `x` a
section of the dual of `N` over `V`, and `p` a point of the inverse image of `V` over `U`. The pullback of
`x` at `p`, read as a section of the dual of the pullback of `N`, takes at the pullback of `s` at `p` the
value which is the pullback of the value of `x` at `s`. -/
theorem evaluateSheafDualSection_pointValue (φ : RingedToposMorphism R S)
    (N : SheafOfModules.{u + 1} (ringCatSheaf R)) {V : C} {U : D}
    (p : (φ.geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
    (s : N.val.obj (op V)) (x : (SheafOfModules.dual N).val.obj (op V)) :
    letI : (modulePullback R S φ).Monoidal := modulePullbackMonoidal R S φ
    evaluateSheafDualSection S ((modulePullback R S φ).obj N) U (modulePullbackPointValue φ N p s)
        ((monoidalInternalDualComparison (modulePullback R S φ) N).val.app (op U)
          (modulePullbackPointValue φ (SheafOfModules.dual N) p x)) =
      cotangentPulledBackRingSections φ.geometric φ.structureMap p (evaluateSheafDualSection R N V s x) := by
  letI : (modulePullback R S φ).Monoidal := modulePullbackMonoidal R S φ
  let P := modulePullback R S φ
  let N' := SheafOfModules.dual N
  let κ : P.obj N' ⟶ SheafOfModules.dual (P.obj N) := monoidalInternalDualComparison P N
  let t := (moduleTensorBilinearSheafMap R N N').hom.app (op V) (s, x)
  let ev : N ⊗ N' ⟶ 𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf R)) := (ihom.ev N).app (𝟙_ _)
  have hκ : (𝟙 (P.obj N) ⊗ₘ κ) ≫ (ihom.ev (P.obj N)).app (𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf S))) =
      Functor.LaxMonoidal.μ P N N' ≫ P.map ev ≫ Functor.OplaxMonoidal.η P := by
    have h := uncurry_map_comp_monoidalInternalDualComparison P (Y := N) (𝟙 N')
    rw [P.map_id, Category.id_comp, MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq,
      MonoidalCategory.whiskerLeft_id, Category.id_comp] at h
    rw [id_tensorHom]
    exact h
  have hδ : Functor.OplaxMonoidal.δ P N N' ≫ (𝟙 (P.obj N) ⊗ₘ κ) ≫
        (ihom.ev (P.obj N)).app (𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf S))) =
      P.map ev ≫ Functor.OplaxMonoidal.η P := by
    rw [hκ, Functor.Monoidal.δ_μ_assoc]
  have h1 := congrArg (fun k => k.val.app (op U) (modulePullbackPointValue φ (N ⊗ N') p t)) hδ
  have h2 : (P.map ev ≫ Functor.OplaxMonoidal.η P).val.app (op U)
        (modulePullbackPointValue φ (N ⊗ N') p t) =
      cotangentPulledBackRingSections φ.geometric φ.structureMap p (evaluateSheafDualSection R N V s x) := by
    refine Eq.trans (congrArg ((Functor.OplaxMonoidal.η P).val.app (op U))
      ((modulePullbackPointValue_naturality φ ev p t).trans
        (congrArg (modulePullbackPointValue φ _ p) (ev_pairing R N V s x)))) ?_
    exact pointValue_unit φ p _
  refine Eq.trans ?_ (h1.trans h2)
  refine (ev_pairing S (P.obj N) U _ _).symm.trans ?_
  refine congrArg (((ihom.ev (P.obj N)).app (𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf S)))).val.app
    (op U)) ?_
  refine Eq.trans ?_ (congrArg ((𝟙 (P.obj N) ⊗ₘ κ).val.app (op U)) (pointValue_tensor φ N N' p s x).symm)
  exact (pairing_naturality S (𝟙 (P.obj N)) κ U _ _).symm

end Modules

end HodgeAtoms.Stack
