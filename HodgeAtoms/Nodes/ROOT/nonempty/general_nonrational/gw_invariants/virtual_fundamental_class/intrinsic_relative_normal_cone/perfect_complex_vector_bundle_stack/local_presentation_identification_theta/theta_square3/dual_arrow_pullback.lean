module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma_natural.dual_arrow_natural
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma_natural.cochain_double_map_f
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.two_term_sheaf_dual.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor_map_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.sheaf_cochain_dual.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_coherence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.pullback_cochain_dual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.map_dual_evaluation
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.dual_terms_etale
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat.module_inverse_image_exact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

variable {C D : Type u} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The module pullback along a morphism of ringed topoi is additive. -/
theorem modulePullback_additive
    (R₀ : Sheaf J CommRingCat.{u}) (R₁ : Sheaf K CommRingCat.{u})
    (φ : Sheaf.RingedToposMorphism R₀ R₁) :
    (Sheaf.modulePullback R₀ R₁ φ).Additive := by
  let α := (sheafCompose K (forget₂ CommRingCat RingCat.{u})).map φ.structureMap ≫
    (Functor.sheafPushforwardContinuousId RingCat.{u} K).inv.app (ringCatSheaf R₁)
  haveI : (PresheafOfModules.pushforward.{u} (F := 𝟭 D) α.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 D) α.hom)
  haveI : (SheafOfModules.pushforward.{u} (F := 𝟭 D) (J := K) (K := K) α).IsRightAdjoint :=
    (SheafOfModules.PullbackConstruction.adjunction.{u}
      (F := 𝟭 D) (J := K) (K := K) α).isRightAdjoint
  have hInv : (Sheaf.moduleInverseImage φ.geometric R₀).Additive :=
    preservesFiniteColimits_le_additiveFunctor _ _ _
      (Sheaf.moduleInverseImage_exact φ.geometric R₀).2
  have hPull : (SheafOfModules.pullback.{u} (F := 𝟭 D) (J := K) (K := K) α).Additive :=
    preservesFiniteColimits_le_additiveFunctor _ _ _ inferInstance
  haveI := hInv
  haveI := hPull
  change ((Sheaf.moduleInverseImage φ.geometric R₀) ⋙
    SheafOfModules.pullback.{u} (F := 𝟭 D) (J := K) (K := K) α).Additive
  infer_instance

/-! Probe the inverse components of `cochainDoubleFunctorMapComplexIso`. -/
theorem cochainDoubleFunctorMapComplexIso_inv_f
    {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C] [HasZeroMorphisms D]
    [HasZeroObject C] [HasZeroObject D] (F : C ⥤ D) [F.PreservesZeroMorphisms] (n : ℤ)
    (a : Arrow C) :
    let h : (ComplexShape.up ℤ).Rel n (n + 1) := rfl
    let hn : n ≠ n + 1 := by omega
    ((cochainDoubleFunctorMapComplexIso F n).inv.app a).f n =
        F.map (HomologicalComplex.doubleXIso₀ a.hom h).hom ≫
          (HomologicalComplex.doubleXIso₀ (F.map a.hom) h).inv ∧
    ((cochainDoubleFunctorMapComplexIso F n).inv.app a).f (n + 1) =
        F.map (HomologicalComplex.doubleXIso₁ a.hom h hn).hom ≫
          (HomologicalComplex.doubleXIso₁ (F.map a.hom) h hn).inv := by
  intro h hn
  let source : HomologicalComplex D (ComplexShape.up ℤ) :=
    (F.mapArrow ⋙ cochainDoubleFunctor D n).obj a
  let target : HomologicalComplex D (ComplexShape.up ℤ) :=
    (cochainDoubleFunctor C n ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ)).obj a
  let e := cochainDoubleFunctorMapComplexIso F n
  have hcompSrc (i : ℤ) : (e.hom.app a).f i ≫ (e.inv.app a).f i = 𝟙 (source.X i) := by
    have hleft : e.hom.app a ≫ e.inv.app a = 𝟙 source := by
      simpa [e, source] using congrArg (fun τ => τ.app a) e.hom_inv_id
    have hh := congrArg (fun τ : source ⟶ source => τ.f i) hleft
    rw [HomologicalComplex.comp_f] at hh
    simpa only [HomologicalComplex.id_f] using hh
  have hcompTgt (i : ℤ) : (e.inv.app a).f i ≫ (e.hom.app a).f i = 𝟙 (target.X i) := by
    have hleft : e.inv.app a ≫ e.hom.app a = 𝟙 target := by
      simpa [e, target] using congrArg (fun τ => τ.app a) e.inv_hom_id
    have hh := congrArg (fun τ : target ⟶ target => τ.f i) hleft
    rw [HomologicalComplex.comp_f] at hh
    simpa only [HomologicalComplex.id_f] using hh
  have hspec := cochainDoubleFunctorMapComplexIso_spec F n a
  constructor
  · let A : source.X n ≅ F.obj a.left := HomologicalComplex.doubleXIso₀ (F.map a.hom) h
    let B : (HomologicalComplex.double a.hom h).X n ≅ a.left :=
      HomologicalComplex.doubleXIso₀ a.hom h
    let expr : target.X n ⟶ source.X n := F.map B.hom ≫ A.inv
    have hEq : (e.hom.app a).f n = A.hom ≫ F.map B.inv := hspec.1
    have hexpr : (e.hom.app a).f n ≫ expr = 𝟙 (source.X n) := by
      rw [hEq]
      have hB : F.map B.inv ≫ F.map B.hom = 𝟙 (F.obj a.left) := by
        rw [← F.map_comp, Iso.inv_hom_id, F.map_id]
      calc
        (A.hom ≫ F.map B.inv) ≫ (F.map B.hom ≫ A.inv)
            = A.hom ≫ (F.map B.inv ≫ F.map B.hom) ≫ A.inv := by
              simp only [Category.assoc]
        _ = A.hom ≫ A.inv := by rw [hB]; simp
        _ = 𝟙 (source.X n) := by simpa [source] using A.hom_inv_id
    change (e.inv.app a).f n = expr
    calc (e.inv.app a).f n
        = (e.inv.app a).f n ≫ 𝟙 (source.X n) := (Category.comp_id _).symm
      _ = (e.inv.app a).f n ≫ ((e.hom.app a).f n ≫ expr) := by rw [hexpr]
      _ = ((e.inv.app a).f n ≫ (e.hom.app a).f n) ≫ expr :=
          (Category.assoc _ _ _).symm
      _ = 𝟙 (target.X n) ≫ expr := by rw [hcompTgt n]
      _ = expr := Category.id_comp _
  · let A : source.X (n + 1) ≅ F.obj a.right :=
      HomologicalComplex.doubleXIso₁ (F.map a.hom) h hn
    let B : (HomologicalComplex.double a.hom h).X (n + 1) ≅ a.right :=
      HomologicalComplex.doubleXIso₁ a.hom h hn
    let expr : target.X (n + 1) ⟶ source.X (n + 1) := F.map B.hom ≫ A.inv
    have hEq : (e.hom.app a).f (n + 1) = A.hom ≫ F.map B.inv := hspec.2
    have hexpr : (e.hom.app a).f (n + 1) ≫ expr = 𝟙 (source.X (n + 1)) := by
      rw [hEq]
      have hB : F.map B.inv ≫ F.map B.hom = 𝟙 (F.obj a.right) := by
        rw [← F.map_comp, Iso.inv_hom_id, F.map_id]
      calc
        (A.hom ≫ F.map B.inv) ≫ (F.map B.hom ≫ A.inv)
            = A.hom ≫ (F.map B.inv ≫ F.map B.hom) ≫ A.inv := by
              simp only [Category.assoc]
        _ = A.hom ≫ A.inv := by rw [hB]; simp
        _ = 𝟙 (source.X (n + 1)) := by simpa [source] using A.hom_inv_id
    change (e.inv.app a).f (n + 1) = expr
    calc (e.inv.app a).f (n + 1)
        = (e.inv.app a).f (n + 1) ≫ 𝟙 (source.X (n + 1)) := (Category.comp_id _).symm
      _ = (e.inv.app a).f (n + 1) ≫ ((e.hom.app a).f (n + 1) ≫ expr) := by rw [hexpr]
      _ = ((e.inv.app a).f (n + 1) ≫ (e.hom.app a).f (n + 1)) ≫ expr :=
          (Category.assoc _ _ _).symm
      _ = 𝟙 (target.X (n + 1)) ≫ expr := by rw [hcompTgt (n + 1)]
      _ = expr := Category.id_comp _

example {C : Type*} [Category* C] [HasZeroMorphisms C] (K : CochainComplex C ℤ) :
    eqToIso (congrArg K.X (Int.neg_neg (0 : ℤ))) = Iso.refl _ := by
  rfl

example {C : Type*} [Category* C] [HasZeroMorphisms C] (K : CochainComplex C ℤ) :
    eqToIso (congrArg K.X (Int.neg_neg (-1 : ℤ))) = Iso.refl _ := by
  rfl

section arrowIsoComponents

variable {C₀ : Type u} [SmallCategory C₀] {J₀ : GrothendieckTopology C₀}
  [HasWeakSheafify J₀ AddCommGrpCat.{u}] [J₀.WEqualsLocallyBijective AddCommGrpCat.{u}]

theorem sheafCochainDualArrowIso_hom_f_zero
    (R : Sheaf J₀ CommRingCat.{u})
    (a : Arrow (SheafOfModules.{u} (ringCatSheaf R)))
    (hP : ∀ i : ℤ, i ≠ -1 → i ≠ 0 →
      IsZero (((cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R)) (-1)).obj a).X i)) :
    (sheafCochainDualArrowIso R a hP).hom.f 0 =
      (CochainComplex.scaleDifferentialXIso _ (fun j => (j + 1).negOnePow) 0).hom ≫
        ((MonoidalClosed.internalHom.flip).obj (SheafOfModules.unit (ringCatSheaf R))).map
          (HomologicalComplex.doubleXIso₁ a.hom (by decide) (by decide)).inv.op ≫
        (HomologicalComplex.doubleXIso₀ (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1)
          ((MonoidalClosed.pre a.hom).app
            (SheafOfModules.unit (ringCatSheaf R))) (by decide)).inv := by
  let h : (ComplexShape.up ℤ).Rel (-1) 0 := by decide
  let hn : (-1 : ℤ) ≠ 0 := by decide
  let D := (MonoidalClosed.internalHom.flip).obj
    (SheafOfModules.unit (ringCatSheaf R))
  let P := (cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R)) (-1)).obj a
  rw [sheafCochainDualArrowIso_hom_eq R a hP]
  change (sheafCochainDualTwoTermIso R P hP).hom.f 0 ≫
      ((cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).map
        (transposeDoubleArrowIso D a).hom).f 0 = _
  rw [sheafCochainDualTwoTermIso_hom_f_zero]
  let h01 : (ComplexShape.up ℤ).Rel 0 1 := by decide
  let hn01 : (0 : ℤ) ≠ 1 := by decide
  let trans := transposeDoubleArrowIso D a
  have hmap := HodgeAtoms.cochainDoubleFunctor_map_f0 0 trans.hom
  rw [hmap]
  have hleft : trans.hom.left = D.map (HomologicalComplex.doubleXIso₁ a.hom h hn).inv.op :=
    (transposeDoubleArrowIso_hom D a).1
  rw [hleft]
  have hsrc : (Arrow.mk (D.map (P.d (-1) 0).op)).hom =
      (MonoidalClosed.pre (P.d (-1) 0)).app (SheafOfModules.unit (ringCatSheaf R)) := rfl
  have htgt : (Arrow.mk (D.map a.hom.op)).hom =
      (MonoidalClosed.pre a.hom).app (SheafOfModules.unit (ringCatSheaf R)) := rfl
  rw [hsrc, htgt]
  erw [Category.assoc, Iso.inv_hom_id_assoc]
  rfl

theorem sheafCochainDualArrowIso_hom_f_one
    (R : Sheaf J₀ CommRingCat.{u})
    (a : Arrow (SheafOfModules.{u} (ringCatSheaf R)))
    (hP : ∀ i : ℤ, i ≠ -1 → i ≠ 0 →
      IsZero (((cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R)) (-1)).obj a).X i)) :
    (sheafCochainDualArrowIso R a hP).hom.f 1 =
      - ((CochainComplex.scaleDifferentialXIso _ (fun j => (j + 1).negOnePow) 1).hom ≫
        ((MonoidalClosed.internalHom.flip).obj (SheafOfModules.unit (ringCatSheaf R))).map
          (HomologicalComplex.doubleXIso₀ a.hom (by decide)).inv.op ≫
        (HomologicalComplex.doubleXIso₁ (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1)
          ((MonoidalClosed.pre a.hom).app
            (SheafOfModules.unit (ringCatSheaf R))) (by decide) (by decide)).inv) := by
  let h' : (ComplexShape.up ℤ).Rel (-1) 0 := by decide
  let h₀ : (ComplexShape.up ℤ).Rel 0 1 := by decide
  let hn₀ : (0 : ℤ) ≠ 1 := by decide
  let D := (MonoidalClosed.internalHom.flip).obj
    (SheafOfModules.unit (ringCatSheaf R))
  let P := (cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R)) (-1)).obj a
  rw [sheafCochainDualArrowIso_hom_eq R a hP]
  change (sheafCochainDualTwoTermIso R P hP).hom.f 1 ≫
      ((cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).map
        (transposeDoubleArrowIso D a).hom).f 1 = _
  rw [sheafCochainDualTwoTermIso_hom_f_one]
  let trans := transposeDoubleArrowIso D a
  have hmap := HodgeAtoms.cochainDoubleFunctor_map_f1_zero trans.hom
  rw [hmap]
  have hright : trans.hom.right = D.map (HomologicalComplex.doubleXIso₀ a.hom h').inv.op :=
    (transposeDoubleArrowIso_hom D a).2
  rw [hright]
  have hsrc : (Arrow.mk (D.map (P.d (-1) 0).op)).hom =
      (MonoidalClosed.pre (P.d (-1) 0)).app (SheafOfModules.unit (ringCatSheaf R)) := rfl
  have htgt : (Arrow.mk (D.map a.hom.op)).hom =
      (MonoidalClosed.pre a.hom).app (SheafOfModules.unit (ringCatSheaf R)) := rfl
  rw [hsrc, htgt]
  erw [Preadditive.neg_comp, Category.assoc, Iso.inv_hom_id_assoc]
  rfl

end arrowIsoComponents

theorem sheafCochainDual_map_degree_zero
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    {K₂ K₁ : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ} (q : K₂ ⟶ K₁) :
    let dual := (MonoidalClosed.internalHom.flip).obj
      (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))
    ((sheafCochainDual R).map q.op).f 0 ≫
      (CochainComplex.scaleDifferentialXIso
        (((dual.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((CochainComplex.opEquivalence (SheafOfModules.{u} (ringCatSheaf R))).functor.obj (op K₂))))
        (fun j => (j + 1).negOnePow) 0).hom =
    (CochainComplex.scaleDifferentialXIso
        (((dual.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((CochainComplex.opEquivalence (SheafOfModules.{u} (ringCatSheaf R))).functor.obj (op K₁))))
        (fun j => (j + 1).negOnePow) 0).hom ≫
      (MonoidalClosed.pre (q.f 0)).app (SheafOfModules.unit (ringCatSheaf R)) := by
  intro dual
  have h := sheafCochainDual_map_degree R q (0 : ℤ)
  dsimp only at h
  erw [Functor.mapIso_refl] at h
  erw [Functor.mapIso_refl] at h
  erw [Iso.refl_symm, Iso.trans_refl] at h
  erw [Iso.refl_symm, Iso.trans_refl] at h
  exact h

theorem sheafCochainDual_map_degree_one
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    {K₂ K₁ : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ} (q : K₂ ⟶ K₁) :
    let dual := (MonoidalClosed.internalHom.flip).obj
      (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))
    ((sheafCochainDual R).map q.op).f 1 ≫
      (CochainComplex.scaleDifferentialXIso
        (((dual.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((CochainComplex.opEquivalence (SheafOfModules.{u} (ringCatSheaf R))).functor.obj (op K₂))))
        (fun j => (j + 1).negOnePow) 1).hom =
    (CochainComplex.scaleDifferentialXIso
        (((dual.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((CochainComplex.opEquivalence (SheafOfModules.{u} (ringCatSheaf R))).functor.obj (op K₁))))
        (fun j => (j + 1).negOnePow) 1).hom ≫
      (MonoidalClosed.pre (q.f (-1))).app (SheafOfModules.unit (ringCatSheaf R)) := by
  intro dual
  have h := sheafCochainDual_map_degree R q (-1 : ℤ)
  dsimp only at h
  erw [Functor.mapIso_refl] at h
  erw [Functor.mapIso_refl] at h
  erw [Iso.refl_symm, Iso.trans_refl] at h
  erw [Iso.refl_symm, Iso.trans_refl] at h
  exact h

end HodgeAtoms.Stack
