module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5_public.totalPullbackTwoMorphismComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_mu_bilinear_fun.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4_mu.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4_mu_app.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5_public.totalPullbackTwoMorphismComparison.api

public noncomputable section

open CategoryTheory
open CategoryTheory.Functor.LaxMonoidal
open MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512

universe w

namespace CategoryTheory.Sheaf

section DirectImageTwoMu

set_option backward.isDefEq.respectTransparency false

private lemma geometricTwo_muBilinearFun_eq
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {f f' : RingedToposMorphism R S} (a : RingedToposMorphism.Iso f f')
    (M N : SheafOfModules.{w} (ringCatSheaf S)) (V : Cᵒᵖ)
    (m : ((moduleDirectImage f').obj M).val.obj V)
    (n : ((moduleDirectImage f').obj N).val.obj V) :
    let XM := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).obj M
    let XN := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).obj N
    let XMN := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).obj (M ⊗ N)
    (a.toGeometricIso.beta.inv.app XMN).hom.app V
        (moduleDirectImageLaxMonoidalMuBilinearFun f' M N V m n) =
      moduleDirectImageLaxMonoidalMuBilinearFun f M N V
        ((a.toGeometricIso.beta.inv.app XM).hom.app V m)
        ((a.toGeometricIso.beta.inv.app XN).hom.app V n) := by
  let _ := SemiCartesianMonoidalCategory.toMonoidalCategory (C := Sheaf J (Type w))
  let _ := SemiCartesianMonoidalCategory.toMonoidalCategory (C := Sheaf K (Type w))
  let _ : Limits.PreservesLimitsOfSize.{0, 0} f.geometric.R :=
    f.geometric.adj.rightAdjoint_preservesLimits
  let _ : Limits.PreservesLimitsOfSize.{0, 0} f'.geometric.R :=
    f'.geometric.adj.rightAdjoint_preservesLimits
  let _ : Limits.PreservesFiniteProducts f.geometric.R := inferInstance
  let _ : Limits.PreservesFiniteProducts f'.geometric.R := inferInstance
  let _ : f.geometric.R.Monoidal := Functor.Monoidal.ofChosenFiniteProducts f.geometric.R
  let _ : f'.geometric.R.Monoidal := Functor.Monoidal.ofChosenFiniteProducts f'.geometric.R
  intro XM XN XMN
  have hMuNat :
      Functor.LaxMonoidal.μ f'.geometric.R XM XN ≫ a.toGeometricIso.beta.inv.app (XM ⊗ XN) =
        (a.toGeometricIso.beta.inv.app XM ⊗ₘ a.toGeometricIso.beta.inv.app XN) ≫
          Functor.LaxMonoidal.μ f.geometric.R XM XN := by
    have hδ : a.toGeometricIso.beta.inv.app (XM ⊗ XN) ≫ Functor.OplaxMonoidal.δ f.geometric.R XM XN =
        Functor.OplaxMonoidal.δ f'.geometric.R XM XN ≫
          (a.toGeometricIso.beta.inv.app XM ⊗ₘ a.toGeometricIso.beta.inv.app XN) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Functor.OplaxMonoidal.δ_fst, Category.assoc,
          CartesianMonoidalCategory.tensorHom_fst, ← Category.assoc,
          Functor.OplaxMonoidal.δ_fst, a.toGeometricIso.beta.inv.naturality]
      · rw [Category.assoc, Functor.OplaxMonoidal.δ_snd, Category.assoc,
          CartesianMonoidalCategory.tensorHom_snd, ← Category.assoc,
          Functor.OplaxMonoidal.δ_snd, a.toGeometricIso.beta.inv.naturality]
    rw [← cancel_mono (Functor.OplaxMonoidal.δ f.geometric.R XM XN),
      Category.assoc, hδ, Functor.Monoidal.μ_δ_assoc, Category.assoc, Functor.Monoidal.μ_δ]
    erw [Category.comp_id]
  have hEq :
      (Functor.LaxMonoidal.μ f'.geometric.R XM XN ≫
          f'.geometric.R.map (moduleTensorBilinearSheafMap S M N)) ≫
        a.toGeometricIso.beta.inv.app XMN =
      (a.toGeometricIso.beta.inv.app XM ⊗ₘ a.toGeometricIso.beta.inv.app XN) ≫
        (Functor.LaxMonoidal.μ f.geometric.R XM XN ≫
          f.geometric.R.map (moduleTensorBilinearSheafMap S M N)) := by
    rw [Category.assoc, a.toGeometricIso.beta.inv.naturality, ← Category.assoc, hMuNat,
      Category.assoc]
  rw [moduleDirectImageLaxMonoidalMuBilinearFun_eq f' M N V m n,
    moduleDirectImageLaxMonoidalMuBilinearFun_eq f M N V]
  exact ConcreteCategory.congr_hom (CC := fun X => X)
    (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hEq) V) (m, n)

private lemma moduleDirectImageTwoIso_hom_app_apply
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {f f' : RingedToposMorphism R S} (a : RingedToposMorphism.Iso f f')
    (P : SheafOfModules.{w} (ringCatSheaf S)) (V : Cᵒᵖ)
    (x : ((moduleDirectImage f').obj P).val.obj V) :
    (((moduleDirectImageTwoIso a).hom.app P).val.app V).hom x =
      (a.toGeometricIso.beta.inv.app
        ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
          sheafCompose K (forget AddCommGrpCat.{w})).obj P)).hom.app V x := rfl

attribute [local irreducible] moduleDirectImageTwoIso

private lemma directImageTwo_μ_of_bilin
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (f f' : RingedToposMorphism R S)
    (M N : SheafOfModules.{w} (ringCatSheaf S))
    (eM : (moduleDirectImage f').obj M ⟶ (moduleDirectImage f).obj M)
    (eN : (moduleDirectImage f').obj N ⟶ (moduleDirectImage f).obj N)
    (eMN : (moduleDirectImage f').obj (M ⊗ N) ⟶ (moduleDirectImage f).obj (M ⊗ N))
    (hBilin : ∀ (V : Cᵒᵖ) m n,
      (eMN.val.app V).hom (moduleDirectImageLaxMonoidalMuBilinearFun f' M N V m n) =
        moduleDirectImageLaxMonoidalMuBilinearFun f M N V
          ((eM.val.app V).hom m) ((eN.val.app V).hom n)) :
    moduleDirectImageLaxMonoidalMu f' M N ≫ eMN =
      (eM ⊗ₘ eN) ≫ moduleDirectImageLaxMonoidalMu f M N := by
  simp only [moduleDirectImageLaxMonoidalMu]
  rw [_root_.SheafOfModules.tensorUnderlyingIso_naturality_assoc eM eN, Category.assoc]
  rw [cancel_epi (((moduleDirectImage f').obj M).tensorUnderlyingIso
    ((moduleDirectImage f').obj N)).hom]
  rw [← (PresheafOfModules.sheafificationAdjunction
    (𝟙 (ringCatSheaf R).obj)).homEquiv_naturality_left_symm]
  rw [← (PresheafOfModules.sheafificationAdjunction
    (𝟙 (ringCatSheaf R).obj)).homEquiv_naturality_right_symm]
  refine (Equiv.apply_eq_iff_eq
    ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).homEquiv _ _).symm).mpr ?_
  apply PresheafOfModules.hom_ext
  intro V
  simp only [PresheafOfModules.comp_app]
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro m n
  have hApp := PresheafOfModulesOfCommRing.tensorHom_app eM.val eN.val V
  have hRightApp {P Q : SheafOfModules.{w} (ringCatSheaf R)} (ψ : P ⟶ Q) (x : P.val.obj V) :
      (((SheafOfModules.forget (ringCatSheaf R) ⋙
          PresheafOfModules.restrictScalars (𝟙 (ringCatSheaf R).obj)).map ψ).app V).hom x =
        (ψ.val.app V).hom x := rfl
  have hLift' :
      (TensorProduct.lift (moduleDirectImageLaxMonoidalMuBilinear f' M N V))
          (m ⊗ₜ[↑(R.obj.obj V)] n) =
        moduleDirectImageLaxMonoidalMuBilinearFun f' M N V m n := rfl
  have hLift (m' : ((moduleDirectImage f).obj M).val.obj V)
      (n' : ((moduleDirectImage f).obj N).val.obj V) :
      (TensorProduct.lift (moduleDirectImageLaxMonoidalMuBilinear f M N V))
          (m' ⊗ₜ[↑(R.obj.obj V)] n') =
        moduleDirectImageLaxMonoidalMuBilinearFun f M N V m' n' := rfl
  have hT :
      (ModuleCat.Hom.hom
          (PresheafOfModules.Hom.app' eM.val V ⊗ₘ PresheafOfModules.Hom.app' eN.val V))
        (m ⊗ₜ[↑(R.obj.obj V)] n) =
      (ModuleCat.Hom.hom (eM.val.app V) m) ⊗ₜ[↑(R.obj.obj V)]
        (ModuleCat.Hom.hom (eN.val.app V) n) := rfl
  simp only [hApp, moduleDirectImageLaxMonoidalMuPresheafApp, ModuleCat.hom_comp,
    ModuleCat.hom_ofHom, LinearMap.comp_apply]
  erw [hLift', hRightApp, hT, hLift]
  exact hBilin V m n

/-- Module direct image along a ringed-topos morphism f' is compatible with the lax tensor
maps under the direct-image comparison along an invertible 2-morphism `f ≅ f'`. -/
@[blueprint "module_direct_image_two_iso_mu"]
theorem moduleDirectImageTwoIso_μ
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {f f' : RingedToposMorphism R S} (a : RingedToposMorphism.Iso f f')
    (M N : SheafOfModules.{w} (ringCatSheaf S)) :
    (moduleDirectImageLaxMonoidal R S f').μ M N ≫ (moduleDirectImageTwoIso a).hom.app (M ⊗ N) =
      ((moduleDirectImageTwoIso a).hom.app M ⊗ₘ (moduleDirectImageTwoIso a).hom.app N) ≫
        (moduleDirectImageLaxMonoidal R S f).μ M N := by
  refine directImageTwo_μ_of_bilin f f' M N
    ((moduleDirectImageTwoIso a).hom.app M)
    ((moduleDirectImageTwoIso a).hom.app N)
    ((moduleDirectImageTwoIso a).hom.app (M ⊗ N)) ?_
  intro V m n
  rw [moduleDirectImageTwoIso_hom_app_apply, moduleDirectImageTwoIso_hom_app_apply,
    moduleDirectImageTwoIso_hom_app_apply]
  exact geometricTwo_muBilinearFun_eq a M N V m n

end DirectImageTwoMu

attribute [local instance]
  derived_monoidal_structure
  derived_symmetric_monoidal_tensor
  flatCochainLocalization
  flatKFlatCochainPullbackMonoidal
  totalLeftPullbackFlatKFlatLifting

private lemma homEquiv_comp_of_conjugate
    {A B : Type*} [Category* A] [Category* B]
    {F F' : A ⥤ B} {G G' : B ⥤ A} (adj : F ⊣ G) (adj' : F' ⊣ G')
    (α : F ⟶ F') (X : A) (Y : B) (h : F'.obj X ⟶ Y) :
    adj.homEquiv X Y (α.app X ≫ h) =
      adj'.homEquiv X Y h ≫ (conjugateEquiv adj' adj α).app Y := by
  rw [conjugateEquiv_apply_app, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
    ← Category.assoc (adj'.unit.app X ≫ G'.map h)]
  erw [adj.unit.naturality (adj'.unit.app X ≫ G'.map h)]
  simp only [Functor.comp_obj, Functor.comp_map, Category.assoc, ← G.map_comp]
  rw [α.naturality_assoc, F'.map_comp_assoc]
  erw [adj'.counit.naturality]
  simp only [Functor.id_obj, Functor.id_map, adj'.left_triangle_components_assoc]

private lemma conjugateIso_μ_of_right_μ
    {A B : Type*} [Category* A] [Category* B] [MonoidalCategory A] [MonoidalCategory B]
    {F F' : A ⥤ B} {G G' : B ⥤ A} (adj : F ⊣ G) (adj' : F' ⊣ G')
    [G.LaxMonoidal] [G'.LaxMonoidal] [F.Monoidal] [F'.Monoidal]
    (hδ : ∀ X Y, Functor.OplaxMonoidal.δ F X Y =
      @Functor.OplaxMonoidal.δ _ _ _ _ _ _ F adj.leftAdjointOplaxMonoidal X Y)
    (hδ' : ∀ X Y, Functor.OplaxMonoidal.δ F' X Y =
      @Functor.OplaxMonoidal.δ _ _ _ _ _ _ F' adj'.leftAdjointOplaxMonoidal X Y)
    (e : G' ≅ G)
    (hμ : ∀ X Y, μ G' X Y ≫ e.hom.app (X ⊗ Y) = (e.hom.app X ⊗ₘ e.hom.app Y) ≫ μ G X Y)
    (X Y : A) :
    μ F X Y ≫ ((conjugateIsoEquiv adj' adj).symm e).hom.app (X ⊗ Y) =
      (((conjugateIsoEquiv adj' adj).symm e).hom.app X ⊗ₘ
        ((conjugateIsoEquiv adj' adj).symm e).hom.app Y) ≫ μ F' X Y := by
  let α : F ⟶ F' := ((conjugateIsoEquiv adj' adj).symm e).hom
  have hconj : conjugateEquiv adj' adj α = e.hom := by
    simp [α]
  have hZ : ∀ Z : A, adj.unit.app Z ≫ G.map (α.app Z) = adj'.unit.app Z ≫ e.hom.app (F'.obj Z) := by
    intro Z
    have h1 := homEquiv_comp_of_conjugate adj adj' α Z (F'.obj Z) (𝟙 (F'.obj Z))
    simp only [Category.comp_id, hconj, Adjunction.homEquiv_unit, Functor.map_id] at h1
    erw [Category.comp_id] at h1
    exact h1
  have hδ_eq : α.app (X ⊗ Y) ≫ Functor.OplaxMonoidal.δ F' X Y =
      Functor.OplaxMonoidal.δ F X Y ≫ (α.app X ⊗ₘ α.app Y) := by
    apply (adj.homEquiv (X ⊗ Y) (F'.obj X ⊗ F'.obj Y)).injective
    rw [homEquiv_comp_of_conjugate adj adj', hconj, adj.homEquiv_naturality_right,
      hδ X Y, hδ' X Y, Adjunction.leftAdjointOplaxMonoidal_δ,
      Adjunction.leftAdjointOplaxMonoidal_δ, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      Category.assoc, hμ (F'.obj X) (F'.obj Y), ← Category.assoc, tensorHom_comp_tensorHom,
      Category.assoc, ← Functor.LaxMonoidal.μ_natural, ← Category.assoc, tensorHom_comp_tensorHom,
      hZ X, hZ Y]
  have h1 := congrArg (fun u => μ F X Y ≫ u ≫ μ F' X Y) hδ_eq
  rw [Category.assoc, Category.assoc, Functor.Monoidal.δ_μ, Category.comp_id,
    ← Category.assoc (μ F X Y), Functor.Monoidal.μ_δ, Category.id_comp] at h1
  exact h1

private lemma pullbackTwoIso_μ
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {f f' : RingedToposMorphism R S} (a : RingedToposMorphism.Iso f f')
    (M N : SheafOfModules.{w} (ringCatSheaf R)) :
    letI := modulePullbackMonoidal R S f
    letI := modulePullbackMonoidal R S f'
    μ (modulePullback R S f) M N ≫ (modulePullbackTwoIso a).hom.app (M ⊗ N) =
      ((modulePullbackTwoIso a).hom.app M ⊗ₘ (modulePullbackTwoIso a).hom.app N) ≫
        μ (modulePullback R S f') M N := by
  rw [modulePullbackTwoIso]
  exact @conjugateIso_μ_of_right_μ _ _ _ _ _ _ _ _ _ _
    (modulePullbackDirectImageAdjunction R S f)
    (modulePullbackDirectImageAdjunction R S f')
    (moduleDirectImageLaxMonoidal R S f)
    (moduleDirectImageLaxMonoidal R S f')
    (modulePullbackMonoidal R S f)
    (modulePullbackMonoidal R S f')
    (fun _ _ => rfl) (fun _ _ => rfl)
    (moduleDirectImageTwoIso a) (moduleDirectImageTwoIso_μ a) M N

set_option backward.isDefEq.respectTransparency false in
private lemma cochainPullbackTwoIso_μ
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {f f' : RingedToposMorphism R S} (a : RingedToposMorphism.Iso f f')
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    [(modulePullback R S f).Additive]
    [(modulePullback R S f').Additive] :
    let AR := SheafOfModules.{w} (ringCatSheaf R)
    let AS := SheafOfModules.{w} (ringCatSheaf S)
    let PR : ObjectProperty (HomotopyCategory AR (ComplexShape.up ℤ)) :=
      fun X => CochainComplex.IsKFlat X.as ∧ ∀ n, Flat R (X.as.X n)
    let qR : CochainComplex AR ℤ ⥤ HomotopyCategory AR (ComplexShape.up ℤ) :=
      HomotopyCategory.quotient AR (ComplexShape.up ℤ)
    let PcR := PR.inverseImage qR
    let PS : ObjectProperty (HomotopyCategory AS (ComplexShape.up ℤ)) :=
      fun X => CochainComplex.IsKFlat X.as ∧ ∀ n, Flat S (X.as.X n)
    let qS : CochainComplex AS ℤ ⥤ HomotopyCategory AS (ComplexShape.up ℤ) :=
      HomotopyCategory.quotient AS (ComplexShape.up ℤ)
    let PcS := PS.inverseImage qS
    letI : PcR.IsMonoidal := flat_kflat_monoidal_closure R
    letI : PcS.IsMonoidal := flat_kflat_monoidal_closure S
    let P := flatKFlatCochainPullback R S f
    let P' := flatKFlatCochainPullback R S f'
    let fObj : ∀ x : PcR.FullSubcategory, P.obj x ⟶ P'.obj x := fun x =>
      ObjectProperty.homMk
        ((NatIso.mapHomologicalComplex (modulePullbackTwoIso a) (ComplexShape.up ℤ)).hom.app x.obj)
    ∀ x y : PcR.FullSubcategory,
      μ P x y ≫ fObj (x ⊗ y) = (fObj x ⊗ₘ fObj y) ≫ μ P' x y := by
  intro AR AS PR qR PcR PS qS PcS
  let _ : PcR.IsMonoidal := flat_kflat_monoidal_closure R
  let _ : PcS.IsMonoidal := flat_kflat_monoidal_closure S
  intro P P' fObj x y
  apply InducedCategory.hom_ext
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q hpq
  simp only [ObjectProperty.FullSubcategory.comp_hom, HomologicalComplex.comp_f]
  change HomologicalComplex.ιTensorObj ((P.obj x).obj) ((P.obj y).obj) p q n hpq ≫
      ((flatKFlatCochainPullbackMu R S f x y).hom.f n ≫ (fObj (x ⊗ y)).hom.f n) =
    HomologicalComplex.ιTensorObj ((P.obj x).obj) ((P.obj y).obj) p q n hpq ≫
      (((fObj x ⊗ₘ fObj y).hom).f n ≫ (flatKFlatCochainPullbackMu R S f' x y).hom.f n)
  erw [flatKFlatCochainPullbackMu_eq R S f x y,
    flatKFlatCochainPullbackMu_eq R S f' x y]
  dsimp only [ObjectProperty.homMk_hom]
  have hLHS :
      HomologicalComplex.ιTensorObj ((P.obj x).obj) ((P.obj y).obj) p q n hpq ≫
        (flatKFlatCochainPullbackMuApp R S f x y n ≫ (fObj (x ⊗ y)).hom.f n) =
      (((modulePullbackTwoIso a).hom.app (x.obj.X p) ⊗ₘ
          (modulePullbackTwoIso a).hom.app (y.obj.X q)) ≫
        (letI := modulePullbackMonoidal R S f';
          μ (modulePullback R S f') (x.obj.X p) (y.obj.X q))) ≫
        (modulePullback R S f').map (HomologicalComplex.ιTensorObj x.obj y.obj p q n hpq) := by
    simp only [flatKFlatCochainPullbackMuApp_eq]
    erw [HomologicalComplex.ι_mapBifunctorDesc_assoc]
    rw [Category.assoc]
    have hf : (fObj (x ⊗ y)).hom.f n = (modulePullbackTwoIso a).hom.app ((x ⊗ y).obj.X n) := rfl
    rw [hf]
    erw [(modulePullbackTwoIso a).hom.naturality]
    rw [← Category.assoc, pullbackTwoIso_μ a (x.obj.X p) (y.obj.X q)]
  have hRHS :
      HomologicalComplex.ιTensorObj ((P.obj x).obj) ((P.obj y).obj) p q n hpq ≫
        (((fObj x ⊗ₘ fObj y).hom).f n ≫ flatKFlatCochainPullbackMuApp R S f' x y n) =
      (((modulePullbackTwoIso a).hom.app (x.obj.X p) ⊗ₘ
          (modulePullbackTwoIso a).hom.app (y.obj.X q)) ≫
        (letI := modulePullbackMonoidal R S f';
          μ (modulePullback R S f') (x.obj.X p) (y.obj.X q))) ≫
        (modulePullback R S f').map (HomologicalComplex.ιTensorObj x.obj y.obj p q n hpq) := by
    erw [HomologicalComplex.ι_mapBifunctorMap_assoc]
    simp only [flatKFlatCochainPullbackMuApp_eq]
    erw [HomologicalComplex.ι_mapBifunctorDesc]
    rw [Category.assoc]
    rfl
  exact hLHS.trans hRHS.symm

private lemma comp_μ_of_obj_hom
    {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory C]
    (P P' : A ⥤ B) (L : B ⥤ C) [P.LaxMonoidal] [P'.LaxMonoidal] [L.LaxMonoidal]
    {x y : A} (fx : P.obj x ⟶ P'.obj x) (fy : P.obj y ⟶ P'.obj y)
    (fxy : P.obj (x ⊗ y) ⟶ P'.obj (x ⊗ y))
    (h : μ P x y ≫ fxy = (fx ⊗ₘ fy) ≫ μ P' x y) :
    μ (P ⋙ L) x y ≫ L.map fxy = (L.map fx ⊗ₘ L.map fy) ≫ μ (P' ⋙ L) x y := by
  rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ, Category.assoc,
    ← L.map_comp, h, L.map_comp, ← Functor.LaxMonoidal.μ_natural_assoc]

private lemma localized_μ_nat_ext
    {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory C]
    (L : A ⥤ B) (W : MorphismProperty A) [L.IsLocalization W]
    (F F' : B ⥤ C) [F.LaxMonoidal] [F'.LaxMonoidal] (τ : F ⟶ F')
    (hImage : ∀ x y : A,
      μ F (L.obj x) (L.obj y) ≫ τ.app (L.obj x ⊗ L.obj y) =
        (τ.app (L.obj x) ⊗ₘ τ.app (L.obj y)) ≫ μ F' (L.obj x) (L.obj y)) :
    ∀ X Y : B, μ F X Y ≫ τ.app (X ⊗ Y) = (τ.app X ⊗ₘ τ.app Y) ≫ μ F' X Y := by
  have hRedLeft : ∀ (Y : B)
      (_ : ∀ x : A, μ F (L.obj x) Y ≫ τ.app (L.obj x ⊗ Y) =
        (τ.app (L.obj x) ⊗ₘ τ.app Y) ≫ μ F' (L.obj x) Y),
      ∀ X : B, μ F X Y ≫ τ.app (X ⊗ Y) = (τ.app X ⊗ₘ τ.app Y) ≫ μ F' X Y := by
    intro Y m X
    let α : F ⋙ tensorRight (F.obj Y) ⟶ tensorRight Y ⋙ F' :=
      { app := fun X => μ F X Y ≫ τ.app (X ⊗ Y)
        naturality := by
          intro X X' u
          change (F.map u ▷ F.obj Y) ≫ μ F X' Y ≫ τ.app (X' ⊗ Y) =
            (μ F X Y ≫ τ.app (X ⊗ Y)) ≫ F'.map (u ▷ Y)
          rw [Functor.LaxMonoidal.μ_natural_left_assoc, τ.naturality, Category.assoc] }
    let β : F ⋙ tensorRight (F.obj Y) ⟶ tensorRight Y ⋙ F' :=
      { app := fun X => (τ.app X ⊗ₘ τ.app Y) ≫ μ F' X Y
        naturality := by
          intro X X' u
          change (F.map u ▷ F.obj Y) ≫ (τ.app X' ⊗ₘ τ.app Y) ≫ μ F' X' Y =
            ((τ.app X ⊗ₘ τ.app Y) ≫ μ F' X Y) ≫ F'.map (u ▷ Y)
          have hT : (F.map u ▷ F.obj Y) ≫ (τ.app X' ⊗ₘ τ.app Y) =
              (τ.app X ⊗ₘ τ.app Y) ≫ (F'.map u ▷ F'.obj Y) := by
            rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom,
              tensorHom_comp_tensorHom, τ.naturality, Category.id_comp, Category.comp_id]
          rw [← Category.assoc, hT, Category.assoc, Functor.LaxMonoidal.μ_natural_left,
            Category.assoc] }
    exact NatTrans.congr_app (Localization.natTrans_ext L W (fun x => m x) : α = β) X
  have hRedRight : ∀ (X : B)
      (_ : ∀ y : A, μ F X (L.obj y) ≫ τ.app (X ⊗ L.obj y) =
        (τ.app X ⊗ₘ τ.app (L.obj y)) ≫ μ F' X (L.obj y)),
      ∀ Y : B, μ F X Y ≫ τ.app (X ⊗ Y) = (τ.app X ⊗ₘ τ.app Y) ≫ μ F' X Y := by
    intro X m Y
    let α : F ⋙ tensorLeft (F.obj X) ⟶ tensorLeft X ⋙ F' :=
      { app := fun Y => μ F X Y ≫ τ.app (X ⊗ Y)
        naturality := by
          intro Y Y' u
          change (F.obj X ◁ F.map u) ≫ μ F X Y' ≫ τ.app (X ⊗ Y') =
            (μ F X Y ≫ τ.app (X ⊗ Y)) ≫ F'.map (X ◁ u)
          rw [Functor.LaxMonoidal.μ_natural_right_assoc, τ.naturality, Category.assoc] }
    let β : F ⋙ tensorLeft (F.obj X) ⟶ tensorLeft X ⋙ F' :=
      { app := fun Y => (τ.app X ⊗ₘ τ.app Y) ≫ μ F' X Y
        naturality := by
          intro Y Y' u
          change (F.obj X ◁ F.map u) ≫ (τ.app X ⊗ₘ τ.app Y') ≫ μ F' X Y' =
            ((τ.app X ⊗ₘ τ.app Y) ≫ μ F' X Y) ≫ F'.map (X ◁ u)
          have hT : (F.obj X ◁ F.map u) ≫ (τ.app X ⊗ₘ τ.app Y') =
              (τ.app X ⊗ₘ τ.app Y) ≫ (F'.obj X ◁ F'.map u) := by
            rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom,
              tensorHom_comp_tensorHom, τ.naturality, Category.id_comp, Category.comp_id]
          rw [← Category.assoc, hT, Category.assoc, Functor.LaxMonoidal.μ_natural_right,
            Category.assoc] }
    exact NatTrans.congr_app (Localization.natTrans_ext L W (fun y => m y) : α = β) Y
  intro X Y
  exact hRedRight X (fun y => hRedLeft (L.obj y) (fun x => hImage x y) X) Y

private lemma μ_diagram_chase
    {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory C]
    {x y : A} {L : A ⥤ B} [L.OplaxMonoidal]
    {F F' : B ⥤ C} [F.LaxMonoidal] [F'.LaxMonoidal]
    {G G' : A ⥤ C} [G.LaxMonoidal] [G'.LaxMonoidal]
    (e : L ⋙ F ≅ G) (e' : L ⋙ F' ≅ G') (τ : F ⟶ F')
    (gx : G.obj x ⟶ G'.obj x) (gy : G.obj y ⟶ G'.obj y) (gxy : G.obj (x ⊗ y) ⟶ G'.obj (x ⊗ y))
    (hμF : μ F (L.obj x) (L.obj y) =
      (e.hom.app x ⊗ₘ e.hom.app y) ≫ μ G x y ≫ e.inv.app (x ⊗ y) ≫
        F.map (Functor.OplaxMonoidal.δ L x y))
    (hμF' : μ F' (L.obj x) (L.obj y) =
      (e'.hom.app x ⊗ₘ e'.hom.app y) ≫ μ G' x y ≫ e'.inv.app (x ⊗ y) ≫
        F'.map (Functor.OplaxMonoidal.δ L x y))
    (hG : μ G x y ≫ gxy = (gx ⊗ₘ gy) ≫ μ G' x y)
    (hx : τ.app (L.obj x) ≫ e'.hom.app x = e.hom.app x ≫ gx)
    (hy : τ.app (L.obj y) ≫ e'.hom.app y = e.hom.app y ≫ gy)
    (hxy : e.inv.app (x ⊗ y) ≫ τ.app (L.obj (x ⊗ y)) = gxy ≫ e'.inv.app (x ⊗ y)) :
    μ F (L.obj x) (L.obj y) ≫ τ.app (L.obj x ⊗ L.obj y) =
      (τ.app (L.obj x) ⊗ₘ τ.app (L.obj y)) ≫ μ F' (L.obj x) (L.obj y) := by
  have hnat : F.map (Functor.OplaxMonoidal.δ L x y) ≫ τ.app (L.obj x ⊗ L.obj y) =
      τ.app (L.obj (x ⊗ y)) ≫ F'.map (Functor.OplaxMonoidal.δ L x y) :=
    τ.naturality (Functor.OplaxMonoidal.δ L x y)
  rw [hμF, hμF', Category.assoc, Category.assoc, Category.assoc, hnat,
    ← Category.assoc (e.inv.app _), hxy, Category.assoc, ← Category.assoc (μ G x y), hG,
    Category.assoc, ← Category.assoc (e.hom.app x ⊗ₘ e.hom.app y), tensorHom_comp_tensorHom,
    ← hx, ← hy, ← tensorHom_comp_tensorHom, Category.assoc]

variable
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {f f' : RingedToposMorphism R S}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    [(modulePullback R S f).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(modulePullback R S f').Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R S f').mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]

set_option backward.isDefEq.respectTransparency false in
/-- The selected total derived pullback comparison for an invertible ring-compatible 2-morphism
preserves the monoidal tensor maps. -/
@[blueprint "total_pullback_two_morphism_tensor"]
theorem totalPullbackTwoMorphismComparison_tensor
    (a : RingedToposMorphism.Iso f f') :
    letI : (ringedToposTotalLeftPullback R S f).LaxMonoidal :=
      (pullback_symmetric_monoidal R S f).toLaxMonoidal
    letI : (ringedToposTotalLeftPullback R S f').LaxMonoidal :=
      (pullback_symmetric_monoidal R S f').toLaxMonoidal
    ∀ (X Y : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R))),
      μ (ringedToposTotalLeftPullback R S f) X Y ≫
          (totalPullbackTwoMorphismComparison a).hom.app (X ⊗ Y) =
        ((totalPullbackTwoMorphismComparison a).hom.app X ⊗ₘ
            (totalPullbackTwoMorphismComparison a).hom.app Y) ≫
          μ (ringedToposTotalLeftPullback R S f') X Y := by
  let AR := SheafOfModules.{w} (ringCatSheaf R)
  let AS := SheafOfModules.{w} (ringCatSheaf S)
  let PR : ObjectProperty (HomotopyCategory AR (ComplexShape.up ℤ)) :=
    fun X => CochainComplex.IsKFlat X.as ∧ ∀ n, Flat R (X.as.X n)
  let qR : CochainComplex AR ℤ ⥤ HomotopyCategory AR (ComplexShape.up ℤ) :=
    HomotopyCategory.quotient AR (ComplexShape.up ℤ)
  let PcR := PR.inverseImage qR
  let qpR : PcR.FullSubcategory ⥤ PR.FullSubcategory :=
    PR.lift (PcR.ι ⋙ qR) (fun X => X.property)
  let LhR := PR.ι ⋙ DerivedCategory.Qh
  let LR := qpR ⋙ LhR
  let WR := (HomologicalComplex.quasiIso AR (ComplexShape.up ℤ)).inverseImage PcR.ι
  let PS : ObjectProperty (HomotopyCategory AS (ComplexShape.up ℤ)) :=
    fun X => CochainComplex.IsKFlat X.as ∧ ∀ n, Flat S (X.as.X n)
  let qS : CochainComplex AS ℤ ⥤ HomotopyCategory AS (ComplexShape.up ℤ) :=
    HomotopyCategory.quotient AS (ComplexShape.up ℤ)
  let PcS := PS.inverseImage qS
  let qpS : PcS.FullSubcategory ⥤ PS.FullSubcategory :=
    PS.lift (PcS.ι ⋙ qS) (fun X => X.property)
  let LhS := PS.ι ⋙ DerivedCategory.Qh
  let LS := qpS ⋙ LhS
  let WS := (HomologicalComplex.quasiIso AS (ComplexShape.up ℤ)).inverseImage PcS.ι
  let _ : PcR.IsMonoidal := flat_kflat_monoidal_closure R
  let _ : WR.IsMonoidal := flat_kflat_quasi_isomorphisms_monoidal R
  let _ : LR.Monoidal :=
    inferInstanceAs (Localization.Monoidal.toMonoidalCategory LR WR (Iso.refl _)).Monoidal
  let _ : PcS.IsMonoidal := flat_kflat_monoidal_closure S
  let _ : WS.IsMonoidal := flat_kflat_quasi_isomorphisms_monoidal S
  let _ : LS.Monoidal :=
    inferInstanceAs (Localization.Monoidal.toMonoidalCategory LS WS (Iso.refl _)).Monoidal
  let F := ringedToposTotalLeftPullback R S f
  let F' := ringedToposTotalLeftPullback R S f'
  let P := flatKFlatCochainPullback R S f
  let P' := flatKFlatCochainPullback R S f'
  let _ : F.Monoidal :=
    Localization.Monoidal.functorMonoidalOfComp LR WR F (P ⋙ LS)
  let _ : F'.Monoidal :=
    Localization.Monoidal.functorMonoidalOfComp LR WR F' (P' ⋙ LS)
  let e := Localization.Lifting.iso LR WR (P ⋙ LS) F
  let e' := Localization.Lifting.iso LR WR (P' ⋙ LS) F'
  let τ : F ⟶ F' := (totalPullbackTwoMorphismComparison a).hom
  let fObj : ∀ x : PcR.FullSubcategory, P.obj x ⟶ P'.obj x := fun x =>
    ObjectProperty.homMk
      ((NatIso.mapHomologicalComplex (modulePullbackTwoIso a) (ComplexShape.up ℤ)).hom.app x.obj)
  have hCochainMu : ∀ x y : PcR.FullSubcategory,
      μ P x y ≫ fObj (x ⊗ y) = (fObj x ⊗ₘ fObj y) ≫ μ P' x y :=
    cochainPullbackTwoIso_μ a
  have he_τ : ∀ x : PcR.FullSubcategory,
      τ.app (LR.obj x) ≫ e'.hom.app x = e.hom.app x ≫ LS.map (fObj x) := by
    intro x
    have hspec := (totalPullbackTwoMorphismComparison_existsUnique a).choose_spec.1 x.obj
    rw [← totalPullbackTwoMorphismComparison_eq a] at hspec
    have hfactors :
        (((modulePullback R S f).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app x.obj) ≫
          qS.map (fObj x).hom = qS.map (fObj x).hom := by
      simp [Functor.mapHomotopyCategoryFactors]
    have hfactors' :
        DerivedCategory.Qh.map
            (((modulePullback R S f').mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app x.obj) =
          𝟙 _ := by
      simp [Functor.mapHomotopyCategoryFactors]
    change τ.app (LR.obj x) ≫ (totalLeftPullbackFlatKFlatComparison R S f').app x =
      (totalLeftPullbackFlatKFlatComparison R S f).app x ≫ DerivedCategory.Qh.map (qS.map (fObj x).hom)
    dsimp only [totalLeftPullbackFlatKFlatComparison]
    rw [Category.assoc, ← DerivedCategory.Qh.map_comp, hfactors, hfactors']
    erw [Category.comp_id]
    exact hspec
  have hinv_τ : ∀ x : PcR.FullSubcategory,
      e.inv.app x ≫ τ.app (LR.obj x) = LS.map (fObj x) ≫ e'.inv.app x := by
    intro x
    rw [← cancel_mono (e'.hom.app x), Category.assoc, Category.assoc,
      he_τ x, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp, Iso.inv_hom_id_app]
    exact (Category.comp_id _).symm
  have hImage : ∀ x y : PcR.FullSubcategory,
      μ F (LR.obj x) (LR.obj y) ≫ τ.app (LR.obj x ⊗ LR.obj y) =
        (τ.app (LR.obj x) ⊗ₘ τ.app (LR.obj y)) ≫ μ F' (LR.obj x) (LR.obj y) := fun x y =>
    μ_diagram_chase e e' τ (LS.map (fObj x)) (LS.map (fObj y)) (LS.map (fObj (x ⊗ y)))
      (Localization.Monoidal.functorMonoidalOfComp_μ LR WR F (P ⋙ LS) x y)
      (Localization.Monoidal.functorMonoidalOfComp_μ LR WR F' (P' ⋙ LS) x y)
      (comp_μ_of_obj_hom P P' LS (fObj x) (fObj y) (fObj (x ⊗ y)) (hCochainMu x y))
      (he_τ x) (he_τ y) (hinv_τ (x ⊗ y))
  exact localized_μ_nat_ext LR WR F F' τ hImage

end CategoryTheory.Sheaf
