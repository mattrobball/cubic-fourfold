module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child3_public.totalPullbackCompositionComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.localizationData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child3
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_mu_bilinear_fun.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_bilinear.api.app_tmul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4_mu.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4_mu_app.api

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512

universe w

namespace CategoryTheory.Sheaf

section DirectImageCompMu

set_option backward.isDefEq.respectTransparency false

private lemma adj_unit_comp_map_homEquiv_symm
    {C D : Type*} [Category* C] [Category* D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) {X : C} {Y : D} (p : X ⟶ R.obj Y) :
    adj.unit.app X ≫ R.map ((adj.homEquiv X Y).symm p) = p := by
  change adj.homEquiv X Y ((adj.homEquiv X Y).symm p) = p
  exact Equiv.apply_symm_apply _ _

private lemma bilinearSheafMap_comp_directImageMu
    {D B : Type w} [Category.{w} D] [Category.{w} B]
    {K : GrothendieckTopology D} {H : GrothendieckTopology B}
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {S : Sheaf K CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
    (g : RingedToposMorphism S T)
    (M N : SheafOfModules.{w} (ringCatSheaf T)) :
    let _ := SemiCartesianMonoidalCategory.toMonoidalCategory (C := Sheaf K (Type w))
    let _ := SemiCartesianMonoidalCategory.toMonoidalCategory (C := Sheaf H (Type w))
    let _ : Limits.PreservesLimitsOfSize.{0, 0} g.geometric.R :=
      g.geometric.adj.rightAdjoint_preservesLimits
    let _ : Limits.PreservesFiniteProducts g.geometric.R := inferInstance
    let _ : g.geometric.R.Monoidal := Functor.Monoidal.ofChosenFiniteProducts g.geometric.R
    let XM := (SheafOfModules.toSheaf (ringCatSheaf T) ⋙
      sheafCompose H (forget AddCommGrpCat.{w})).obj M
    let XN := (SheafOfModules.toSheaf (ringCatSheaf T) ⋙
      sheafCompose H (forget AddCommGrpCat.{w})).obj N
    moduleTensorBilinearSheafMap S ((moduleDirectImage g).obj M) ((moduleDirectImage g).obj N) ≫
        (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
          sheafCompose K (forget AddCommGrpCat.{w})).map (moduleDirectImageLaxMonoidalMu g M N) =
      μ g.geometric.R XM XN ≫ g.geometric.R.map (moduleTensorBilinearSheafMap T M N) := by
  let _ := SemiCartesianMonoidalCategory.toMonoidalCategory (C := Sheaf K (Type w))
  let _ := SemiCartesianMonoidalCategory.toMonoidalCategory (C := Sheaf H (Type w))
  let _ : Limits.PreservesLimitsOfSize.{0, 0} g.geometric.R :=
    g.geometric.adj.rightAdjoint_preservesLimits
  let _ : Limits.PreservesFiniteProducts g.geometric.R := inferInstance
  let _ : g.geometric.R.Monoidal := Functor.Monoidal.ofChosenFiniteProducts g.geometric.R
  intro XM XN
  apply InducedCategory.hom_ext
  apply NatTrans.ext
  funext U
  ext ⟨m', n'⟩
  change (((moduleDirectImageLaxMonoidalMu g M N).val.app U).hom)
      ((moduleTensorBilinearSheafMap S ((moduleDirectImage g).obj M)
          ((moduleDirectImage g).obj N)).hom.app U (m', n')) = _
  rw [moduleTensorBilinearSheafMap_app_tmul S ((moduleDirectImage g).obj M)
    ((moduleDirectImage g).obj N) U m' n']
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf S).obj)
  let p : ((moduleDirectImage g).obj M).val ⊗ ((moduleDirectImage g).obj N).val ⟶
      (SheafOfModules.forget (ringCatSheaf S) ⋙
        PresheafOfModules.restrictScalars (𝟙 (ringCatSheaf S).obj)).obj
        ((moduleDirectImage g).obj (M ⊗ N)) :=
    { app V := moduleDirectImageLaxMonoidalMuPresheafApp g M N V
      naturality {_ _} q := private moduleDirectImageLaxMonoidalMuPresheafNaturality g M N q }
  have hMu :
      (((moduleDirectImageLaxMonoidalMu g M N).val.app U).hom)
        ((((((moduleDirectImage g).obj M).tensorUnderlyingIso
              ((moduleDirectImage g).obj N)).inv.val.app U).hom)
          ((adj.unit.app (((moduleDirectImage g).obj M).val ⊗ ((moduleDirectImage g).obj N).val)).app U
            (m' ⊗ₜ[S.obj.obj U] n'))) =
      ((p.app U).hom) (m' ⊗ₜ[S.obj.obj U] n') := by
    have hcomp :
        (((moduleDirectImage g).obj M).tensorUnderlyingIso ((moduleDirectImage g).obj N)).inv ≫
            moduleDirectImageLaxMonoidalMu g M N =
          (adj.homEquiv _ _).symm p := by
      simp only [moduleDirectImageLaxMonoidalMu, Iso.inv_hom_id_assoc]
      rfl
    have hval := congrArg (fun u => (u.val.app U).hom
        ((adj.unit.app (((moduleDirectImage g).obj M).val ⊗ ((moduleDirectImage g).obj N).val)).app U
          (m' ⊗ₜ[S.obj.obj U] n'))) hcomp
    have hunit := congrArg (fun u => (u.app U).hom (m' ⊗ₜ[S.obj.obj U] n'))
      (adj_unit_comp_map_homEquiv_symm adj p)
    exact hval.trans hunit
  have hLift :
      ((p.app U).hom) (m' ⊗ₜ[S.obj.obj U] n') =
        moduleDirectImageLaxMonoidalMuBilinearFun g M N U m' n' := rfl
  rw [hMu, hLift, moduleDirectImageLaxMonoidalMuBilinearFun_eq g M N U m' n']
  rfl

private lemma geometricComp_muBilinearFun_eq
    {C D B : Type w} [Category.{w} C] [Category.{w} D] [Category.{w} B]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
    (f : RingedToposMorphism R S) (g : RingedToposMorphism S T)
    (M N : SheafOfModules.{w} (ringCatSheaf T)) (V : Cᵒᵖ)
    (m : ((moduleDirectImage f).obj ((moduleDirectImage g).obj M)).val.obj V)
    (n : ((moduleDirectImage f).obj ((moduleDirectImage g).obj N)).val.obj V) :
    ((((moduleDirectImage f).map (moduleDirectImageLaxMonoidalMu g M N)).val.app V).hom)
        (moduleDirectImageLaxMonoidalMuBilinearFun f
          ((moduleDirectImage g).obj M) ((moduleDirectImage g).obj N) V m n) =
      moduleDirectImageLaxMonoidalMuBilinearFun (RingedToposMorphism.comp f g) M N V m n := by
  let _ := SemiCartesianMonoidalCategory.toMonoidalCategory (C := Sheaf J (Type w))
  let _ := SemiCartesianMonoidalCategory.toMonoidalCategory (C := Sheaf K (Type w))
  let _ := SemiCartesianMonoidalCategory.toMonoidalCategory (C := Sheaf H (Type w))
  let _ : Limits.PreservesLimitsOfSize.{0, 0} f.geometric.R :=
    f.geometric.adj.rightAdjoint_preservesLimits
  let _ : Limits.PreservesLimitsOfSize.{0, 0} g.geometric.R :=
    g.geometric.adj.rightAdjoint_preservesLimits
  let _ : Limits.PreservesLimitsOfSize.{0, 0} (GeometricMorphism.comp f.geometric g.geometric).R :=
    (GeometricMorphism.comp f.geometric g.geometric).adj.rightAdjoint_preservesLimits
  let _ : Limits.PreservesFiniteProducts f.geometric.R := inferInstance
  let _ : Limits.PreservesFiniteProducts g.geometric.R := inferInstance
  let _ : Limits.PreservesFiniteProducts (GeometricMorphism.comp f.geometric g.geometric).R :=
    inferInstance
  let _ : f.geometric.R.Monoidal := Functor.Monoidal.ofChosenFiniteProducts f.geometric.R
  let _ : g.geometric.R.Monoidal := Functor.Monoidal.ofChosenFiniteProducts g.geometric.R
  let _ : (GeometricMorphism.comp f.geometric g.geometric).R.Monoidal :=
    Functor.Monoidal.ofChosenFiniteProducts (GeometricMorphism.comp f.geometric g.geometric).R
  let XM := (SheafOfModules.toSheaf (ringCatSheaf T) ⋙
    sheafCompose H (forget AddCommGrpCat.{w})).obj M
  let XN := (SheafOfModules.toSheaf (ringCatSheaf T) ⋙
    sheafCompose H (forget AddCommGrpCat.{w})).obj N
  have hMuComp :
      μ (GeometricMorphism.comp f.geometric g.geometric).R XM XN =
        μ f.geometric.R (g.geometric.R.obj XM) (g.geometric.R.obj XN) ≫
          f.geometric.R.map (μ g.geometric.R XM XN) := by
    have hδ :
        Functor.OplaxMonoidal.δ (GeometricMorphism.comp f.geometric g.geometric).R XM XN =
          f.geometric.R.map (Functor.OplaxMonoidal.δ g.geometric.R XM XN) ≫
            Functor.OplaxMonoidal.δ f.geometric.R (g.geometric.R.obj XM) (g.geometric.R.obj XN) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Functor.OplaxMonoidal.δ_fst]
        change f.geometric.R.map (g.geometric.R.map (CartesianMonoidalCategory.fst XM XN)) =
          (f.geometric.R.map (Functor.OplaxMonoidal.δ g.geometric.R XM XN) ≫
            Functor.OplaxMonoidal.δ f.geometric.R (g.geometric.R.obj XM) (g.geometric.R.obj XN)) ≫
            CartesianMonoidalCategory.fst _ _
        rw [Category.assoc, Functor.OplaxMonoidal.δ_fst, ← f.geometric.R.map_comp,
          Functor.OplaxMonoidal.δ_fst]
      · rw [Functor.OplaxMonoidal.δ_snd]
        change f.geometric.R.map (g.geometric.R.map (CartesianMonoidalCategory.snd XM XN)) =
          (f.geometric.R.map (Functor.OplaxMonoidal.δ g.geometric.R XM XN) ≫
            Functor.OplaxMonoidal.δ f.geometric.R (g.geometric.R.obj XM) (g.geometric.R.obj XN)) ≫
            CartesianMonoidalCategory.snd _ _
        rw [Category.assoc, Functor.OplaxMonoidal.δ_snd, ← f.geometric.R.map_comp,
          Functor.OplaxMonoidal.δ_snd]
    rw [← cancel_epi (Functor.OplaxMonoidal.δ
      (GeometricMorphism.comp f.geometric g.geometric).R XM XN),
      Functor.Monoidal.δ_μ, hδ, Category.assoc, Functor.Monoidal.δ_μ_assoc,
      ← f.geometric.R.map_comp, Functor.Monoidal.δ_μ, f.geometric.R.map_id]
    rfl
  have hMap :
      μ f.geometric.R (g.geometric.R.obj XM) (g.geometric.R.obj XN) ≫
          f.geometric.R.map (moduleTensorBilinearSheafMap S
            ((moduleDirectImage g).obj M) ((moduleDirectImage g).obj N)) ≫
          f.geometric.R.map ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
            sheafCompose K (forget AddCommGrpCat.{w})).map (moduleDirectImageLaxMonoidalMu g M N)) =
        μ (GeometricMorphism.comp f.geometric g.geometric).R XM XN ≫
          (GeometricMorphism.comp f.geometric g.geometric).R.map
            (moduleTensorBilinearSheafMap T M N) := by
    rw [← f.geometric.R.map_comp, bilinearSheafMap_comp_directImageMu g M N,
      f.geometric.R.map_comp, ← Category.assoc, ← hMuComp]
    rfl
  rw [moduleDirectImageLaxMonoidalMuBilinearFun_eq f
    ((moduleDirectImage g).obj M) ((moduleDirectImage g).obj N) V m n,
    moduleDirectImageLaxMonoidalMuBilinearFun_eq (RingedToposMorphism.comp f g) M N V m n]
  exact ConcreteCategory.congr_hom (CC := fun X => X)
    (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hMap) V) (m, n)

private lemma moduleDirectImageCompIso_hom_app_apply
    {C D B : Type w} [Category.{w} C] [Category.{w} D] [Category.{w} B]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
    (f : RingedToposMorphism R S) (g : RingedToposMorphism S T)
    (P : SheafOfModules.{w} (ringCatSheaf T)) (V : Cᵒᵖ)
    (x : ((moduleDirectImage f).obj ((moduleDirectImage g).obj P)).val.obj V) :
    (((moduleDirectImageCompIso f g).hom.app P).val.app V).hom x = x := rfl

attribute [local irreducible] moduleDirectImageCompIso

private lemma directImageComp_μ_of_bilin
    {C D B : Type w} [Category.{w} C] [Category.{w} D] [Category.{w} B]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
    (f : RingedToposMorphism R S) (g : RingedToposMorphism S T)
    (fg : RingedToposMorphism R T)
    (M N : SheafOfModules.{w} (ringCatSheaf T))
    (eM : (moduleDirectImage f).obj ((moduleDirectImage g).obj M) ⟶ (moduleDirectImage fg).obj M)
    (eN : (moduleDirectImage f).obj ((moduleDirectImage g).obj N) ⟶ (moduleDirectImage fg).obj N)
    (eMN : (moduleDirectImage f).obj ((moduleDirectImage g).obj (M ⊗ N)) ⟶
      (moduleDirectImage fg).obj (M ⊗ N))
    (hBilin : ∀ (V : Cᵒᵖ) m n,
      (eMN.val.app V).hom
          ((((moduleDirectImage f).map (moduleDirectImageLaxMonoidalMu g M N)).val.app V).hom
            (moduleDirectImageLaxMonoidalMuBilinearFun f
              ((moduleDirectImage g).obj M) ((moduleDirectImage g).obj N) V m n)) =
        moduleDirectImageLaxMonoidalMuBilinearFun fg M N V
          ((eM.val.app V).hom m) ((eN.val.app V).hom n)) :
    moduleDirectImageLaxMonoidalMu f ((moduleDirectImage g).obj M) ((moduleDirectImage g).obj N) ≫
        (moduleDirectImage f).map (moduleDirectImageLaxMonoidalMu g M N) ≫ eMN =
      (eM ⊗ₘ eN) ≫ moduleDirectImageLaxMonoidalMu fg M N := by
  let ψ : (moduleDirectImage f).obj ((moduleDirectImage g).obj M ⊗ (moduleDirectImage g).obj N) ⟶
      (moduleDirectImage fg).obj (M ⊗ N) :=
    (moduleDirectImage f).map (moduleDirectImageLaxMonoidalMu g M N) ≫ eMN
  change moduleDirectImageLaxMonoidalMu f
      ((moduleDirectImage g).obj M) ((moduleDirectImage g).obj N) ≫ ψ =
    (eM ⊗ₘ eN) ≫ moduleDirectImageLaxMonoidalMu fg M N
  simp only [moduleDirectImageLaxMonoidalMu]
  rw [_root_.SheafOfModules.tensorUnderlyingIso_naturality_assoc eM eN, Category.assoc]
  rw [cancel_epi (((moduleDirectImage f).obj ((moduleDirectImage g).obj M)).tensorUnderlyingIso
    ((moduleDirectImage f).obj ((moduleDirectImage g).obj N))).hom]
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
  have hRightApp {P Q : SheafOfModules.{w} (ringCatSheaf R)} (u : P ⟶ Q) (x : P.val.obj V) :
      (((SheafOfModules.forget (ringCatSheaf R) ⋙
          PresheafOfModules.restrictScalars (𝟙 (ringCatSheaf R).obj)).map u).app V).hom x =
        (u.val.app V).hom x := rfl
  have hLiftF :
      (TensorProduct.lift (moduleDirectImageLaxMonoidalMuBilinear f
          ((moduleDirectImage g).obj M) ((moduleDirectImage g).obj N) V))
          (m ⊗ₜ[↑(R.obj.obj V)] n) =
        moduleDirectImageLaxMonoidalMuBilinearFun f
          ((moduleDirectImage g).obj M) ((moduleDirectImage g).obj N) V m n := rfl
  have hLiftFG (m' : ((moduleDirectImage fg).obj M).val.obj V)
      (n' : ((moduleDirectImage fg).obj N).val.obj V) :
      (TensorProduct.lift (moduleDirectImageLaxMonoidalMuBilinear fg M N V))
          (m' ⊗ₜ[↑(R.obj.obj V)] n') =
        moduleDirectImageLaxMonoidalMuBilinearFun fg M N V m' n' := rfl
  have hT :
      (ModuleCat.Hom.hom
          (PresheafOfModules.Hom.app' eM.val V ⊗ₘ PresheafOfModules.Hom.app' eN.val V))
        (m ⊗ₜ[↑(R.obj.obj V)] n) =
      (ModuleCat.Hom.hom (eM.val.app V) m) ⊗ₜ[↑(R.obj.obj V)]
        (ModuleCat.Hom.hom (eN.val.app V) n) := rfl
  simp only [hApp, moduleDirectImageLaxMonoidalMuPresheafApp, ModuleCat.hom_comp,
    ModuleCat.hom_ofHom, LinearMap.comp_apply]
  erw [hLiftF, hRightApp, hT, hLiftFG]
  exact hBilin V m n

/-- Module direct image along a composite of ringed-topos morphisms is compatible with the
lax tensor maps under the direct-image composition comparison. -/
@[blueprint "module_direct_image_comp_iso_mu"]
theorem moduleDirectImageCompIso_μ
    {C D B : Type w} [Category.{w} C] [Category.{w} D] [Category.{w} B]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
    (f : RingedToposMorphism R S) (g : RingedToposMorphism S T)
    (M N : SheafOfModules.{w} (ringCatSheaf T)) :
    (moduleDirectImageLaxMonoidal R S f).μ ((moduleDirectImage g).obj M) ((moduleDirectImage g).obj N) ≫
        (moduleDirectImage f).map ((moduleDirectImageLaxMonoidal S T g).μ M N) ≫
        (moduleDirectImageCompIso f g).hom.app (M ⊗ N) =
      ((moduleDirectImageCompIso f g).hom.app M ⊗ₘ (moduleDirectImageCompIso f g).hom.app N) ≫
        (moduleDirectImageLaxMonoidal R T (RingedToposMorphism.comp f g)).μ M N := by
  refine directImageComp_μ_of_bilin f g (RingedToposMorphism.comp f g) M N
    ((moduleDirectImageCompIso f g).hom.app M)
    ((moduleDirectImageCompIso f g).hom.app N)
    ((moduleDirectImageCompIso f g).hom.app (M ⊗ N)) ?_
  intro V m n
  have hM := moduleDirectImageCompIso_hom_app_apply f g M V m
  have hN := moduleDirectImageCompIso_hom_app_apply f g N V n
  have hMN := moduleDirectImageCompIso_hom_app_apply f g (M ⊗ N) V
    ((((moduleDirectImage f).map (moduleDirectImageLaxMonoidalMu g M N)).val.app V).hom
      (moduleDirectImageLaxMonoidalMuBilinearFun f
        ((moduleDirectImage g).obj M) ((moduleDirectImage g).obj N) V m n))
  erw [hMN, hM, hN]
  exact geometricComp_muBilinearFun_eq f g M N V m n

end DirectImageCompMu

attribute [local irreducible] moduleDirectImageCompIso modulePullback moduleDirectImage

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

private lemma comp_leftAdjointOplaxMonoidal_δ
    {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory C]
    {F : A ⥤ B} {RF : B ⥤ A} (adjF : F ⊣ RF)
    {G : B ⥤ C} {RG : C ⥤ B} (adjG : G ⊣ RG)
    [RF.LaxMonoidal] [RG.LaxMonoidal] [F.Monoidal] [G.Monoidal]
    (hδF : ∀ X Y, Functor.OplaxMonoidal.δ F X Y =
      @Functor.OplaxMonoidal.δ _ _ _ _ _ _ F adjF.leftAdjointOplaxMonoidal X Y)
    (hδG : ∀ X Y, Functor.OplaxMonoidal.δ G X Y =
      @Functor.OplaxMonoidal.δ _ _ _ _ _ _ G adjG.leftAdjointOplaxMonoidal X Y)
    (X Y : A) :
    Functor.OplaxMonoidal.δ (F ⋙ G) X Y =
      @Functor.OplaxMonoidal.δ _ _ _ _ _ _ (F ⋙ G) (adjF.comp adjG).leftAdjointOplaxMonoidal X Y := by
  apply ((adjF.comp adjG).homEquiv (X ⊗ Y) ((F ⋙ G).obj X ⊗ (F ⋙ G).obj Y)).injective
  rw [Adjunction.leftAdjointOplaxMonoidal_δ, Equiv.apply_symm_apply,
    Functor.OplaxMonoidal.comp_δ, Adjunction.comp_homEquiv, Equiv.trans_apply,
    adjG.homEquiv_naturality_left, adjF.homEquiv_naturality_right,
    hδF X Y, hδG (F.obj X) (F.obj Y),
    Adjunction.leftAdjointOplaxMonoidal_δ, Adjunction.leftAdjointOplaxMonoidal_δ]
  dsimp only [Functor.comp_obj]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  simp only [Adjunction.comp_unit_app, Functor.LaxMonoidal.comp_μ, RF.map_comp, Category.assoc]
  rw [← Functor.LaxMonoidal.μ_natural_assoc, ← Category.assoc, tensorHom_comp_tensorHom]

private lemma leftAdjointCompIso_symm_μ_of_right_μ
    {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory C]
    {F : A ⥤ B} {RF : B ⥤ A} (adjF : F ⊣ RF)
    {G : B ⥤ C} {RG : C ⥤ B} (adjG : G ⊣ RG)
    {FG : A ⥤ C} {RFG : C ⥤ A} (adjFG : FG ⊣ RFG)
    [RF.LaxMonoidal] [RG.LaxMonoidal] [RFG.LaxMonoidal]
    [F.Monoidal] [G.Monoidal] [FG.Monoidal]
    (hδF : ∀ X Y, Functor.OplaxMonoidal.δ F X Y =
      @Functor.OplaxMonoidal.δ _ _ _ _ _ _ F adjF.leftAdjointOplaxMonoidal X Y)
    (hδG : ∀ X Y, Functor.OplaxMonoidal.δ G X Y =
      @Functor.OplaxMonoidal.δ _ _ _ _ _ _ G adjG.leftAdjointOplaxMonoidal X Y)
    (hδFG : ∀ X Y, Functor.OplaxMonoidal.δ FG X Y =
      @Functor.OplaxMonoidal.δ _ _ _ _ _ _ FG adjFG.leftAdjointOplaxMonoidal X Y)
    (e : RG ⋙ RF ≅ RFG)
    (hμ : ∀ X Y, μ RF (RG.obj X) (RG.obj Y) ≫ RF.map (μ RG X Y) ≫ e.hom.app (X ⊗ Y) =
      (e.hom.app X ⊗ₘ e.hom.app Y) ≫ μ RFG X Y)
    (X Y : A) :
    μ FG X Y ≫ (Adjunction.leftAdjointCompIso adjF adjG adjFG e).symm.hom.app (X ⊗ Y) =
      ((Adjunction.leftAdjointCompIso adjF adjG adjFG e).symm.hom.app X ⊗ₘ
        (Adjunction.leftAdjointCompIso adjF adjG adjFG e).symm.hom.app Y) ≫
        μ G (F.obj X) (F.obj Y) ≫ G.map (μ F X Y) := by
  have hμ' : ∀ X Y, μ (RG ⋙ RF) X Y ≫ e.hom.app (X ⊗ Y) =
      (e.hom.app X ⊗ₘ e.hom.app Y) ≫ μ RFG X Y := fun X Y => by
    rw [Functor.LaxMonoidal.comp_μ, Category.assoc, hμ X Y]
  let adj' := adjF.comp adjG
  let α : FG ⟶ F ⋙ G := (Adjunction.leftAdjointCompIso adjF adjG adjFG e).inv
  have hconj : conjugateEquiv adj' adjFG α = e.hom :=
    Adjunction.conjugateEquiv_leftAdjointCompIso_inv adjF adjG adjFG e
  have hZ : ∀ Z : A, adjFG.unit.app Z ≫ RFG.map (α.app Z) =
      adj'.unit.app Z ≫ e.hom.app ((F ⋙ G).obj Z) := by
    intro Z
    have h1 := homEquiv_comp_of_conjugate adjFG adj' α Z ((F ⋙ G).obj Z) (𝟙 ((F ⋙ G).obj Z))
    simp only [Category.comp_id, hconj, Adjunction.homEquiv_unit, Functor.map_id] at h1
    erw [Category.comp_id] at h1
    exact h1
  have hδ' : ∀ P Q, Functor.OplaxMonoidal.δ (F ⋙ G) P Q =
      @Functor.OplaxMonoidal.δ _ _ _ _ _ _ (F ⋙ G) adj'.leftAdjointOplaxMonoidal P Q :=
    comp_leftAdjointOplaxMonoidal_δ adjF adjG hδF hδG
  have hδ_eq : α.app (X ⊗ Y) ≫ Functor.OplaxMonoidal.δ (F ⋙ G) X Y =
      Functor.OplaxMonoidal.δ FG X Y ≫ (α.app X ⊗ₘ α.app Y) := by
    apply (adjFG.homEquiv (X ⊗ Y) ((F ⋙ G).obj X ⊗ (F ⋙ G).obj Y)).injective
    rw [homEquiv_comp_of_conjugate adjFG adj', hconj, adjFG.homEquiv_naturality_right,
      hδFG X Y, hδ' X Y, Adjunction.leftAdjointOplaxMonoidal_δ,
      Adjunction.leftAdjointOplaxMonoidal_δ, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      Category.assoc, hμ' ((F ⋙ G).obj X) ((F ⋙ G).obj Y), ← Category.assoc,
      tensorHom_comp_tensorHom, Category.assoc, ← Functor.LaxMonoidal.μ_natural,
      ← Category.assoc, tensorHom_comp_tensorHom, hZ X, hZ Y]
  have h1 := congrArg (fun u => μ FG X Y ≫ u ≫ μ (F ⋙ G) X Y) hδ_eq
  rw [Category.assoc, Category.assoc, Functor.Monoidal.δ_μ, Category.comp_id,
    ← Category.assoc (μ FG X Y), Functor.Monoidal.μ_δ, Category.id_comp,
    Functor.LaxMonoidal.comp_μ] at h1
  exact h1

private lemma pullbackCompIso_μ
    {C D B : Type w} [Category.{w} C] [Category.{w} D] [Category.{w} B]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
    (f : RingedToposMorphism R S) (g : RingedToposMorphism S T)
    (M N : SheafOfModules.{w} (ringCatSheaf R)) :
    (modulePullbackMonoidal R T (RingedToposMorphism.comp f g)).μ M N ≫
        (modulePullbackCompIso f g).hom.app (M ⊗ N) =
      ((modulePullbackCompIso f g).hom.app M ⊗ₘ (modulePullbackCompIso f g).hom.app N) ≫
        (modulePullbackMonoidal S T g).μ ((modulePullback R S f).obj M) ((modulePullback R S f).obj N) ≫
        (modulePullback S T g).map ((modulePullbackMonoidal R S f).μ M N) := by
  rw [modulePullbackCompIso_def]
  exact @leftAdjointCompIso_symm_μ_of_right_μ _ _ _ _ _ _ _ _ _ _ _
    (modulePullbackDirectImageAdjunction R S f)
    _ _ (modulePullbackDirectImageAdjunction S T g)
    _ _ (modulePullbackDirectImageAdjunction R T (RingedToposMorphism.comp f g))
    (moduleDirectImageLaxMonoidal R S f)
    (moduleDirectImageLaxMonoidal S T g)
    (moduleDirectImageLaxMonoidal R T (RingedToposMorphism.comp f g))
    (modulePullbackMonoidal R S f)
    (modulePullbackMonoidal S T g)
    (modulePullbackMonoidal R T (RingedToposMorphism.comp f g))
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (moduleDirectImageCompIso f g) (moduleDirectImageCompIso_μ f g) M N

set_option backward.isDefEq.respectTransparency false in
private lemma cochainPullbackCompIso_μ
    {C D B : Type w} [Category.{w} C] [Category.{w} D] [Category.{w} B]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
    (f : RingedToposMorphism R S) (g : RingedToposMorphism S T)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
    [(modulePullback R S f).Additive]
    [(modulePullback S T g).Additive]
    [(modulePullback R T (RingedToposMorphism.comp f g)).Additive] :
    let fg := RingedToposMorphism.comp f g
    let PcR := (HodgeAtoms.SchemeFlatCochain.sourceData R).flatKFlat
    let PcS := (HodgeAtoms.SchemeFlatCochain.sourceData S).flatKFlat
    let PcT := (HodgeAtoms.SchemeFlatCochain.sourceData T).flatKFlat
    letI : PcR.IsMonoidal := flat_kflat_monoidal_closure R
    letI : PcS.IsMonoidal := flat_kflat_monoidal_closure S
    letI : PcT.IsMonoidal := flat_kflat_monoidal_closure T
    let PF := flatKFlatCochainPullback R S f
    let PG := flatKFlatCochainPullback S T g
    let PFG := flatKFlatCochainPullback R T fg
    letI : PF.Monoidal := flatKFlatCochainPullbackMonoidal R S f
    letI : PG.Monoidal := flatKFlatCochainPullbackMonoidal S T g
    letI : PFG.Monoidal := flatKFlatCochainPullbackMonoidal R T fg
    let fObj : ∀ x : PcR.FullSubcategory, PFG.obj x ⟶ (PF ⋙ PG).obj x := fun x =>
      ObjectProperty.homMk
        ((Functor.mapHomologicalComplexCompIso (modulePullbackCompIso f g).symm
          (ComplexShape.up ℤ)).inv.app x.obj)
    ∀ x y : PcR.FullSubcategory,
      μ PFG x y ≫ fObj (x ⊗ y) = (fObj x ⊗ₘ fObj y) ≫ μ (PF ⋙ PG) x y := by
  intro fg PcR PcS PcT PF PG PFG fObj x y
  let _ : PcR.IsMonoidal := flat_kflat_monoidal_closure R
  let _ : PcS.IsMonoidal := flat_kflat_monoidal_closure S
  let _ : PcT.IsMonoidal := flat_kflat_monoidal_closure T
  let _ : PF.Monoidal := flatKFlatCochainPullbackMonoidal R S f
  let _ : PG.Monoidal := flatKFlatCochainPullbackMonoidal S T g
  let _ : PFG.Monoidal := flatKFlatCochainPullbackMonoidal R T fg
  apply InducedCategory.hom_ext
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q hpq
  rw [Functor.LaxMonoidal.comp_μ]
  simp only [ObjectProperty.FullSubcategory.comp_hom, HomologicalComplex.comp_f]
  change HomologicalComplex.ιTensorObj ((PFG.obj x).obj) ((PFG.obj y).obj) p q n hpq ≫
      ((flatKFlatCochainPullbackMu R T fg x y).hom.f n ≫ (fObj (x ⊗ y)).hom.f n) =
    HomologicalComplex.ιTensorObj ((PFG.obj x).obj) ((PFG.obj y).obj) p q n hpq ≫
      (((fObj x ⊗ₘ fObj y).hom).f n ≫
        (flatKFlatCochainPullbackMu S T g (PF.obj x) (PF.obj y)).hom.f n ≫
        (modulePullback S T g).map ((flatKFlatCochainPullbackMu R S f x y).hom.f n))
  erw [flatKFlatCochainPullbackMu_eq R T fg x y,
    flatKFlatCochainPullbackMu_eq S T g (PF.obj x) (PF.obj y),
    flatKFlatCochainPullbackMu_eq R S f x y]
  dsimp only [ObjectProperty.homMk_hom]
  have hLHS :
      HomologicalComplex.ιTensorObj ((PFG.obj x).obj) ((PFG.obj y).obj) p q n hpq ≫
        (flatKFlatCochainPullbackMuApp R T fg x y n ≫ (fObj (x ⊗ y)).hom.f n) =
      (((modulePullbackCompIso f g).hom.app (x.obj.X p) ⊗ₘ
          (modulePullbackCompIso f g).hom.app (y.obj.X q)) ≫
        (modulePullbackMonoidal S T g).μ ((modulePullback R S f).obj (x.obj.X p))
          ((modulePullback R S f).obj (y.obj.X q)) ≫
        (modulePullback S T g).map ((modulePullbackMonoidal R S f).μ (x.obj.X p) (y.obj.X q))) ≫
        (modulePullback S T g).map
          ((modulePullback R S f).map (HomologicalComplex.ιTensorObj x.obj y.obj p q n hpq)) := by
    simp only [flatKFlatCochainPullbackMuApp_eq]
    erw [HomologicalComplex.ι_mapBifunctorDesc_assoc]
    rw [Category.assoc]
    have hf : (fObj (x ⊗ y)).hom.f n = (modulePullbackCompIso f g).hom.app ((x ⊗ y).obj.X n) := by
      simp [fObj]
    rw [hf]
    erw [(modulePullbackCompIso f g).hom.naturality]
    rw [← Category.assoc, pullbackCompIso_μ f g (x.obj.X p) (y.obj.X q)]
    rfl
  have hRHS :
      HomologicalComplex.ιTensorObj ((PFG.obj x).obj) ((PFG.obj y).obj) p q n hpq ≫
        (((fObj x ⊗ₘ fObj y).hom).f n ≫
          flatKFlatCochainPullbackMuApp S T g (PF.obj x) (PF.obj y) n ≫
          (modulePullback S T g).map (flatKFlatCochainPullbackMuApp R S f x y n)) =
      (((modulePullbackCompIso f g).hom.app (x.obj.X p) ⊗ₘ
          (modulePullbackCompIso f g).hom.app (y.obj.X q)) ≫
        (modulePullbackMonoidal S T g).μ ((modulePullback R S f).obj (x.obj.X p))
          ((modulePullback R S f).obj (y.obj.X q)) ≫
        (modulePullback S T g).map ((modulePullbackMonoidal R S f).μ (x.obj.X p) (y.obj.X q))) ≫
        (modulePullback S T g).map
          ((modulePullback R S f).map (HomologicalComplex.ιTensorObj x.obj y.obj p q n hpq)) := by
    have htx : (fObj x).hom.f p = (modulePullbackCompIso f g).hom.app (x.obj.X p) := by simp [fObj]
    have hty : (fObj y).hom.f q = (modulePullbackCompIso f g).hom.app (y.obj.X q) := by simp [fObj]
    erw [HomologicalComplex.ι_mapBifunctorMap_assoc]
    rw [htx, hty]
    simp only [flatKFlatCochainPullbackMuApp_eq]
    erw [HomologicalComplex.ι_mapBifunctorDesc_assoc]
    rw [Category.assoc, Category.assoc, ← (modulePullback S T g).map_comp]
    rw [show (PF.obj x).obj.ιTensorObj (PF.obj y).obj p q n hpq ≫
        HomologicalComplex.mapBifunctorDesc (fun p q h =>
          (modulePullbackMonoidal R S f).μ (x.obj.X p) (y.obj.X q) ≫
            (modulePullback R S f).map (x.obj.ιTensorObj y.obj p q n h)) =
        (modulePullbackMonoidal R S f).μ (x.obj.X p) (y.obj.X q) ≫
          (modulePullback R S f).map (x.obj.ιTensorObj y.obj p q n hpq) from
      HomologicalComplex.ι_mapBifunctorDesc _ _ _ _]
    rw [(modulePullback S T g).map_comp, ← Category.assoc, Category.assoc, Category.assoc]
    rfl
  exact hLHS.trans hRHS.symm

set_option backward.isDefEq.respectTransparency false in
private lemma totalLeftPullback_μ_eq
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (g : RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    [(modulePullback R S g).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R S g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))] :
    let AR := SheafOfModules.{w} (ringCatSheaf R)
    let AS := SheafOfModules.{w} (ringCatSheaf S)
    let PcR := (HodgeAtoms.SchemeFlatCochain.sourceData R).flatKFlat
    let LR := (HodgeAtoms.SchemeFlatCochain.localizationData R).functor
    let WR := (HomologicalComplex.quasiIso AR (ComplexShape.up ℤ)).inverseImage PcR.ι
    let PcS := (HodgeAtoms.SchemeFlatCochain.sourceData S).flatKFlat
    let LS := (HodgeAtoms.SchemeFlatCochain.localizationData S).functor
    let WS := (HomologicalComplex.quasiIso AS (ComplexShape.up ℤ)).inverseImage PcS.ι
    letI : PcR.IsMonoidal := flat_kflat_monoidal_closure R
    letI : WR.IsMonoidal := flat_kflat_quasi_isomorphisms_monoidal R
    letI : LR.Monoidal :=
      inferInstanceAs (Localization.Monoidal.toMonoidalCategory LR WR (Iso.refl _)).Monoidal
    letI : PcS.IsMonoidal := flat_kflat_monoidal_closure S
    letI : WS.IsMonoidal := flat_kflat_quasi_isomorphisms_monoidal S
    letI : LS.Monoidal :=
      inferInstanceAs (Localization.Monoidal.toMonoidalCategory LS WS (Iso.refl _)).Monoidal
    letI : (ringedToposTotalLeftPullback R S g).LaxMonoidal :=
      (pullback_symmetric_monoidal R S g).toLaxMonoidal
    ∀ x y : PcR.FullSubcategory,
      μ (ringedToposTotalLeftPullback R S g) (LR.obj x) (LR.obj y) =
        ((Localization.Lifting.iso LR WR (flatKFlatCochainPullback R S g ⋙ LS)
            (ringedToposTotalLeftPullback R S g)).hom.app x ⊗ₘ
          (Localization.Lifting.iso LR WR (flatKFlatCochainPullback R S g ⋙ LS)
            (ringedToposTotalLeftPullback R S g)).hom.app y) ≫
          μ (flatKFlatCochainPullback R S g ⋙ LS) x y ≫
          (Localization.Lifting.iso LR WR (flatKFlatCochainPullback R S g ⋙ LS)
            (ringedToposTotalLeftPullback R S g)).inv.app (x ⊗ y) ≫
          (ringedToposTotalLeftPullback R S g).map (Functor.OplaxMonoidal.δ LR x y) := by
  intro AR AS PcR LR WR PcS LS WS
  let _ : PcR.IsMonoidal := flat_kflat_monoidal_closure R
  let _ : WR.IsMonoidal := flat_kflat_quasi_isomorphisms_monoidal R
  let _ : LR.Monoidal :=
    inferInstanceAs (Localization.Monoidal.toMonoidalCategory LR WR (Iso.refl _)).Monoidal
  let _ : PcS.IsMonoidal := flat_kflat_monoidal_closure S
  let _ : WS.IsMonoidal := flat_kflat_quasi_isomorphisms_monoidal S
  let _ : LS.Monoidal :=
    inferInstanceAs (Localization.Monoidal.toMonoidalCategory LS WS (Iso.refl _)).Monoidal
  let _ : (ringedToposTotalLeftPullback R S g).Monoidal :=
    Localization.Monoidal.functorMonoidalOfComp LR WR
      (ringedToposTotalLeftPullback R S g) (flatKFlatCochainPullback R S g ⋙ LS)
  intro x y
  exact Localization.Monoidal.functorMonoidalOfComp_μ LR WR
    (ringedToposTotalLeftPullback R S g) (flatKFlatCochainPullback R S g ⋙ LS) x y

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

private lemma comp_lifting_μ
    {A B C D E F : Type*}
    [Category* A] [Category* B] [Category* C] [Category* D] [Category* E] [Category* F]
    [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory C]
    [MonoidalCategory D] [MonoidalCategory E] [MonoidalCategory F]
    {LR : A ⥤ B} [LR.OplaxMonoidal] {LS : C ⥤ D} [LS.Monoidal] {LT : E ⥤ F} [LT.LaxMonoidal]
    {PF : A ⥤ C} [PF.LaxMonoidal] {PG : C ⥤ E} [PG.LaxMonoidal]
    {LF : B ⥤ D} [LF.LaxMonoidal] {LG : D ⥤ F} [LG.LaxMonoidal]
    (eF : LR ⋙ LF ≅ PF ⋙ LS) (eG : LS ⋙ LG ≅ PG ⋙ LT)
    {x y : A}
    (hμF : μ LF (LR.obj x) (LR.obj y) =
      (eF.hom.app x ⊗ₘ eF.hom.app y) ≫ μ (PF ⋙ LS) x y ≫ eF.inv.app (x ⊗ y) ≫
        LF.map (Functor.OplaxMonoidal.δ LR x y))
    (hμG : μ LG (LS.obj (PF.obj x)) (LS.obj (PF.obj y)) =
      (eG.hom.app (PF.obj x) ⊗ₘ eG.hom.app (PF.obj y)) ≫ μ (PG ⋙ LT) (PF.obj x) (PF.obj y) ≫
        eG.inv.app (PF.obj x ⊗ PF.obj y) ≫ LG.map (Functor.OplaxMonoidal.δ LS (PF.obj x) (PF.obj y))) :
    let eComp : LR ⋙ (LF ⋙ LG) ≅ (PF ⋙ PG) ⋙ LT :=
      (Functor.associator LR LF LG).symm ≪≫ Functor.isoWhiskerRight eF LG ≪≫
        Functor.associator PF LS LG ≪≫ Functor.isoWhiskerLeft PF eG ≪≫ (Functor.associator PF PG LT).symm
    μ (LF ⋙ LG) (LR.obj x) (LR.obj y) =
      (eComp.hom.app x ⊗ₘ eComp.hom.app y) ≫ μ ((PF ⋙ PG) ⋙ LT) x y ≫
        eComp.inv.app (x ⊗ y) ≫ (LF ⋙ LG).map (Functor.OplaxMonoidal.δ LR x y) := by
  intro eComp
  have heHom : ∀ z : A, eComp.hom.app z = LG.map (eF.hom.app z) ≫ eG.hom.app (PF.obj z) := by
    intro z; simp [eComp]
  have heInv : ∀ z : A, eComp.inv.app z = eG.inv.app (PF.obj z) ≫ LG.map (eF.inv.app z) := by
    intro z; simp [eComp]
  rw [heHom x, heHom y, heInv (x ⊗ y), Functor.LaxMonoidal.comp_μ, hμF]
  simp only [LG.map_comp, Category.assoc]
  rw [← Functor.LaxMonoidal.μ_natural_assoc]
  dsimp only [Functor.comp_obj]
  rw [hμG]
  simp only [Functor.LaxMonoidal.comp_μ, Category.assoc]
  rw [← LG.map_comp_assoc, Functor.Monoidal.δ_μ_assoc]
  have hnat : eG.inv.app (PF.obj x ⊗ PF.obj y) ≫ LG.map (LS.map (μ PF x y)) =
      LT.map (PG.map (μ PF x y)) ≫ eG.inv.app (PF.obj (x ⊗ y)) :=
    (eG.inv.naturality (μ PF x y)).symm
  rw [← Category.assoc (eG.inv.app (PF.obj x ⊗ PF.obj y)), hnat]
  simp only [Category.assoc, ← LT.map_comp_assoc, ← tensorHom_comp_tensorHom_assoc]
  rfl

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

set_option backward.isDefEq.respectTransparency false in
/-- The selected total pullback composition comparison satisfies its tensorator equation on
objects represented by flat-term K-flat complexes. This is the representative-level step used to
extend the equality to arbitrary derived objects by localization. -/
theorem totalPullbackCompositionComparison_tensor_flatKFlatImage :
    ∀ {C D B : Type w} [Category.{w} C] [Category.{w} D] [Category.{w} B]
        {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
        [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
        [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
        [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
        {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
        (f : RingedToposMorphism R S) (g : RingedToposMorphism S T)
        [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
        [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
        [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
        [(modulePullback R S f).Additive]
        [Functor.HasLeftDerivedFunctor
          ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
          (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
        [(modulePullback S T g).Additive]
        [Functor.HasLeftDerivedFunctor
          ((modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
          (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
        [(modulePullback R T (RingedToposMorphism.comp f g)).Additive]
        [Functor.HasLeftDerivedFunctor
          ((modulePullback R T (RingedToposMorphism.comp f g)).mapHomotopyCategory
            (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
          (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))],
      let PcR := (HodgeAtoms.SchemeFlatCochain.sourceData R).flatKFlat
      let LR := (HodgeAtoms.SchemeFlatCochain.localizationData R).functor
      let F := ringedToposTotalLeftPullback R T (RingedToposMorphism.comp f g)
      let G := (ringedToposTotalLeftPullback R S f) ⋙
        (ringedToposTotalLeftPullback S T g)
      let τ := (totalPullbackCompositionComparison f g).hom
      letI : F.LaxMonoidal :=
        (pullback_symmetric_monoidal R T (RingedToposMorphism.comp f g)).toLaxMonoidal
      letI : (ringedToposTotalLeftPullback R S f).LaxMonoidal :=
        (pullback_symmetric_monoidal R S f).toLaxMonoidal
      letI : (ringedToposTotalLeftPullback S T g).LaxMonoidal :=
        (pullback_symmetric_monoidal S T g).toLaxMonoidal
      letI : G.LaxMonoidal := inferInstance
      ∀ x y : PcR.FullSubcategory,
        Functor.LaxMonoidal.μ F (LR.obj x) (LR.obj y) ≫
            τ.app ((LR.obj x) ⊗ (LR.obj y)) =
          (τ.app (LR.obj x) ⊗ₘ τ.app (LR.obj y)) ≫
            Functor.LaxMonoidal.μ G (LR.obj x) (LR.obj y) := by
  intro C D B _ _ _ J K H _ _ _ _ _ _ _ _ _ R S T f g _ _ _ _ _ _ _ _ _
    PcR LR F G τ x y
  let AR := SheafOfModules.{w} (ringCatSheaf R)
  let fg := RingedToposMorphism.comp f g
  let AS := SheafOfModules.{w} (ringCatSheaf S)
  let AT := SheafOfModules.{w} (ringCatSheaf T)
  let _ : F.LaxMonoidal := (pullback_symmetric_monoidal R T fg).toLaxMonoidal
  let _ : (ringedToposTotalLeftPullback R S f).LaxMonoidal :=
    (pullback_symmetric_monoidal R S f).toLaxMonoidal
  let _ : (ringedToposTotalLeftPullback S T g).LaxMonoidal :=
    (pullback_symmetric_monoidal S T g).toLaxMonoidal
  let _ : G.LaxMonoidal := inferInstance
  let WR := (HomologicalComplex.quasiIso AR (ComplexShape.up ℤ)).inverseImage PcR.ι
  let PcS := (HodgeAtoms.SchemeFlatCochain.sourceData S).flatKFlat
  let LS := (HodgeAtoms.SchemeFlatCochain.localizationData S).functor
  let WS := (HomologicalComplex.quasiIso AS (ComplexShape.up ℤ)).inverseImage PcS.ι
  let PcT := (HodgeAtoms.SchemeFlatCochain.sourceData T).flatKFlat
  let LT := (HodgeAtoms.SchemeFlatCochain.localizationData T).functor
  let qT := HomotopyCategory.quotient AT (ComplexShape.up ℤ)
  let WT := (HomologicalComplex.quasiIso AT (ComplexShape.up ℤ)).inverseImage PcT.ι
  let _ : PcR.IsMonoidal := flat_kflat_monoidal_closure R
  let _ : WR.IsMonoidal := flat_kflat_quasi_isomorphisms_monoidal R
  let _ : LR.Monoidal :=
    inferInstanceAs (Localization.Monoidal.toMonoidalCategory LR WR (Iso.refl _)).Monoidal
  let _ : PcS.IsMonoidal := flat_kflat_monoidal_closure S
  let _ : WS.IsMonoidal := flat_kflat_quasi_isomorphisms_monoidal S
  let _ : LS.Monoidal :=
    inferInstanceAs (Localization.Monoidal.toMonoidalCategory LS WS (Iso.refl _)).Monoidal
  let _ : PcT.IsMonoidal := flat_kflat_monoidal_closure T
  let _ : WT.IsMonoidal := flat_kflat_quasi_isomorphisms_monoidal T
  let _ : LT.Monoidal :=
    inferInstanceAs (Localization.Monoidal.toMonoidalCategory LT WT (Iso.refl _)).Monoidal
  let LF := ringedToposTotalLeftPullback R S f
  let LG := ringedToposTotalLeftPullback S T g
  let PF := flatKFlatCochainPullback R S f
  let PG := flatKFlatCochainPullback S T g
  let PFG := flatKFlatCochainPullback R T fg
  let eF := Localization.Lifting.iso LR WR (PF ⋙ LS) LF
  let eG := Localization.Lifting.iso LS WS (PG ⋙ LT) LG
  let eFG := Localization.Lifting.iso LR WR (PFG ⋙ LT) F
  let eComp : LR ⋙ G ≅ (PF ⋙ PG) ⋙ LT :=
    (Functor.associator LR LF LG).symm ≪≫ Functor.isoWhiskerRight eF LG ≪≫
      Functor.associator PF LS LG ≪≫ Functor.isoWhiskerLeft PF eG ≪≫ (Functor.associator PF PG LT).symm
  let fObj : ∀ z : PcR.FullSubcategory, PFG.obj z ⟶ (PF ⋙ PG).obj z := fun z =>
    ObjectProperty.homMk
      ((Functor.mapHomologicalComplexCompIso (modulePullbackCompIso f g).symm
        (ComplexShape.up ℤ)).inv.app z.obj)
  have hCochainMu : ∀ z₁ z₂ : PcR.FullSubcategory,
      μ PFG z₁ z₂ ≫ fObj (z₁ ⊗ z₂) = (fObj z₁ ⊗ₘ fObj z₂) ≫ μ (PF ⋙ PG) z₁ z₂ :=
    cochainPullbackCompIso_μ f g
  have he_τ : ∀ z : PcR.FullSubcategory,
      τ.app (LR.obj z) ≫ eComp.hom.app z = eFG.hom.app z ≫ LT.map (fObj z) := by
    intro z
    have hcounit := totalPullbackCompositionComparison_counit f g z.obj
    have hCompApp : eComp.hom.app z = LG.map (eF.hom.app z) ≫ eG.hom.app (PF.obj z) := by
      dsimp only [eComp, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.associator_hom_app,
        Functor.associator_inv_app, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
        Functor.whiskerRight_app, Functor.whiskerLeft_app]
      erw [Category.id_comp, Category.id_comp, Category.comp_id]
    have hfactorsF :
        DerivedCategory.Qh.map
            (((modulePullback R S f).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app z.obj) =
          𝟙 _ := by
      simp [Functor.mapHomotopyCategoryFactors]
    have hfactorsG :
        DerivedCategory.Qh.map
            (((modulePullback S T g).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app
              (PF.obj z).obj) =
          𝟙 _ := by
      simp [Functor.mapHomotopyCategoryFactors]
    have hfactorsFG :
        (((modulePullback R T fg).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app z.obj) ≫
          qT.map (fObj z).hom = qT.map (fObj z).hom := by
      simp [Functor.mapHomotopyCategoryFactors]
    rw [hCompApp]
    change τ.app (LR.obj z) ≫
        LG.map ((totalLeftPullbackFlatKFlatComparison R S f).app z) ≫
        (totalLeftPullbackFlatKFlatComparison S T g).app (PF.obj z) =
      (totalLeftPullbackFlatKFlatComparison R T fg).app z ≫
        DerivedCategory.Qh.map (qT.map (fObj z).hom)
    dsimp only [totalLeftPullbackFlatKFlatComparison]
    rw [Category.assoc, ← DerivedCategory.Qh.map_comp, hfactorsFG, hfactorsF, hfactorsG]
    erw [Category.comp_id, Category.comp_id]
    exact hcounit
  have hinv_τ : ∀ z : PcR.FullSubcategory,
      eFG.inv.app z ≫ τ.app (LR.obj z) = LT.map (fObj z) ≫ eComp.inv.app z := by
    intro z
    rw [← cancel_mono (eComp.hom.app z), Category.assoc, Category.assoc,
      he_τ z, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp, Iso.inv_hom_id_app]
    exact (Category.comp_id _).symm
  exact μ_diagram_chase eFG eComp τ (LT.map (fObj x)) (LT.map (fObj y)) (LT.map (fObj (x ⊗ y)))
    (totalLeftPullback_μ_eq fg x y)
    (comp_lifting_μ eF eG (totalLeftPullback_μ_eq f x y)
      (totalLeftPullback_μ_eq g (PF.obj x) (PF.obj y)))
    (comp_μ_of_obj_hom PFG (PF ⋙ PG) LT (fObj x) (fObj y) (fObj (x ⊗ y)) (hCochainMu x y))
    (he_τ x) (he_τ y) (hinv_τ (x ⊗ y))

end CategoryTheory.Sheaf
