module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_preserves_quasi_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat.module_inverse_image_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.ringed_direct_image_precomposition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

universe u

/-- Pullback preserves quasi-isomorphisms between K-flat complexes with flat terms. -/
@[blueprint "scheme_module_pullback_quasi_iso"]
theorem schemeModulePullbackQuasiIso {X Y : Scheme.{u}} (f : X ⟶ Y) :
    letI : MonoidalPreadditive Y.Modules :=
      TauCeti.SheafOfModules.monoidalPreadditive Y.sheaf
    letI : MonoidalPreadditive X.Modules :=
      TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
    ∀ (P Q : CochainComplex Y.Modules ℤ),
      (∀ i, _root_.Flat.{u} Y.sheaf (P.X i)) →
        (∀ i, _root_.Flat.{u} Y.sheaf (Q.X i)) →
        CochainComplex.IsKFlat P → CochainComplex.IsKFlat Q →
        ∀ (g : P ⟶ Q), QuasiIso g →
          QuasiIso (((pullback f).mapHomologicalComplex (ComplexShape.up ℤ)).map g) := by
  intro P Q hPflat hQflat hPk hQk g hg
  let J : GrothendieckTopology (Scheme.Opens Y) := Opens.grothendieckTopology Y
  let K : GrothendieckTopology (Scheme.Opens X) := Opens.grothendieckTopology X
  let F : Scheme.Opens Y ⥤ Scheme.Opens X := TopologicalSpace.Opens.map f.base
  have : F.IsContinuous J K := by infer_instance
  have : RepresentablyFlat F := by dsimp [F]; infer_instance
  let geom : GeometricMorphism J K :=
    { L := F.sheafPullback (Type u) J K
      R := F.sheafPushforwardContinuous _ J K
      adj := F.sheafAdjunctionContinuous _ J K
      preservesFiniteLimits := Functor.sheafPullbackConstruction.preservesFiniteLimits F _ J K }
  let hRing : Y.sheaf ⟶ (F.sheafPushforwardContinuous CommRingCat J K).obj X.sheaf :=
    ⟨f.toLRSHom.c⟩
  let δ := Classical.choose
    (CategoryTheory.Sheaf.ringedDirectImage_precomposition F geom rfl)
  have hδ := Classical.choose_spec
    (CategoryTheory.Sheaf.ringedDirectImage_precomposition F geom rfl)
  let φ : CategoryTheory.Sheaf.RingedToposMorphism Y.sheaf X.sheaf :=
    ⟨geom,
      (CategoryTheory.Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction geom).homEquiv
        Y.sheaf X.sheaf |>.symm (hRing ≫ δ.hom.app X.sheaf)⟩
  have hInvExact := CategoryTheory.Sheaf.moduleInverseImage_exact φ.geometric Y.sheaf
  have hInvAdd : (CategoryTheory.Sheaf.moduleInverseImage φ.geometric Y.sheaf).Additive :=
    preservesFiniteColimits_le_additiveFunctor _ _ _ hInvExact.2
  let α := (sheafCompose K (forget₂ CommRingCat RingCat.{u})).map φ.structureMap ≫
    (Functor.sheafPushforwardContinuousId RingCat.{u} K).inv.app
      (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)
  have : (PresheafOfModules.pushforward.{u} (F := 𝟭 _) α.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 _) α.hom)
  have : (SheafOfModules.pushforward.{u} (F := 𝟭 _) (J := K) (K := K) α).IsRightAdjoint :=
    (SheafOfModules.PullbackConstruction.adjunction.{u} (F := 𝟭 _) (J := K) (K := K) α).isRightAdjoint
  have hPullAdd : (SheafOfModules.pullback.{u} (F := 𝟭 _) (J := K) (K := K) α).Additive :=
    preservesFiniteColimits_le_additiveFunctor _ _ _ inferInstance
  have hAdd : (CategoryTheory.Sheaf.modulePullback Y.sheaf X.sheaf φ).Additive := by
    change ((CategoryTheory.Sheaf.moduleInverseImage φ.geometric Y.sheaf) ⋙
      SheafOfModules.pullback.{u} (F := 𝟭 _) (J := K) (K := K) α).Additive
    infer_instance
  have : (CategoryTheory.Sheaf.modulePullback Y.sheaf X.sheaf φ).Additive := hAdd
  have hGeneric := CategoryTheory.Sheaf.modulePullback_preserves_quasiIso
    Y.sheaf X.sheaf φ P Q hPflat hQflat hPk hQk g hg
  -- Show `CategoryTheory.Sheaf.moduleDirectImage φ ≅ pushforward f` via identity on sections.
  have hDirectIso : Nonempty (CategoryTheory.Sheaf.moduleDirectImage φ ≅ pushforward f) := by
    let _ : MonoidalCategory (Sheaf J (Type u)) :=
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
    let _ : MonoidalCategory (Sheaf K (Type u)) :=
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
    let _ : @BraidedCategory (Sheaf J (Type u)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let _ : @BraidedCategory (Sheaf K (Type u)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let _ : Limits.PreservesLimitsOfSize.{0, 0} geom.R := geom.adj.rightAdjoint_preservesLimits
    let _ : Limits.PreservesFiniteProducts geom.R := inferInstance
    let _ : geom.R.Braided := Functor.Braided.ofChosenFiniteProducts geom.R
    have hμ : ∀ (S₁ S₂ : Sheaf K (Type u)) (U : (Scheme.Opens Y)ᵒᵖ)
        (x : S₁.obj.obj (F.op.obj U)) (y : S₂.obj.obj (F.op.obj U)),
        (Functor.LaxMonoidal.μ geom.R S₁ S₂).hom.app U (x, y) = (x, y) := by
      intro S₁ S₂ U x y
      have h₁ := ConcreteCategory.congr_hom (CC := fun X => X) (NatTrans.congr_app
        (congrArg InducedCategory.Hom.hom (Functor.Monoidal.μ_fst geom.R S₁ S₂)) U) (x, y)
      have h₂ := ConcreteCategory.congr_hom (CC := fun X => X) (NatTrans.congr_app
        (congrArg InducedCategory.Hom.hom (Functor.Monoidal.μ_snd geom.R S₁ S₂)) U) (x, y)
      exact Prod.ext h₁ h₂
    have hRingEq : ((CategoryTheory.Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction geom).homEquiv
        Y.sheaf X.sheaf) φ.structureMap = hRing ≫ δ.hom.app X.sheaf :=
      ((CategoryTheory.Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction geom).homEquiv
        Y.sheaf X.sheaf).apply_symm_apply _
    have hδ_val : ∀ (U : (Scheme.Opens Y)ᵒᵖ) (s : X.sheaf.obj.obj (F.op.obj U)),
        ((δ.hom.app X.sheaf).hom.app U) s = s := by
      intro U s
      have h := ConcreteCategory.congr_hom (CC := fun X => X)
        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom (hδ X.sheaf)) U) s
      exact h
    let comp (M : X.Modules) : (CategoryTheory.Sheaf.moduleDirectImage φ).obj M ≅
        (pushforward f).obj M := by
      let ePre : ((CategoryTheory.Sheaf.moduleDirectImage φ).obj M).val ≅
          ((pushforward f).obj M).val := by
        refine PresheafOfModules.isoMk (fun U => ?_) (fun {U V} i => ?_)
        · let XM := (SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf X.sheaf) ⋙
            sheafCompose K (CategoryTheory.forget AddCommGrpCat.{u})).obj M
          let SR := (sheafCompose K (CategoryTheory.forget CommRingCat.{u})).obj X.sheaf
          let a := CategoryTheory.Sheaf.moduleSheafScalarAction X.sheaf M
          let _ : AddGrpObj XM := CategoryTheory.Sheaf.moduleSheafAdditiveObject X.sheaf M
          let homU : ((CategoryTheory.Sheaf.moduleDirectImage φ).obj M).val.obj U ⟶
              ((pushforward f).obj M).val.obj U :=
            ModuleCat.ofHom
              (X := ((CategoryTheory.Sheaf.moduleDirectImage φ).obj M).val.obj U)
              (Y := ((pushforward f).obj M).val.obj U)
              { toFun := fun m => m
                map_add' := fun m n => by
                  let mX : M.val.obj (F.op.obj U) := m
                  let nX : M.val.obj (F.op.obj U) := n
                  change (geom.R.map (AddMonObj.add (X := XM))).hom.app U
                    ((Functor.LaxMonoidal.μ geom.R XM XM).hom.app U (mX, nX)) = mX + nX
                  rw [hμ XM XM U mX nX]
                  rfl
                map_smul' := fun r m => by
                  let mX : M.val.obj (F.op.obj U) := m
                  let sX : X.sheaf.obj.obj (F.op.obj U) :=
                    ((((CategoryTheory.Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
                      geom).homEquiv Y.sheaf X.sheaf) φ.structureMap).hom.app U) r
                  have hr : sX = (f.toLRSHom.c.app U) r := by
                    change ((((CategoryTheory.Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
                      geom).homEquiv Y.sheaf X.sheaf) φ.structureMap).hom.app U) r = _
                    rw [hRingEq]
                    exact hδ_val U ((f.toLRSHom.c.app U) r)
                  change (geom.R.map a).hom.app U
                    ((Functor.LaxMonoidal.μ geom.R SR XM).hom.app U (sX, mX)) =
                    ((f.toLRSHom.c.app U) r) • mX
                  have h1 : (geom.R.map a).hom.app U
                      ((Functor.LaxMonoidal.μ geom.R SR XM).hom.app U (sX, mX)) =
                      sX • mX :=
                    congrArg (fun p => (geom.R.map a).hom.app U p) (hμ SR XM U sX mX)
                  exact h1.trans (congrArg (fun x : X.sheaf.obj.obj (F.op.obj U) => x • mX) hr) }
          exact
            { hom := homU
              inv := ModuleCat.ofHom
                (X := ((pushforward f).obj M).val.obj U)
                (Y := ((CategoryTheory.Sheaf.moduleDirectImage φ).obj M).val.obj U)
                { toFun := fun m => m
                  map_add' := fun m n => (homU.hom.map_add m n).symm
                  map_smul' := fun r m => (homU.hom.map_smul r m).symm }
              hom_inv_id := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro m; rfl
              inv_hom_id := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro m; rfl }
        · apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro m
          rfl
      exact
        { hom := ⟨ePre.hom⟩
          inv := ⟨ePre.inv⟩
          hom_inv_id := by ext : 1; exact ePre.hom_inv_id
          inv_hom_id := by ext : 1; exact ePre.inv_hom_id }
    refine ⟨NatIso.ofComponents comp (fun {M N} h => ?_)⟩
    ext U m
    rfl
  obtain ⟨eR⟩ := hDirectIso
  let adj₁ := CategoryTheory.Sheaf.modulePullbackDirectImageAdjunction Y.sheaf X.sheaf φ
  let adj₂ := (pullbackPushforwardAdjunction f).ofNatIsoRight eR.symm
  let eL : CategoryTheory.Sheaf.modulePullback Y.sheaf X.sheaf φ ≅ pullback f :=
    adj₁.leftAdjointUniq adj₂
  let eP : ((CategoryTheory.Sheaf.modulePullback Y.sheaf X.sheaf φ).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj P ≅
      ((pullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj P :=
    HomologicalComplex.Hom.isoOfComponents (fun i => eL.app (P.X i))
      (fun i j _ => (eL.hom.naturality (P.d i j)).symm)
  let eQ : ((CategoryTheory.Sheaf.modulePullback Y.sheaf X.sheaf φ).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj Q ≅
      ((pullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj Q :=
    HomologicalComplex.Hom.isoOfComponents (fun i => eL.app (Q.X i))
      (fun i j _ => (eL.hom.naturality (Q.d i j)).symm)
  have hsq : ((CategoryTheory.Sheaf.modulePullback Y.sheaf X.sheaf φ).mapHomologicalComplex
        (ComplexShape.up ℤ)).map g ≫ eQ.hom =
      eP.hom ≫ ((pullback f).mapHomologicalComplex (ComplexShape.up ℤ)).map g := by
    ext i : 1
    exact eL.hom.naturality (g.f i)
  exact quasiIso_of_arrow_mk_iso (hφ := hGeneric) _ _ (Arrow.isoMk eP eQ hsq.symm)

end AlgebraicGeometry.Scheme.Modules
