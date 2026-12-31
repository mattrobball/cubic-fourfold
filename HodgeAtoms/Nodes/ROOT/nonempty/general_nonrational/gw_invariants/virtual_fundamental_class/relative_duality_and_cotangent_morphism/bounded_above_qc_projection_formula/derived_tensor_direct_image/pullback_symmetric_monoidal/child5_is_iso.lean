module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child5_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.kflat_flat_terms_left_derivability
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_preserves_quasi_iso

@[expose] public section

open CategoryTheory HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- For every morphism of small ringed topoi φ : (Sh(D,K),S) → (Sh(C,J),R) between topoi with topologies J and K satisfying HasSheafCompose (for the forgetful functor from CommRingCat to RingCat), HasWeakSheafify (for AddCommGrpCat), and WEqualsLocallyBijective (for AddCommGrpCat), the canonical comparison natural transformation totalLeftPullbackFlatKFlatComparison on flat-term K-flat cochain complexes is a natural isomorphism, assuming the module sheaf categories have derived categories (HasDerivedCategory.{w}). -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child5_is_iso"]
theorem totalLeftPullbackFlatKFlatComparisonIsIso
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))] :
    IsIso (totalLeftPullbackFlatKFlatComparison R S φ) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro X
    let α := (sheafCompose K (forget₂ CommRingCat RingCat.{w})).map φ.structureMap ≫
      (Functor.sheafPushforwardContinuousId RingCat.{w} K).inv.app (ringCatSheaf S)
    letI : (PresheafOfModules.pushforward.{w} (F := 𝟭 D) α.hom).IsRightAdjoint :=
      Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
        (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 D) α.hom)
    letI : (SheafOfModules.pushforward α).IsRightAdjoint :=
      (SheafOfModules.PullbackConstruction.adjunction.{w}
        (F := 𝟭 D) (J := K) (K := K) α).isRightAdjoint
    let hAdd := Classical.choose (modulePullback_preserves_kflat_and_quasi_iso R S φ)
    let h := Classical.choose_spec (modulePullback_preserves_kflat_and_quasi_iso R S φ)
    letI : (modulePullback R S φ).Additive := hAdd
    letI : Functor.HasLeftDerivedFunctor
        ((modulePullback R S φ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh)
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
          (ComplexShape.up ℤ)) := h.2
    let F := (modulePullback R S φ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh
    let W := HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)
    let L := DerivedCategory.Qh (C := SheafOfModules.{w} (ringCatSheaf R))
    let q := HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)
    let qS := HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ)
    let φc := (modulePullback R S φ).mapHomologicalComplex (ComplexShape.up ℤ)
    let ε := Functor.totalLeftDerivedCounit F L W
    let Φ := LocalizerMorphism.ofEq
      (W₁ := (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
          (ComplexShape.up ℤ)).inverseImage
        (ObjectProperty.ι (fun Y : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R))
          (ComplexShape.up ℤ) => CochainComplex.IsKFlat Y.as ∧ ∀ k, Flat R (Y.as.X k))))
      (W₂ := HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
        (ComplexShape.up ℤ))
      (F := ObjectProperty.ι (fun Y : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R))
        (ComplexShape.up ℤ) => CochainComplex.IsKFlat Y.as ∧ ∀ k, Flat R (Y.as.X k)))
      rfl
    have hFlatDeriv : Φ.IsLeftDerivabilityStructure := kflatFlatTerms_isLeftDerivabilityStructure R
    have hDer : Φ.Derives F := by
      intro A B f hf
      have hQ : QuasiIso f.hom.out :=
        (HomotopyCategory.quotient_map_mem_quasiIso_iff _).1 <| by
          rw [HomotopyCategory.quotient_map_out]
          exact hf
      have hPull : QuasiIso (φc.map f.hom.out) :=
        modulePullback_preserves_quasiIso R S φ _ _ A.property.2 B.property.2
          A.property.1 B.property.1 _ hQ
      have hIso : IsIso (DerivedCategory.Qh.map (qS.map (φc.map f.hom.out))) :=
        Localization.inverts DerivedCategory.Qh
          (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ)) _
          ((HomotopyCategory.quotient_map_mem_quasiIso_iff _).2 hPull)
      dsimp only [Φ, F]
      rw [LocalizerMorphism.ofEq_functor, Functor.comp_map, Functor.comp_map,
        ObjectProperty.ι_map, ← HomotopyCategory.quotient_map_out f.hom]
      exact hIso
    have hCounit : IsIso (ε.app (q.obj X.obj)) := by
      have hprop : CochainComplex.IsKFlat ((q.obj X.obj).as) ∧
          ∀ k, Flat R (((q.obj X.obj).as).X k) := by
        rw [HomotopyCategory.quotient_obj_as]
        exact ⟨X.property.1, X.property.2⟩
      have hIso := hDer.isIso' ε ⟨q.obj X.obj, hprop⟩
      simp only [Φ] at hIso
      exact hIso
    have hHom : ((modulePullback R S φ).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app
        X.obj = 𝟙 _ :=
      Functor.mapHomotopyCategoryFactors_hom_app (modulePullback R S φ) X.obj
    have hInv : ((modulePullback R S φ).mapHomotopyCategoryFactors
        (ComplexShape.up ℤ)).inv.app X.obj = 𝟙 _ := by
      have hId := Iso.hom_inv_id ((modulePullback R S φ).mapHomotopyCategoryFactors
        (ComplexShape.up ℤ))
      have hApp := congrArg (fun β => β.app X.obj) hId
      simp only [NatTrans.comp_app, NatTrans.id_app] at hApp
      rw [hHom, Category.id_comp] at hApp
      exact hApp
    have hFactors : IsIso (DerivedCategory.Qh.map
        (((modulePullback R S φ).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app
          X.obj)) := by
      rw [hInv, Functor.map_id]
      infer_instance
    change IsIso (ε.app (q.obj X.obj) ≫ DerivedCategory.Qh.map
      (((modulePullback R S φ).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app
        X.obj))
    exact inferInstance

end CategoryTheory.Sheaf
