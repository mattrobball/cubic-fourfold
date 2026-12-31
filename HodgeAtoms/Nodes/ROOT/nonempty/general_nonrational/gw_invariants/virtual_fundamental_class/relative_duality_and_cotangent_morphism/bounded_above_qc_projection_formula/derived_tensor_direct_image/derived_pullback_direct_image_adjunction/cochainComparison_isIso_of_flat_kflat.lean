module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.kflat_flat_terms_left_derivability
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_preserves_quasi_iso

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- For a morphism of small ringed topoi, the derived-to-degreewise pullback comparison is invertible on a flat, K-flat cochain complex. -/
@[blueprint "cochainComparison_isIso_of_flat_kflat"]
theorem cochainComparison_isIso_of_flat_kflat
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    (P : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ)
    (hPflat : ∀ n, Flat R (P.X n)) (hPkflat : CochainComplex.IsKFlat P) :
    IsIso ((ringedToposPullbackCochainComparison R S φ).app P) := by
  let α := (sheafCompose K (forget₂ CommRingCat RingCat.{w})).map φ.structureMap ≫
    (Functor.sheafPushforwardContinuousId RingCat.{w} K).inv.app (ringCatSheaf S)
  let : (PresheafOfModules.pushforward.{w} (F := 𝟭 D) α.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 D) α.hom)
  let : (SheafOfModules.pushforward α).IsRightAdjoint :=
    (SheafOfModules.PullbackConstruction.adjunction.{w}
      (F := 𝟭 D) (J := K) (K := K) α).isRightAdjoint
  obtain ⟨hAdd, ⟨_, hDerived⟩⟩ := modulePullback_preserves_kflat_and_quasi_iso R S φ
  let : (modulePullback R S φ).Additive := hAdd
  let F :=
    (@Functor.mapHomotopyCategory _ _ _ _ _ _ _ (modulePullback R S φ) hAdd
        (ComplexShape.up ℤ)) ⋙
      DerivedCategory.Qh
  let W := HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)
  let L := DerivedCategory.Qh (C := SheafOfModules.{w} (ringCatSheaf R))
  let : Functor.HasLeftDerivedFunctor F W := hDerived
  let LF := Functor.totalLeftDerived F L W
  let ε := Functor.totalLeftDerivedCounit F L W
  let q := HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)
  let qS := HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ)
  let φc := (modulePullback R S φ).mapHomologicalComplex (ComplexShape.up ℤ)
  let Φ := LocalizerMorphism.ofEq
    (W₁ := (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
        (ComplexShape.up ℤ)).inverseImage
      (ObjectProperty.ι (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R))
        (ComplexShape.up ℤ) => CochainComplex.IsKFlat X.as ∧ ∀ k, Flat R (X.as.X k))))
    (W₂ := HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
      (ComplexShape.up ℤ))
    (F := ObjectProperty.ι (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R))
      (ComplexShape.up ℤ) => CochainComplex.IsKFlat X.as ∧ ∀ k, Flat R (X.as.X k)))
    rfl
  have : Φ.IsLeftDerivabilityStructure := kflatFlatTerms_isLeftDerivabilityStructure R
  have hDer : Φ.Derives F := by
    intro X Y f hf
    have hQ : QuasiIso f.hom.out :=
      (HomotopyCategory.quotient_map_mem_quasiIso_iff _).1 <| by
        rw [HomotopyCategory.quotient_map_out]
        exact hf
    have hPull : QuasiIso (φc.map f.hom.out) :=
      modulePullback_preserves_quasiIso R S φ _ _ X.property.2 Y.property.2
        X.property.1 Y.property.1 _ hQ
    have hIso : IsIso (DerivedCategory.Qh.map (qS.map (φc.map f.hom.out))) :=
      Localization.inverts DerivedCategory.Qh
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ)) _
        ((HomotopyCategory.quotient_map_mem_quasiIso_iff _).2 hPull)
    dsimp only [Φ, F]
    rw [LocalizerMorphism.ofEq_functor, Functor.comp_map, Functor.comp_map,
      ObjectProperty.ι_map, ← HomotopyCategory.quotient_map_out f.hom]
    exact hIso
  have hprop : CochainComplex.IsKFlat ((q.obj P).as) ∧ ∀ k, Flat R (((q.obj P).as).X k) := by
    rw [HomotopyCategory.quotient_obj_as]
    exact ⟨hPkflat, hPflat⟩
  have hIso : IsIso (ε.app (q.obj P)) := by
    have h := hDer.isIso' ε ⟨q.obj P, hprop⟩
    simp only [Φ] at h
    exact h
  letI : IsIso (ε.app (q.obj P)) := hIso
  have : IsIso ((ringedToposPullbackCochainComparison R S φ).app P) := by
    dsimp only [ringedToposPullbackCochainComparison]
    cat_disch
  exact this

end CategoryTheory.Sheaf
