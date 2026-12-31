module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions
public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Derives
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_preserves_quasi_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.kflat_flat_terms_left_derivability
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat.module_inverse_image_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_preserves_kflat_public.modulePullback_preserves_kflat

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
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

/-- The degreewise module pullback of a ringed-topos morphism takes K-flat complexes
with flat terms to K-flat complexes, and takes quasi-isomorphisms between such
complexes to quasi-isomorphisms. Termwise flatness of the pullback is supplied by
`modulePullback_preserves_flat`. It supplies the additive structure and existence
of Mathlib's total left derived functor used below. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.pullback_preserves_kflat_and_quasi_iso"]
theorem modulePullback_preserves_kflat_and_quasi_iso
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    :
    ∃ (hAdd : (modulePullback R S φ).Additive),
      (∀ (P Q : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ),
          (∀ i, Flat R (P.X i)) → (∀ i, Flat R (Q.X i)) →
            CochainComplex.IsKFlat P → CochainComplex.IsKFlat Q →
            CochainComplex.IsKFlat (((modulePullback R S φ).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj P) ∧
              ∀ (f : P ⟶ Q), QuasiIso f →
                QuasiIso (((modulePullback R S φ).mapHomologicalComplex
                  (ComplexShape.up ℤ)).map f)) ∧
        Functor.HasLeftDerivedFunctor
          ((@Functor.mapHomotopyCategory _ _ _ _ _ _ _ (modulePullback R S φ) hAdd
              (ComplexShape.up ℤ)) ⋙ DerivedCategory.Qh)
          (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
            (ComplexShape.up ℤ)) := by
  have hAdd : (modulePullback R S φ).Additive := by
    let α := (sheafCompose K (forget₂ CommRingCat RingCat.{w})).map φ.structureMap ≫
      (Functor.sheafPushforwardContinuousId RingCat.{w} K).inv.app (ringCatSheaf S)
    haveI : (PresheafOfModules.pushforward.{w} (F := 𝟭 D) α.hom).IsRightAdjoint :=
      Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
        (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 D) α.hom)
    haveI : (SheafOfModules.pushforward.{w} (F := 𝟭 D) (J := K) (K := K) α).IsRightAdjoint :=
      (SheafOfModules.PullbackConstruction.adjunction.{w}
        (F := 𝟭 D) (J := K) (K := K) α).isRightAdjoint
    have hInv : (moduleInverseImage φ.geometric R).Additive :=
      preservesFiniteColimits_le_additiveFunctor _ _ _
        (moduleInverseImage_exact φ.geometric R).2
    have hPull : (SheafOfModules.pullback.{w} (F := 𝟭 D) (J := K) (K := K) α).Additive :=
      preservesFiniteColimits_le_additiveFunctor _ _ _ inferInstance
    haveI := hInv
    haveI := hPull
    change ((moduleInverseImage φ.geometric R) ⋙
      SheafOfModules.pullback.{w} (F := 𝟭 D) (J := K) (K := K) α).Additive
    infer_instance
  letI : (modulePullback R S φ).Additive := hAdd
  refine ⟨hAdd, ?_, ?_⟩
  · intro P Q hPflat hQflat hPk hQk
    refine ⟨modulePullback_preserves_kflat R S φ P hPflat hPk, ?_⟩
    intro f hf
    exact modulePullback_preserves_quasiIso R S φ P Q hPflat hQflat hPk hQk f hf
  · let Φ := LocalizerMorphism.ofEq
      (W₁ := (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
          (ComplexShape.up ℤ)).inverseImage
        (ObjectProperty.ι (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R))
          (ComplexShape.up ℤ) => CochainComplex.IsKFlat X.as ∧ ∀ k, Flat R (X.as.X k))))
      (W₂ := HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
        (ComplexShape.up ℤ))
      (F := ObjectProperty.ι (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R))
        (ComplexShape.up ℤ) => CochainComplex.IsKFlat X.as ∧ ∀ k, Flat R (X.as.X k)))
      rfl
    haveI : Φ.IsLeftDerivabilityStructure := kflatFlatTerms_isLeftDerivabilityStructure R
    let Fder := (@Functor.mapHomotopyCategory _ _ _ _ _ _ _
        (modulePullback R S φ) hAdd (ComplexShape.up ℤ)) ⋙
      DerivedCategory.Qh (C := SheafOfModules.{w} (ringCatSheaf S))
    have hDer : Φ.Derives Fder := by
      intro X Y f hf
      have hQ : QuasiIso f.hom.out :=
        (HomotopyCategory.quotient_map_mem_quasiIso_iff _).1 <| by
          rw [HomotopyCategory.quotient_map_out]
          exact hf
      have hPull : QuasiIso (((modulePullback R S φ).mapHomologicalComplex
          (ComplexShape.up ℤ)).map f.hom.out) :=
        modulePullback_preserves_quasiIso R S φ _ _ X.property.2 Y.property.2
          X.property.1 Y.property.1 _ hQ
      have hIso : IsIso (DerivedCategory.Qh.map
          ((HomotopyCategory.quotient _ _).map
            (((modulePullback R S φ).mapHomologicalComplex (ComplexShape.up ℤ)).map
              f.hom.out))) :=
        Localization.inverts DerivedCategory.Qh
          (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ)) _
          ((HomotopyCategory.quotient_map_mem_quasiIso_iff _).2 hPull)
      dsimp only [Φ, Fder]
      rw [LocalizerMorphism.ofEq_functor, Functor.comp_map, Functor.comp_map,
        ObjectProperty.ι_map, ← HomotopyCategory.quotient_map_out f.hom]
      exact hIso
    haveI := hDer.hasPointwiseLeftDerivedFunctor
    infer_instance


end CategoryTheory.Sheaf
