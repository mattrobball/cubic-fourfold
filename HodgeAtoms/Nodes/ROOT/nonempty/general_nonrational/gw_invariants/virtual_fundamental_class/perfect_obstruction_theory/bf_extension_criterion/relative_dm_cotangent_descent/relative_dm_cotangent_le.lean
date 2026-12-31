module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_object
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_descent_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pullback_conservative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image_adjunction_public.moduleDirectImageAdjunction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex_public.cotangentCochainComplexOfSheafMap.api
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

@[expose] public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The descended full cotangent complex of a compatible presentation lies in
nonpositive degrees: its derived pullback is isomorphic to the total-site
cotangent complex, which lies in nonpositive degrees, and the exact conservative
augmentation pullback reflects this degree bound. -/
@[blueprint "relative_dm_cotangent_le"]
theorem relativeDmCotangent_isLE
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (P : RelativeDmCotangentPresentation f) (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))] :
    (RelativeDmCotangentPresentation.cotangentObject hX hS P).IsLE 0 := by
  have hGeneral :
      ∀ {C D E : Type (u + 1)} [SmallCategory C] [SmallCategory D] [SmallCategory E]
        {J : GrothendieckTopology C} {K : GrothendieckTopology D} {L_top : GrothendieckTopology E}
        [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
        [HasWeakSheafify K AddCommGrpCat.{u + 1}]
        [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
        [L_top.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
        [HasWeakSheafify L_top AddCommGrpCat.{u + 1}]
        [L_top.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
        (A : Sheaf J CommRingCat.{u + 1}) (B : Sheaf K CommRingCat.{u + 1})
        (R : Sheaf L_top CommRingCat.{u + 1})
        [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf B))]
        [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf R))]
        (φ : Sheaf.RingedToposMorphism A B) (ε : Sheaf.RingedToposMorphism R B),
        Nonempty ((ringedToposCotangentComplex.{u + 1} φ) ≅
          (Sheaf.ringedToposTotalLeftPullback R B ε).obj
            (relativeCotangentDescentObject.ofRingedTopos.{u + 1} φ ε)) →
        _root_.Flat.{u + 1} ((Sheaf.ringedInverseImage ε.geometric).obj R)
          ((SheafOfModules.pushforward
            ((sheafCompose K (forget₂ CommRingCat RingCat.{u + 1})).map ε.structureMap ≫
              (Functor.sheafPushforwardContinuousId RingCat.{u + 1} K).inv.app
                (ringCatSheaf B))).obj
            (SheafOfModules.unit (ringCatSheaf B))) →
        (Sheaf.ringedToposTotalLeftPullback R B ε).ReflectsIsomorphisms →
        (relativeCotangentDescentObject.ofRingedTopos.{u + 1} φ ε).IsLE 0 := by
    intro C D E _ _ _ J K L_top _ _ _ _ _ _ A B R instB instR φ ε hKiso hFlat hRefl
    let L := Sheaf.ringedToposTotalLeftPullback R B ε
    let Y := relativeCotangentDescentObject.ofRingedTopos.{u + 1} φ ε
    have hK : (ringedToposCotangentComplex.{u + 1} φ).IsLE 0 :=
      ringedToposCotangentComplex_isLE φ
    have hLY : (L.obj Y).IsLE 0 := by
      obtain ⟨e⟩ := hKiso
      exact DerivedCategory.TStructure.t.isLE_of_iso e 0
    let _ := Classical.choose (Sheaf.moduleDirectImageAdjunction R B ε)
    let F := Sheaf.modulePullback R B ε
    have hExact := (Sheaf.modulePullback_preserves_flat R B ε).2 hFlat
    let _ : PreservesFiniteLimits F := hExact.1
    let _ : PreservesFiniteColimits F := hExact.2
    have hStructures := Sheaf.ringedToposTotalLeftPullback_structures R B ε
    obtain ⟨hShift, hTri⟩ := hStructures.1
    let _ : L.CommShift ℤ := hShift
    let _ : L.IsTriangulated := hTri
    obtain ⟨X₀, X₁, hX₀, hX₁, i, p, δ, hDist⟩ :=
      DerivedCategory.TStructure.t.exists_triangle Y 0 1 (by omega)
    have hX₀_isLE : X₀.IsLE 0 := (DerivedCategory.TStructure.t.le_iff_isLE X₀ 0).1 hX₀
    have hX₁_isGE : X₁.IsGE 1 := (DerivedCategory.TStructure.t.ge_iff_isGE X₁ 1).1 hX₁
    have hLDist : L.mapTriangle.obj (Triangle.mk i p δ) ∈ distTriang _ :=
      L.map_distinguished (Triangle.mk i p δ) hDist
    have hLX₀ : (L.obj X₀).IsLE 0 := hStructures.2.1 0 X₀ hX₀_isLE
    have hLX₀_shift : ((L.obj X₀)⟦(1 : ℤ)⟧).IsLE (-1) :=
      DerivedCategory.TStructure.t.isLE_shift (L.obj X₀) 0 1 (-1) (by omega)
    have hLX₀_shift0 : ((L.obj X₀)⟦(1 : ℤ)⟧).IsLE 0 :=
      DerivedCategory.TStructure.t.isLE_of_le ((L.obj X₀)⟦(1 : ℤ)⟧) (-1) 0 (by omega)
    have hLX₁_le : (L.obj X₁).IsLE 0 :=
      DerivedCategory.TStructure.t.isLE₂ _ (rot_of_distTriang _ hLDist) 0 hLY hLX₀_shift0
    have hLX₁_ge : (L.obj X₁).IsGE 1 := by
      rw [DerivedCategory.isGE_iff]
      intro n hn
      obtain ⟨_, hHom⟩ := hStructures.2.2
      let Q := DerivedCategory.Q (C := SheafOfModules.{u + 1} (ringCatSheaf R))
      let M := Q.objPreimage X₁
      let c : Q.obj M ≅ X₁ := Q.objObjPreimageIso X₁
      obtain ⟨α, _⟩ := hHom M n
      let β := (DerivedCategory.homologyFunctor _ n).mapIso (L.mapIso c)
      let ρ := (DerivedCategory.homologyFunctorFactors
        (SheafOfModules.{u + 1} (ringCatSheaf R)) n).app M
      let γ := F.mapIso ((DerivedCategory.homologyFunctor _ n).mapIso c)
      let η := β.symm ≪≫ α ≪≫ F.mapIso ρ.symm ≪≫ γ
      have hZeroX₁ : IsZero ((DerivedCategory.homologyFunctor _ n).obj X₁) :=
        DerivedCategory.isZero_of_isGE X₁ 1 n hn
      exact (F.map_isZero hZeroX₁).of_iso η
    have hLX₁_zero : IsZero (L.obj X₁) :=
      DerivedCategory.TStructure.t.isZero (L.obj X₁) 0 1 (by omega)
    have hLi_iso : IsIso (L.map i) :=
      ((L.mapTriangle.obj (Triangle.mk i p δ)).isZero₃_iff_isIso₁ hLDist).1 hLX₁_zero
    have : L.ReflectsIsomorphisms := hRefl
    have hi_iso : IsIso i := isIso_of_reflects_iso i L
    exact DerivedCategory.TStructure.t.isLE_of_iso (asIso i) 0
  let models := relativeCechAlgebraicSpaceModels hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
    (stackIdentity_isRepresentable X) P.source
  let ring := ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
    (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
        (𝟙 X.toSchPseudofunctor) P.source.map)
      (fun n => (models n).1.1) (fun n => (models n).1.2)))
  let _ := derivedSheafLocallySmall ring
  let _ : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} ring) :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso (SheafOfModules.{u + 1} ring) (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{u + 1} ring)))
  delta RelativeDmCotangentPresentation.cotangentObject
  refine hGeneral _ _ _ _ _ ?_ ?_ ?_
  · exact relativeDmCotangentDescentComparison P hX hS
  · exact relativeCotangentAugmentation_flat hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) P.source hX
  · exact relativeDmCotangentPullback_reflectsIsomorphisms hX P.source

end HodgeAtoms.Stack
