module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import TauCeti.Algebra.Homology.Monoidal.KFlat.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
import Mathlib.CategoryTheory.Triangulated.LocalizingSubcategory
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.KFlat
import TauCeti.Algebra.Homology.Monoidal.KFlat.Tensor
import TauCeti.Algebra.Homology.HomotopyCofiber
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.exists

/-!
# Flat and K-flat resolutions of unbounded complexes of module sheaves

`Flat` is exactness of left tensor. TauCeti's `CochainComplex.IsKFlat` means that the
direct-sum total tensor with any acyclic complex is acyclic. `FlatKResolution` packages a termwise epimorphic
quasi-isomorphism from a K-flat complex with flat terms. The tensor product is Tau Ceti's
sheafified tensor on `SheafOfModules`, identified with the sectionwise tensor by
`SheafOfModules.tensorUnderlyingIso`.
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (R : Sheaf J CommRingCat.{u})





/-- The full subcategory of the homotopy category on K-flat complexes with flat terms is
closed under shifts and mapping cones, and for any universe in which `HasDerivedCategory`
holds, its inclusion induces the localization of that subcategory at quasi-isomorphisms
equivalent to `DerivedCategory`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions.subcategory_localization"]
theorem FlatKResolution.subcategory_localization.{w} :
    (∀ (X : HomotopyCategory (SheafOfModules.{u} (ringCatSheaf R)) (ComplexShape.up ℤ)) (n : ℤ),
      CochainComplex.IsKFlat X.as → (∀ k, Flat R (X.as.X k)) →
        CochainComplex.IsKFlat (X⟦n⟧).as ∧ ∀ k, Flat R ((X⟦n⟧).as.X k)) ∧
    (∀ {A B : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ} (f : A ⟶ B),
      CochainComplex.IsKFlat A → CochainComplex.IsKFlat B → (∀ k, Flat R (A.X k)) → (∀ k, Flat R (B.X k)) →
        CochainComplex.IsKFlat (CochainComplex.mappingCone f) ∧
          ∀ k, Flat R ((CochainComplex.mappingCone f).X k)) ∧
    (∀ [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))],
      let P : ObjectProperty
          (HomotopyCategory (SheafOfModules.{u} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
        fun X => CochainComplex.IsKFlat X.as ∧ ∀ k, Flat R (X.as.X k)
      ((ObjectProperty.ι P) ⋙ DerivedCategory.Qh).IsLocalization
        ((HomotopyCategory.quasiIso (SheafOfModules.{u} (ringCatSheaf R)) (ComplexShape.up ℤ)).inverseImage
          (ObjectProperty.ι P))) := by
  have shift_as : ∀ (X : HomotopyCategory (SheafOfModules.{u} (ringCatSheaf R)) (ComplexShape.up ℤ))
      (n : ℤ), (X⟦n⟧).as = X.as⟦n⟧ :=
    fun X n => congrArg Quotient.as (Quotient.functor_obj_shift _ _ X.as n)
  have flat_of_iso : ∀ {F G : SheafOfModules.{u} (ringCatSheaf R)}, (F ≅ G) → Flat R F →
      Flat R G :=
    fun e hF => (exactFunctor _ _).prop_of_iso ((tensoringLeft _).mapIso e) hF
  have flat_biprod : ∀ {F G : SheafOfModules.{u} (ringCatSheaf R)}, Flat R F → Flat R G →
      Flat R (F ⊞ G) := by
    intro F G hF hG
    let H₁ : SheafOfModules.{u} (ringCatSheaf R) ⥤ SheafOfModules.{u} (ringCatSheaf R) :=
      tensorLeft F
    let H₂ : SheafOfModules.{u} (ringCatSheaf R) ⥤ SheafOfModules.{u} (ringCatSheaf R) :=
      tensorLeft G
    have : HasBinaryBiproducts
        (SheafOfModules.{u} (ringCatSheaf R) ⥤ SheafOfModules.{u} (ringCatSheaf R)) :=
      HasBinaryBiproducts.of_hasBinaryProducts
    have : PreservesBinaryBiproducts (curriedTensor (SheafOfModules.{u} (ringCatSheaf R))) :=
      preservesBinaryBiproducts_of_preservesBiproducts _
    have e : tensorLeft (F ⊞ G) ≅ H₁ ⊞ H₂ :=
      (curriedTensor (SheafOfModules.{u} (ringCatSheaf R))).mapBiprod F G
    have eL : (pair H₁ H₂).flip ⋙ (evaluation _ _).obj ⟨WalkingPair.left⟩ ≅ H₁ :=
      flipCompEvaluation _ _
    have eR : (pair H₁ H₂).flip ⋙ (evaluation _ _).obj ⟨WalkingPair.right⟩ ≅ H₂ :=
      flipCompEvaluation _ _
    have hF₁ : PreservesFiniteLimits H₁ := hF.1
    have hF₂ : PreservesFiniteColimits H₁ := hF.2
    have hG₁ : PreservesFiniteLimits H₂ := hG.1
    have hG₂ : PreservesFiniteColimits H₂ := hG.2
    refine ⟨?_, ?_⟩
    · have : PreservesFiniteLimits (pair H₁ H₂).flip :=
        preservesFiniteLimits_of_evaluation _ (fun k => by
          rcases k with ⟨_ | _⟩
          · exact preservesFiniteLimits_of_natIso eL.symm
          · exact preservesFiniteLimits_of_natIso eR.symm)
      exact preservesFiniteLimits_of_natIso
        (e ≪≫ biprod.isoProd H₁ H₂ ≪≫ limitIsoFlipCompLim (pair H₁ H₂)).symm
    · have : PreservesFiniteColimits (pair H₁ H₂).flip :=
        preservesFiniteColimits_of_evaluation _ (fun k => by
          rcases k with ⟨_ | _⟩
          · exact preservesFiniteColimits_of_natIso eL.symm
          · exact preservesFiniteColimits_of_natIso eR.symm)
      exact preservesFiniteColimits_of_natIso
        (e ≪≫ biprod.isoCoprod H₁ H₂ ≪≫ colimitIsoFlipCompColim (pair H₁ H₂)).symm
  have cone_closed : ∀ {A B : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ}
      (f : A ⟶ B), CochainComplex.IsKFlat A → CochainComplex.IsKFlat B → (∀ k, Flat R (A.X k)) → (∀ k, Flat R (B.X k)) →
        CochainComplex.IsKFlat (CochainComplex.mappingCone f) ∧
          ∀ k, Flat R ((CochainComplex.mappingCone f).X k) := by
    intro A B f hA hB hA' hB'
    exact ⟨CochainComplex.isKFlat_mappingCone f, fun k =>
      flat_of_iso (homotopyCofiber.XIsoBiprod f k (k + 1) rfl).symm
        (flat_biprod (hA' (k + 1)) (hB' k))⟩
  have P_tri : ObjectProperty.IsTriangulated (C := HomotopyCategory
      (SheafOfModules.{u} (ringCatSheaf R)) (ComplexShape.up ℤ))
      (fun X => CochainComplex.IsKFlat X.as ∧ ∀ k, Flat R (X.as.X k)) := by
    set_option backward.defeqAttrib.useBackward true in
    set_option backward.isDefEq.respectTransparency false in
      let P : ObjectProperty (HomotopyCategory (SheafOfModules.{u} (ringCatSheaf R))
          (ComplexShape.up ℤ)) := fun X => CochainComplex.IsKFlat X.as ∧ ∀ k, Flat R (X.as.X k)
      have hS : P.IsStableUnderShift ℤ := ⟨fun n => ⟨fun X hX => by
        change CochainComplex.IsKFlat (X⟦n⟧).as ∧ ∀ k, Flat R ((X⟦n⟧).as.X k)
        rw [shift_as]
        exact ⟨(CochainComplex.isKFlat_shift_iff X.as n).2 hX.1, fun k => hX.2 (k + n)⟩⟩⟩
      have h3 : P.IsTriangulatedClosed₃ := ⟨fun T hT h₁ h₂ => by
        obtain ⟨f : T.obj₁.as ⟶ T.obj₂.as, hf⟩ :=
          (HomotopyCategory.quotient _ _).map_surjective T.mor₁
        refine ⟨_, ?_,
          ⟨Pretriangulated.Triangle.π₃.mapIso (Pretriangulated.isoTriangleOfIso₁₂ T _ hT
            (HomotopyCategory.mappingCone_triangleh_distinguished f)
            (Iso.refl _) (Iso.refl _) ?_)⟩⟩
        · exact cone_closed f h₁.1 h₂.1 h₁.2 h₂.2
        · simp [hf]⟩
      have hZ : P.ContainsZero := by
        open ZeroObject in obtain ⟨S⟩ := (FlatKResolution.exists R).1 0
        refine ⟨⟨_, ?_, cone_closed (𝟙 S.P) S.kFlat S.kFlat S.flat_terms S.flat_terms⟩⟩
        exact Pretriangulated.Triangle.isZero₃_of_isIso₁ _
          (HomotopyCategory.mappingCone_triangleh_distinguished (𝟙 S.P)) (by dsimp; infer_instance)
      exact { toIsTriangulatedClosed₂ := .of_isTriangulatedClosed₃ }
  refine ⟨fun X n h₁ h₂ => ?_, fun f => cone_closed f, fun {_} => ?_⟩
  · rw [shift_as]
    exact ⟨(CochainComplex.isKFlat_shift_iff X.as n).2 h₁, fun k => h₂ (k + n)⟩
  intro P
  have : P.IsTriangulated := P_tri
  let B := HomotopyCategory.subcategoryAcyclic (SheafOfModules.{u} (ringCatSheaf R))
  let W := HomotopyCategory.quasiIso (SheafOfModules.{u} (ringCatSheaf R)) (ComplexShape.up ℤ)
  have hW : W = B.trW := HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic _
  have hres : ∀ X, ∃ (Z : _) (q : Z ⟶ X), P Z ∧ B.trW q := by
    intro X
    obtain ⟨S⟩ := (FlatKResolution.exists R).1 X.as
    refine ⟨(HomotopyCategory.quotient _ _).obj S.P, (HomotopyCategory.quotient _ _).map S.toK,
      ⟨S.kFlat, S.flat_terms⟩, ?_⟩
    rw [← hW]
    exact (HomotopyCategory.quotient_map_mem_quasiIso_iff S.toK).2 S.quasi_iso
  have : P.IsVerdierLeftLocalizing B := (ObjectProperty.isVerdierLeftLocalizing_iff P B).2 <| by
    intro X Y s hY hs
    obtain ⟨Z, q, hZ, hq⟩ := hres X
    obtain ⟨T, hT, a, b, hTriangle⟩ := P.distinguished_cocone_triangle (q ≫ s) hZ hY
    have hB := (B.trW_iff_of_distinguished _ hTriangle).1 (B.trW.comp_mem _ _ hq hs)
    exact ⟨Z, q ≫ s, q, hZ, (ObjectProperty.trW_iff _ _).2 ⟨T, a, b, hTriangle, hT, hB⟩, rfl⟩
  let Φ := P.triangulatedLocalizerMorphism B
  have : Φ.HasLeftResolutions := fun X => by
    obtain ⟨Z, q, hZ, hq⟩ := hres X
    exact ⟨{ X₁ := ⟨Z, hZ⟩, w := q, hw := hq }⟩
  let Qh := DerivedCategory.Qh (C := SheafOfModules.{u} (ringCatSheaf R))
  have : Qh.IsLocalization B.trW := by
    rw [← hW]
    infer_instance
  have : (Φ.functor ⋙ Qh).EssSurj := Φ.essSurj_of_hasLeftResolutions Qh
  have hloc : (P.ι ⋙ Qh).IsLocalization (B.inverseImage P.ι).trW :=
    Φ.isLocalization_of_isLocalizedFullyFaithful (Functor.rightUnitor (P.ι ⋙ Qh)).symm
  change (P.ι ⋙ Qh).IsLocalization (W.inverseImage P.ι)
  rw [hW]
  have heq : (B.inverseImage P.ι).trW = B.trW.inverseImage P.ι := by
    ext X Y f
    exact B.inverseImage_trW_iff P.ι f
  rw [← heq]
  exact hloc

