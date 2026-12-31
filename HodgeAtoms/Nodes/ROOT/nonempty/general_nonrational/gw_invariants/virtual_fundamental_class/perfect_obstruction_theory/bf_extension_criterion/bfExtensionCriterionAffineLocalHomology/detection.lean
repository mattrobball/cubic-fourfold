module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bfExtensionCriterionAffineLocalHomology.coefficients
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category_public.dmStackQcohDerivedCategory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_transport
import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryHomology
import StacksFrontier.AlgebraicGeometry.Spaces.ModulePushforwardChartRestriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_affine_restrictions
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.DirectImageFullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
import Mathlib.CategoryTheory.Triangulated.Subcategory

public section

open CategoryTheory Category Limits Pretriangulated Triangulated DerivedCategory
open HodgeAtoms.Stack
open AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules
open Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

universe u

set_option hygiene false in
set_option quotPrecheck false in
local notation "Modules" X:max =>
  SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing
    (StackInGroupoids.toSchPseudofunctor X)))

local notation "SchemeDM" T:max =>
  algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

set_option quotPrecheck false in
local notation "EtaleRing" T:max =>
  ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)

/-- The cone of a morphism between nonpositive objects is at most -2 exactly
when the morphism is an isomorphism on H^0 and an epimorphism on H^-1. -/
theorem derivedCategory_isIso_homology_zero_and_epi_homology_neg_one_iff_isLE_neg_two
    {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (A B Z : DerivedCategory C) (f : A ⟶ B) (g : B ⟶ Z) (h : Z ⟶ A⟦(1 : ℤ)⟧)
    (hT : Triangle.mk f g h ∈ distTriang (DerivedCategory C))
    (hA : A.IsLE 0) (hB : B.IsLE 0) :
    (IsIso ((DerivedCategory.homologyFunctor C 0).map f) ∧
      Epi ((DerivedCategory.homologyFunctor C (-1)).map f)) ↔ Z.IsLE (-2) := by
  open Pretriangulated Triangulated in
  have hA1 : TStructure.t.IsLE (A⟦(1 : ℤ)⟧) (-1) :=
    TStructure.t.isLE_shift A 0 1 (-1) (by norm_num)
  have hA1' : TStructure.t.IsLE (A⟦(1 : ℤ)⟧) 0 :=
    TStructure.t.isLE_of_le _ (-1) 0 (by norm_num)
  have hZ0 : Z.IsLE 0 :=
    TStructure.t.isLE₂ _ (rot_of_distTriang _ hT) 0 hB hA1'
  have e₀ := DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff _ hT 0
  have m₀ := DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff _ hT (-1) 0
  have e₁ := DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff _ hT (-1)
  have eg₀ := DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff _ hT 0 1
  have eg₁ := DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff _ hT (-1) 0
  have d₀ : DerivedCategory.HomologySequence.δ (Triangle.mk f g h) 0 1 = 0 := by
    have hz : IsZero ((DerivedCategory.homologyFunctor C 1).obj A) :=
      DerivedCategory.isZero_of_isLE A 0 1 (by norm_num)
    exact hz.eq_zero_of_tgt _
  rw [DerivedCategory.isLE_iff]
  constructor
  · rintro ⟨hiso, hepi⟩
    intro i hi
    by_cases hi₀ : 0 < i
    · exact DerivedCategory.isZero_of_isLE Z 0 i hi₀
    · obtain rfl | rfl : i = 0 ∨ i = -1 := by omega
      · have hg : (DerivedCategory.homologyFunctor C 0).map g = 0 :=
          e₀.1 (show Epi ((DerivedCategory.homologyFunctor C 0).map f) from inferInstance)
        have hep : Epi ((DerivedCategory.homologyFunctor C 0).map g) := eg₀.2 d₀
        rw [hg] at hep
        exact IsZero.of_epi_zero ((DerivedCategory.homologyFunctor C 0).obj B) _
      · have hg : (DerivedCategory.homologyFunctor C (-1)).map g = 0 := e₁.1 hepi
        have hep : Epi ((DerivedCategory.homologyFunctor C (-1)).map g) :=
          eg₁.2 (m₀.1 (show Mono ((DerivedCategory.homologyFunctor C 0).map f) from inferInstance))
        rw [hg] at hep
        exact IsZero.of_epi_zero ((DerivedCategory.homologyFunctor C (-1)).obj B) _
  · intro hZi
    have z₀ := hZi 0 (by norm_num)
    have z₁ := hZi (-1) (by norm_num)
    have hep : Epi ((DerivedCategory.homologyFunctor C 0).map f) :=
      e₀.2 (z₀.eq_zero_of_tgt _)
    have hmono : Mono ((DerivedCategory.homologyFunctor C 0).map f) :=
      m₀.2 (z₁.eq_zero_of_src _)
    exact ⟨isIso_of_mono_of_epi _, e₁.2 (z₁.eq_zero_of_tgt _)⟩

/-- For a distinguished triangle `A → B → Z → A[1]` with `A` nonpositive, the
standard Hom conditions against all objects are equivalent to all maps out of
`Z` into the corresponding single-degree objects being zero. -/
theorem hom_conditions_iff_maps_from_cone_eq_zero
    {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (A B Z : DerivedCategory C) (f : A ⟶ B) (g : B ⟶ Z) (h : Z ⟶ A⟦(1 : ℤ)⟧)
    (hT : Triangle.mk f g h ∈ distTriang (DerivedCategory C))
    (hA : A.IsLE 0) :
    (∀ J : C, Function.Bijective (fun m : B ⟶ (DerivedCategory.singleFunctor C 0).obj J => f ≫ m) ∧
      Function.Injective (fun m : B ⟶ ((DerivedCategory.singleFunctor C 0).obj J)⟦(1 : ℤ)⟧ => f ≫ m)) ↔
    (∀ J : C, (∀ φ : Z ⟶ (DerivedCategory.singleFunctor C 0).obj J, φ = 0) ∧
      (∀ φ : Z ⟶ ((DerivedCategory.singleFunctor C 0).obj J)⟦(1 : ℤ)⟧, φ = 0)) := by
  open Pretriangulated Triangulated in
  have hA1 : TStructure.t.IsLE (A⟦(1 : ℤ)⟧) (-1) :=
    TStructure.t.isLE_shift A 0 1 (-1) (by norm_num)
  constructor
  · intro hJ J
    obtain ⟨⟨hinj₀, hsurj₀⟩, hinj₁⟩ := hJ J
    have hfg : f ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hT
    have hg₀ : ∀ φ : Z ⟶ (DerivedCategory.singleFunctor C 0).obj J, g ≫ φ = 0 := fun φ =>
      hinj₀ (by simp only [comp_zero, ← assoc, hfg, zero_comp])
    have hg₁ : ∀ φ : Z ⟶ ((DerivedCategory.singleFunctor C 0).obj J)⟦(1 : ℤ)⟧,
        g ≫ φ = 0 := fun φ =>
      hinj₁ (by simp only [comp_zero, ← assoc, hfg, zero_comp])
    refine ⟨fun φ => ?_, fun φ => ?_⟩
    · obtain ⟨ψ, hψ⟩ := Triangle.yoneda_exact₃ (Triangle.mk f g h) hT φ (hg₀ φ)
      rw [hψ, TStructure.t.zero_of_isLE_of_isGE ψ (-1) 0 (by norm_num) hA1 inferInstance,
        comp_zero]
    · obtain ⟨ψ, hψ⟩ := Triangle.yoneda_exact₃ (Triangle.mk f g h) hT φ (hg₁ φ)
      obtain ⟨β, hβ⟩ := hsurj₀ ((shiftFunctor _ (1 : ℤ)).preimage ψ)
      have hψ' : ψ = f⟦(1 : ℤ)⟧' ≫ β⟦(1 : ℤ)⟧' := by
        rw [← Functor.map_comp]
        exact ((shiftFunctor _ (1 : ℤ)).map_preimage ψ).symm.trans (by rw [← hβ])
      have h₃ : h ≫ f⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
      rw [hψ, hψ']
      dsimp
      rw [← assoc, h₃, zero_comp]
  · intro hv J
    have hinj : ∀ {W : DerivedCategory C}, (∀ φ : Z ⟶ W, φ = 0) →
        Function.Injective (fun β : B ⟶ W => f ≫ β) := by
      intro W hW β₁ β₂ hβ
      dsimp at hβ
      rw [← sub_eq_zero] at hβ ⊢
      obtain ⟨ψ, hψ⟩ := Triangle.yoneda_exact₂ (Triangle.mk f g h) hT (β₁ - β₂)
        (by simpa [Preadditive.comp_sub])
      rw [hψ, hW ψ, comp_zero]
    have hZ' : ∀ φ : Z⟦(-1 : ℤ)⟧ ⟶ (DerivedCategory.singleFunctor C 0).obj J, φ = 0 := by
      intro φ
      apply (shiftFunctor _ (1 : ℤ)).map_injective
      rw [Functor.map_zero]
      refine (cancel_epi ((shiftFunctorCompIsoId (DerivedCategory C)
        (-1 : ℤ) 1 (by norm_num)).inv.app Z)).1 ?_
      rw [comp_zero]
      exact (hv J).2 _
    refine ⟨⟨hinj (hv J).1, fun α => ?_⟩, hinj (hv J).2⟩
    obtain ⟨ψ, hψ⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ hT) α (hZ' _)
    exact ⟨ψ, hψ.symm⟩

/-- The forward direction of `hom_conditions_iff_maps_from_cone_eq_zero`, for a
single test object. -/
theorem maps_from_cone_eq_zero_of_hom_conditions
    {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (A B Z : DerivedCategory C) (f : A ⟶ B) (g : B ⟶ Z) (h : Z ⟶ A⟦(1 : ℤ)⟧)
    (hT : Triangle.mk f g h ∈ distTriang (DerivedCategory C))
    (hA : A.IsLE 0) (J : C)
    (hJ : Function.Bijective (fun m : B ⟶ (DerivedCategory.singleFunctor C 0).obj J => f ≫ m) ∧
      Function.Injective (fun m : B ⟶ ((DerivedCategory.singleFunctor C 0).obj J)⟦(1 : ℤ)⟧ => f ≫ m)) :
    (∀ φ : Z ⟶ (DerivedCategory.singleFunctor C 0).obj J, φ = 0) ∧
      (∀ φ : Z ⟶ ((DerivedCategory.singleFunctor C 0).obj J)⟦(1 : ℤ)⟧, φ = 0) := by
  open Pretriangulated Triangulated in
  have hA1 : TStructure.t.IsLE (A⟦(1 : ℤ)⟧) (-1) :=
    TStructure.t.isLE_shift A 0 1 (-1) (by norm_num)
  obtain ⟨⟨hinj₀, hsurj₀⟩, hinj₁⟩ := hJ
  have hfg : f ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hT
  have hg₀ : ∀ φ : Z ⟶ (DerivedCategory.singleFunctor C 0).obj J, g ≫ φ = 0 := fun φ =>
    hinj₀ (by simp only [comp_zero, ← assoc, hfg, zero_comp])
  have hg₁ : ∀ φ : Z ⟶ ((DerivedCategory.singleFunctor C 0).obj J)⟦(1 : ℤ)⟧,
      g ≫ φ = 0 := fun φ =>
    hinj₁ (by simp only [comp_zero, ← assoc, hfg, zero_comp])
  refine ⟨fun φ => ?_, fun φ => ?_⟩
  · obtain ⟨ψ, hψ⟩ := Triangle.yoneda_exact₃ (Triangle.mk f g h) hT φ (hg₀ φ)
    rw [hψ, TStructure.t.zero_of_isLE_of_isGE ψ (-1) 0 (by norm_num) hA1 inferInstance,
      comp_zero]
  · obtain ⟨ψ, hψ⟩ := Triangle.yoneda_exact₃ (Triangle.mk f g h) hT φ (hg₁ φ)
    obtain ⟨β, hβ⟩ := hsurj₀ ((shiftFunctor _ (1 : ℤ)).preimage ψ)
    have hψ' : ψ = f⟦(1 : ℤ)⟧' ≫ β⟦(1 : ℤ)⟧' := by
      rw [← Functor.map_comp]
      exact ((shiftFunctor _ (1 : ℤ)).map_preimage ψ).symm.trans (by rw [← hβ])
    have h₃ : h ≫ f⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
    rw [hψ, hψ']
    dsimp
    rw [← assoc, h₃, zero_comp]

/-- For an object `X` of cohomological amplitude at most `n`, there is a
canonical morphism to the single-degree object of `H^n(X)` which induces a
bijection on maps into every object of amplitude at least `n`. -/
theorem exists_canonical_map_homology_of_isLE
    {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (X : DerivedCategory C) (n : ℤ) (hX : X.IsLE n) :
    ∃ u : X ⟶ (DerivedCategory.singleFunctor C n).obj
        ((DerivedCategory.homologyFunctor C n).obj X),
      ∀ (W : DerivedCategory C), W.IsGE n →
        Function.Bijective (fun (f : (DerivedCategory.singleFunctor C n).obj
          ((DerivedCategory.homologyFunctor C n).obj X) ⟶ W) => u ≫ f) := by
  open Pretriangulated Triangulated in
  let T := DerivedCategory.TStructure.t (C := C)
  let H := DerivedCategory.homologyFunctor C n
  obtain ⟨X', Y', hX', hY', a, b, c, hT'⟩ := T.exists_triangle X (n - 1) n (by omega)
  rw [TStructure.le_iff_isLE] at hX'
  rw [TStructure.ge_iff_isGE] at hY'
  haveI h1 : T.IsLE (X'⟦(1 : ℤ)⟧) (n - 2) :=
    T.isLE_shift X' (n - 1) 1 (n - 2) (by omega)
  have h1' : T.IsLE (X'⟦(1 : ℤ)⟧) n := T.isLE_of_le _ (n - 2) n (by omega)
  have hYle : T.IsLE Y' n :=
    T.isLE₂ _ (rot_of_distTriang _ hT') n hX h1'
  haveI : Y'.IsGE n := hY'
  haveI : Y'.IsLE n := hYle
  obtain ⟨Y, ⟨eY⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE Y' n
  have hb : IsIso (H.map b) := by
    have hX'zero : IsZero (H.obj X') :=
      DerivedCategory.isZero_of_isLE X' (n - 1) n (by omega)
    have hX'1zero : IsZero ((DerivedCategory.homologyFunctor C (n + 1)).obj X') :=
      DerivedCategory.isZero_of_isLE X' (n - 1) (n + 1) (by omega)
    have hmono : Mono (H.map b) :=
      (DerivedCategory.HomologySequence.exact₂ (Triangle.mk a b c) hT' n).mono_g
        (hX'zero.eq_zero_of_src _)
    have hepi : Epi (H.map b) :=
      (DerivedCategory.HomologySequence.exact₃ (Triangle.mk a b c) hT' n (n + 1) (by omega)).epi_f
        (hX'1zero.eq_zero_of_tgt _)
    haveI : Mono (H.map b) := hmono
    haveI : Epi (H.map b) := hepi
    exact isIso_of_mono_of_epi _
  let isoH : H.obj X ≅ Y :=
    asIso (H.map b) ≪≫ H.mapIso eY ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso C n).app Y
  let sIso := (DerivedCategory.singleFunctor C n).mapIso isoH.symm
  refine ⟨b ≫ eY.hom ≫ sIso.hom, ?_⟩
  intro W hW
  have hbBij : Function.Bijective (fun f : Y' ⟶ W => b ≫ f) := by
    constructor
    · intro f₁ f₂ hf
      have hsub : (f₁ - f₂) = 0 := by
        have hf' : b ≫ f₁ = b ≫ f₂ := hf
        obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ (Triangle.mk a b c) hT' (f₁ - f₂) (by
          change b ≫ (f₁ - f₂) = 0
          rw [Preadditive.comp_sub, hf', sub_self])
        let g' : X'⟦(1 : ℤ)⟧ ⟶ W := g
        have hg'0 : g' = 0 := T.zero g' (n - 2) n (by omega)
        have hg0 : g = 0 := hg'0
        rw [hg, hg0, comp_zero]
      exact sub_eq_zero.mp hsub
    · intro f
      have haf : a ≫ f = 0 := by
        haveI : T.IsLE X' (n - 1) := hX'
        exact T.zero (a ≫ f) (n - 1) n (by omega)
      obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ (Triangle.mk a b c) hT' f haf
      exact ⟨g, hg.symm⟩
  have h1Bij : Function.Bijective
      (fun f : (DerivedCategory.singleFunctor C n).obj Y ⟶ W => eY.hom ≫ f) := by
    constructor
    · intro f₁ f₂ hf
      exact (cancel_epi eY.hom).mp hf
    · intro f
      exact ⟨eY.inv ≫ f, by simp⟩
  have h2Bij : Function.Bijective
      (fun f : (DerivedCategory.singleFunctor C n).obj (H.obj X) ⟶ W => sIso.hom ≫ f) := by
    constructor
    · intro f₁ f₂ hf
      exact (cancel_epi sIso.hom).mp hf
    · intro f
      exact ⟨sIso.inv ≫ f, by simp⟩
  have hcomp : Function.Bijective
      ((fun f : Y' ⟶ W => b ≫ f) ∘
        ((fun f : (DerivedCategory.singleFunctor C n).obj Y ⟶ W => eY.hom ≫ f) ∘
          (fun f : (DerivedCategory.singleFunctor C n).obj (H.obj X) ⟶ W => sIso.hom ≫ f))) :=
    hbBij.comp (h1Bij.comp h2Bij)
  simpa [Function.comp_def, Category.assoc] using hcomp

/-- The cohomology sheaves in degrees 0 and -1 of the cone of a morphism
between nonpositive objects with quasi-coherent cohomology are quasi-coherent. -/
theorem isQuasicoherent_homology_cone
    {T : Scheme.{u}} [IsAffine T]
    [HasDerivedCategory.{u + 1} (Modules (schemeStack T))]
    (A B Z : DerivedCategory (Modules (schemeStack T)))
    (f : A ⟶ B) (g : B ⟶ Z) (h : Z ⟶ A⟦(1 : ℤ)⟧)
    (hT : Triangle.mk f g h ∈ distTriang (DerivedCategory (Modules (schemeStack T))))
    (hA : ∀ i : ℤ, 0 < i → IsZero ((DerivedCategory.homologyFunctor _ i).obj A))
    (hB : ∀ i : ℤ, 0 < i → IsZero ((DerivedCategory.homologyFunctor _ i).obj B))
    (hAqc : ∀ i : ℤ, SheafOfModules.isQuasicoherent (EtaleRing T)
      ((DerivedCategory.homologyFunctor _ i).obj A))
    (hBqc : ∀ i : ℤ, SheafOfModules.isQuasicoherent (EtaleRing T)
      ((DerivedCategory.homologyFunctor _ i).obj B)) :
    SheafOfModules.isQuasicoherent (EtaleRing T)
        ((DerivedCategory.homologyFunctor _ 0).obj Z) ∧
      SheafOfModules.isQuasicoherent (EtaleRing T)
        ((DerivedCategory.homologyFunctor _ (-1)).obj Z) := by
  classical
  let X := schemeStack T
  let hX : IsDeligneMumford X := SchemeDM T
  let C_S := Modules X
  let C_R := SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor)
  let c := structureSheafComparison X
  let F : C_S ⥤ C_R := SheafOfModules.restrictScalars c.symm.hom
  haveI : F.IsEquivalence := Stacks.SheafOfModules.RestrictScalars.isEquivalence c.symm.hom
  haveI : F.IsRightAdjoint := Functor.isRightAdjoint_of_isEquivalence (F := F)
  haveI : F.IsLeftAdjoint := Functor.isLeftAdjoint_of_isEquivalence (F := F)
  haveI hFLim : PreservesLimits F :=
    (Adjunction.ofIsRightAdjoint F).rightAdjoint_preservesLimits
  haveI hFColim : PreservesColimits F :=
    (Adjunction.ofIsLeftAdjoint F).leftAdjoint_preservesColimits
  haveI hFFinLim : PreservesFiniteLimits F :=
    Limits.PreservesLimitsOfSize.preservesFiniteLimits F
  haveI hFFinColim : PreservesFiniteColimits F :=
    Limits.PreservesColimitsOfSize.preservesFiniteColimits F
  letI instR := HasDerivedCategory.standard (C := C_R)
  let FD := F.mapDerivedCategory
  let A_R := FD.obj A
  let B_R := FD.obj B
  let Z_R := FD.obj Z
  have hqcA : (qcDerivedSubcategory X.toSchPseudofunctor) A_R := by
    intro i
    have h1 : (DerivedCategory.homologyFunctor C_R i).obj A_R ≅
        F.obj ((DerivedCategory.homologyFunctor C_S i).obj A) :=
      (Stacks.CategoryTheory.Functor.mapDerivedCategoryHomologyIso F i).app A
    have h2 : (SheafOfModules.isQuasicoherent (structureSheaf X.toSchPseudofunctor))
        (F.obj ((DerivedCategory.homologyFunctor C_S i).obj A)) :=
      isQuasicoherent_restrictScalars_of_iso c.symm (hAqc i)
    exact ObjectProperty.IsClosedUnderIsomorphisms.of_iso h1.symm h2
  have hqcB : (qcDerivedSubcategory X.toSchPseudofunctor) B_R := by
    intro i
    have h1 : (DerivedCategory.homologyFunctor C_R i).obj B_R ≅
        F.obj ((DerivedCategory.homologyFunctor C_S i).obj B) :=
      (Stacks.CategoryTheory.Functor.mapDerivedCategoryHomologyIso F i).app B
    have h2 : (SheafOfModules.isQuasicoherent (structureSheaf X.toSchPseudofunctor))
        (F.obj ((DerivedCategory.homologyFunctor C_S i).obj B)) :=
      isQuasicoherent_restrictScalars_of_iso c.symm (hBqc i)
    exact ObjectProperty.IsClosedUnderIsomorphisms.of_iso h1.symm h2
  have htri := derivedSubcategory_properties X hX
  let P := qcDerivedSubcategory X.toSchPseudofunctor
  haveI hPiso : P.IsClosedUnderIsomorphisms := htri.1
  haveI hPtri : P.IsTriangulated := htri.2.1
  have hTmap : FD.mapTriangle.obj (Triangle.mk f g h) ∈
      distTriang (DerivedCategory C_R) :=
    FD.map_distinguished (Triangle.mk f g h) hT
  have hAshift : P (A_R⟦(1 : ℤ)⟧) :=
    (ObjectProperty.prop_shift_iff_of_isStableUnderShift (P := P) A_R 1).2 hqcA
  have hZqc : P Z_R := by
    have h := ObjectProperty.ext_of_isTriangulatedClosed₂
      (P := P) (FD.mapTriangle.obj (Triangle.mk f g h)).rotate
      (rot_of_distTriang _ hTmap) hqcB hAshift
    simpa [P, Triangle.rotate_obj₂, A_R, B_R, Z_R] using h
  have h0 : SheafOfModules.isQuasicoherent (EtaleRing T)
      ((DerivedCategory.homologyFunctor C_S 0).obj Z) := by
    have hR : (SheafOfModules.isQuasicoherent (structureSheaf X.toSchPseudofunctor))
        ((DerivedCategory.homologyFunctor C_R 0).obj Z_R) := hZqc 0
    have h1 : (DerivedCategory.homologyFunctor C_R 0).obj Z_R ≅
        F.obj ((DerivedCategory.homologyFunctor C_S 0).obj Z) :=
      (Stacks.CategoryTheory.Functor.mapDerivedCategoryHomologyIso F 0).app Z
    have hFqc : (SheafOfModules.isQuasicoherent (structureSheaf X.toSchPseudofunctor))
        (F.obj ((DerivedCategory.homologyFunctor C_S 0).obj Z)) :=
      ObjectProperty.IsClosedUnderIsomorphisms.of_iso h1 hR
    -- transport quasi-coherence back along the restriction equivalence
    have hc : (SheafOfModules.restrictScalars c.hom).obj
        (F.obj ((DerivedCategory.homologyFunctor C_S 0).obj Z)) |>.IsQuasicoherent :=
      isQuasicoherent_restrictScalars_of_iso c hFqc
    have hcomp : (SheafOfModules.restrictScalars c.symm.hom ⋙
        SheafOfModules.restrictScalars c.hom) = 𝟭 _ := by
      rw [Stacks.SheafOfModules.restrictScalars_comp]
      simp only [Iso.symm_hom, Iso.hom_inv_id]
      rfl
    have e : (SheafOfModules.restrictScalars c.hom).obj
        (F.obj ((DerivedCategory.homologyFunctor C_S 0).obj Z)) ≅
        (DerivedCategory.homologyFunctor C_S 0).obj Z :=
      eqToIso (congrArg (fun G : C_S ⥤ C_S => G.obj
        ((DerivedCategory.homologyFunctor C_S 0).obj Z)) hcomp)
    exact ObjectProperty.IsClosedUnderIsomorphisms.of_iso e hc
  have hm1 : SheafOfModules.isQuasicoherent (EtaleRing T)
      ((DerivedCategory.homologyFunctor C_S (-1)).obj Z) := by
    have hR : (SheafOfModules.isQuasicoherent (structureSheaf X.toSchPseudofunctor))
        ((DerivedCategory.homologyFunctor C_R (-1)).obj Z_R) := hZqc (-1)
    have h1 : (DerivedCategory.homologyFunctor C_R (-1)).obj Z_R ≅
        F.obj ((DerivedCategory.homologyFunctor C_S (-1)).obj Z) :=
      (Stacks.CategoryTheory.Functor.mapDerivedCategoryHomologyIso F (-1)).app Z
    have hFqc : (SheafOfModules.isQuasicoherent (structureSheaf X.toSchPseudofunctor))
        (F.obj ((DerivedCategory.homologyFunctor C_S (-1)).obj Z)) :=
      ObjectProperty.IsClosedUnderIsomorphisms.of_iso h1 hR
    have hc : (SheafOfModules.restrictScalars c.hom).obj
        (F.obj ((DerivedCategory.homologyFunctor C_S (-1)).obj Z)) |>.IsQuasicoherent :=
      isQuasicoherent_restrictScalars_of_iso c hFqc
    have hcomp : (SheafOfModules.restrictScalars c.symm.hom ⋙
        SheafOfModules.restrictScalars c.hom) = 𝟭 _ := by
      rw [Stacks.SheafOfModules.restrictScalars_comp]
      simp only [Iso.symm_hom, Iso.hom_inv_id]
      rfl
    have e : (SheafOfModules.restrictScalars c.hom).obj
        (F.obj ((DerivedCategory.homologyFunctor C_S (-1)).obj Z)) ≅
        (DerivedCategory.homologyFunctor C_S (-1)).obj Z :=
      eqToIso (congrArg (fun G : C_S ⥤ C_S => G.obj
        ((DerivedCategory.homologyFunctor C_S (-1)).obj Z)) hcomp)
    exact ObjectProperty.IsClosedUnderIsomorphisms.of_iso e hc
  exact ⟨h0, hm1⟩

/-- Homological detection of the degree-zero isomorphism and degree
minus-one epimorphism from bijectivity and injectivity against associated
quasi-coherent coefficients. -/
theorem isIso_homology_zero_and_epi_homology_neg_one_of_etaleAssociated
    {T : Scheme.{u}} [IsAffine T] (R : CommRingCat.{u}) (eT : T ≅ Spec R)
    [HasDerivedCategory.{u + 1} (Modules (schemeStack T))]
    (A B : DerivedCategory (Modules (schemeStack T)))
    (hA : ∀ i : ℤ, 0 < i → CategoryTheory.Limits.IsZero ((DerivedCategory.homologyFunctor _ i).obj A))
    (hB : ∀ i : ℤ, 0 < i → CategoryTheory.Limits.IsZero ((DerivedCategory.homologyFunctor _ i).obj B))
    (hAqc : ∀ i : ℤ, SheafOfModules.isQuasicoherent (EtaleRing T)
      ((DerivedCategory.homologyFunctor _ i).obj A))
    (hBqc : ∀ i : ℤ, SheafOfModules.isQuasicoherent (EtaleRing T)
      ((DerivedCategory.homologyFunctor _ i).obj B))
    (f : A ⟶ B)
    (h : ∀ J : ModuleCat.{u} R,
      Function.Bijective
          (fun g : B ⟶ (DerivedCategory.singleFunctor _ 0).obj
            ((SheafOfModules.restrictScalars
              (structureSheafComparison (schemeStack T)).hom).obj
              ((etaleAssociatedModuleFunctor R T eT).obj J)) => f ≫ g) ∧
        Function.Injective
          (fun g : B ⟶ ((DerivedCategory.singleFunctor _ 0).obj
            ((SheafOfModules.restrictScalars
              (structureSheafComparison (schemeStack T)).hom).obj
              ((etaleAssociatedModuleFunctor R T eT).obj J)))⟦(1 : ℤ)⟧ => f ≫ g)) :
    IsIso ((DerivedCategory.homologyFunctor _ 0).map f) ∧
      Epi ((DerivedCategory.homologyFunctor _ (-1)).map f) := by
  classical
  let C_S := Modules (schemeStack T)
  let c := structureSheafComparison (schemeStack T)
  let Csmall : ModuleCat.{u} R → C_S := fun J =>
    (SheafOfModules.restrictScalars c.hom).obj
      ((etaleAssociatedModuleFunctor.{u, u} R T eT).obj J)
  let Clarge : ModuleCat.{u + 1} R → C_S := fun M =>
    (SheafOfModules.restrictScalars c.hom).obj
      ((etaleAssociatedModuleFunctor.{u, u + 1} R T eT).obj M)
  have hA' : A.IsLE 0 := (DerivedCategory.isLE_iff A 0).2 hA
  have hB' : B.IsLE 0 := (DerivedCategory.isLE_iff B 0).2 hB
  obtain ⟨Z, g, h₀, hT⟩ := Pretriangulated.distinguished_cocone_triangle f
  have hZvanishSmall : ∀ J : ModuleCat.{u} R,
      (∀ φ : Z ⟶ (DerivedCategory.singleFunctor C_S 0).obj (Csmall J), φ = 0) ∧
        (∀ φ : Z ⟶ ((DerivedCategory.singleFunctor C_S 0).obj (Csmall J))⟦(1 : ℤ)⟧, φ = 0) := by
    intro J
    exact maps_from_cone_eq_zero_of_hom_conditions A B Z f g h₀ hT hA' (Csmall J) (h J)
  obtain ⟨hH0qc, hHm1qc⟩ :=
    isQuasicoherent_homology_cone A B Z f g h₀ hT hA hB hAqc hBqc
  haveI hA_shift : DerivedCategory.TStructure.t.IsLE (A⟦(1 : ℤ)⟧) (-1) :=
    DerivedCategory.TStructure.t.isLE_shift A 0 1 (-1) (by norm_num)
  have hA_shift' : DerivedCategory.TStructure.t.IsLE (A⟦(1 : ℤ)⟧) 0 :=
    DerivedCategory.TStructure.t.isLE_of_le _ (-1) 0 (by norm_num)
  have hZ0 : Z.IsLE 0 :=
    DerivedCategory.TStructure.t.isLE₂ _ (Pretriangulated.rot_of_distTriang _ hT) 0 hB' hA_shift'
  -- H^0(Z) = 0
  obtain ⟨M, ⟨eM⟩⟩ := exists_iso_etaleAssociated_of_isQuasicoherent R eT
    ((DerivedCategory.homologyFunctor C_S 0).obj Z) hH0qc
  obtain ⟨u0, hu0⟩ := exists_canonical_map_homology_of_isLE Z 0 hZ0
  have hCMsmall : ∀ (J : ModuleCat.{u} R), ∀ φ : Clarge M ⟶ Csmall J, φ = 0 := by
    intro J φ
    have hW : ((DerivedCategory.singleFunctor C_S 0).obj (Csmall J)).IsGE 0 := inferInstance
    have hz := (hZvanishSmall J).1
      (u0 ≫ (DerivedCategory.singleFunctor C_S 0).map (eM.hom ≫ φ))
    have hg : (DerivedCategory.singleFunctor C_S 0).map (eM.hom ≫ φ) = 0 :=
      (hu0 _ hW).1 (by
        change u0 ≫ (DerivedCategory.singleFunctor C_S 0).map (eM.hom ≫ φ) = u0 ≫ 0
        rw [hz, Limits.comp_zero])
    have hcomp : eM.hom ≫ φ = 0 :=
      (DerivedCategory.singleFunctor C_S 0).map_injective (by simpa using hg)
    have h2 := congrArg (fun ψ => eM.inv ≫ ψ) hcomp
    simpa only [← Category.assoc, eM.inv_hom_id, Category.id_comp,
      Category.comp_id, Limits.comp_zero] using h2
  haveI : (etaleAssociatedModuleFunctor.{u, u + 1} R T eT).PreservesZeroMorphisms :=
    etaleAssociatedModuleFunctor_preservesZeroMorphisms R T eT
  have hMzero : IsZero M := by
    apply moduleCat_isZero_of_forall_small_hom_zero M
    intro J f
    let fL : (M : Type (u + 1)) →ₗ[R] ULift.{u + 1} J :=
      { toFun := fun m => ULift.up (f m)
        map_add' := fun a b => by
          apply ULift.ext
          simp [map_add]
        map_smul' := fun r m => by
          apply ULift.ext
          simp [map_smul] }
    let f' : M ⟶ ModuleCat.of R (ULift.{u + 1} J) := ModuleCat.ofHom fL
    obtain ⟨eJ⟩ := etaleAssociatedModuleFunctor_obj_iso_ulift R T eT J
    let eJ' : Csmall J ≅ Clarge (ModuleCat.of R (ULift.{u + 1} J)) :=
      (SheafOfModules.restrictScalars c.hom).mapIso eJ
    have hzero : (SheafOfModules.restrictScalars c.hom).map
        ((etaleAssociatedModuleFunctor.{u, u + 1} R T eT).map f') = 0 := by
      have h1 : ((SheafOfModules.restrictScalars c.hom).map
          ((etaleAssociatedModuleFunctor.{u, u + 1} R T eT).map f')) ≫ eJ'.inv = 0 :=
        hCMsmall J _
      have h2 := congrArg (fun ψ => ψ ≫ eJ'.hom) h1
      simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
        Limits.zero_comp] using h2
    haveI : (SheafOfModules.restrictScalars c.hom).Faithful :=
      Functor.IsEquivalence.faithful (F := SheafOfModules.restrictScalars c.hom)
    have hassoc0 : (etaleAssociatedModuleFunctor.{u, u + 1} R T eT).map f' = 0 :=
      (SheafOfModules.restrictScalars c.hom).map_injective (by
        rw [hzero, Functor.map_zero])
    haveI : (etaleAssociatedModuleFunctor.{u, u + 1} R T eT).Faithful :=
      etaleAssociatedModuleFunctor_faithful R eT
    have hf'0 : f' = 0 :=
      (etaleAssociatedModuleFunctor.{u, u + 1} R T eT).map_injective (by
        rw [hassoc0, Functor.map_zero])
    apply LinearMap.ext
    intro m
    have hm : fL m = 0 := by
      have h3 := congrArg (fun (ψ : M ⟶ ModuleCat.of R (ULift.{u + 1} J)) => ψ.hom m) hf'0
      simpa [f', ModuleCat.ofHom] using h3
    simpa [fL] using congrArg ULift.down hm
  have hCMzero : IsZero (Clarge M) :=
    Functor.map_isZero (etaleAssociatedModuleFunctor.{u, u + 1} R T eT ⋙
      SheafOfModules.restrictScalars c.hom) hMzero
  have hH0zero : IsZero ((DerivedCategory.homologyFunctor C_S 0).obj Z) :=
    hCMzero.of_iso eM
  have hZm1 : Z.IsLE (-1) := by
    rw [DerivedCategory.isLE_iff]
    intro i hi
    by_cases h0 : i = 0
    · subst h0
      exact hH0zero
    · have hpos : 0 < i := by omega
      exact DerivedCategory.isZero_of_isLE Z 0 i hpos
  -- H^-1(Z) = 0
  obtain ⟨M1, ⟨eM1⟩⟩ := exists_iso_etaleAssociated_of_isQuasicoherent R eT
    ((DerivedCategory.homologyFunctor C_S (-1)).obj Z) hHm1qc
  obtain ⟨um1, hum1⟩ := exists_canonical_map_homology_of_isLE Z (-1) hZm1
  have hCM1small : ∀ (J : ModuleCat.{u} R), ∀ φ : Clarge M1 ⟶ Csmall J, φ = 0 := by
    intro J φ
    let sh := (DerivedCategory.singleFunctors C_S).shiftIso 1 (-1) 0 (by norm_num)
    let W := ((DerivedCategory.singleFunctor C_S 0).obj (Csmall J))⟦(1 : ℤ)⟧
    have hW : W.IsGE (-1) :=
      DerivedCategory.TStructure.t.isGE_shift _ 0 1 (-1) (by norm_num)
    have hz : um1 ≫ ((DerivedCategory.singleFunctor C_S (-1)).map (eM1.hom ≫ φ) ≫
        sh.inv.app (Csmall J)) = 0 :=
      (hZvanishSmall J).2 _
    have hg : ((DerivedCategory.singleFunctor C_S (-1)).map (eM1.hom ≫ φ) ≫
        sh.inv.app (Csmall J)) = 0 :=
      (hum1 W hW).1 (by
        change um1 ≫ ((DerivedCategory.singleFunctor C_S (-1)).map (eM1.hom ≫ φ) ≫
          sh.inv.app (Csmall J)) = um1 ≫ 0
        rw [hz, Limits.comp_zero])
    have hcomp : (DerivedCategory.singleFunctor C_S (-1)).map (eM1.hom ≫ φ) = 0 := by
      have h2 := congrArg (fun ψ => ψ ≫ sh.hom.app (Csmall J)) hg
      simpa only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id,
        Limits.zero_comp] using h2
    have hcomp' : eM1.hom ≫ φ = 0 :=
      (DerivedCategory.singleFunctor C_S (-1)).map_injective (by simpa using hcomp)
    have h2 := congrArg (fun ψ => eM1.inv ≫ ψ) hcomp'
    simpa only [← Category.assoc, eM1.inv_hom_id, Category.id_comp,
      Category.comp_id, Limits.comp_zero] using h2
  haveI : (etaleAssociatedModuleFunctor.{u, u + 1} R T eT).PreservesZeroMorphisms :=
    etaleAssociatedModuleFunctor_preservesZeroMorphisms R T eT
  have hM1zero : IsZero M1 := by
    apply moduleCat_isZero_of_forall_small_hom_zero M1
    intro J f
    let fL : (M1 : Type (u + 1)) →ₗ[R] ULift.{u + 1} J :=
      { toFun := fun m => ULift.up (f m)
        map_add' := fun a b => by
          apply ULift.ext
          simp [map_add]
        map_smul' := fun r m => by
          apply ULift.ext
          simp [map_smul] }
    let f' : M1 ⟶ ModuleCat.of R (ULift.{u + 1} J) := ModuleCat.ofHom fL
    obtain ⟨eJ⟩ := etaleAssociatedModuleFunctor_obj_iso_ulift R T eT J
    let eJ' : Csmall J ≅ Clarge (ModuleCat.of R (ULift.{u + 1} J)) :=
      (SheafOfModules.restrictScalars c.hom).mapIso eJ
    have hzero : (SheafOfModules.restrictScalars c.hom).map
        ((etaleAssociatedModuleFunctor.{u, u + 1} R T eT).map f') = 0 := by
      have h1 : ((SheafOfModules.restrictScalars c.hom).map
          ((etaleAssociatedModuleFunctor.{u, u + 1} R T eT).map f')) ≫ eJ'.inv = 0 :=
        hCM1small J _
      have h2 := congrArg (fun ψ => ψ ≫ eJ'.hom) h1
      simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
        Limits.zero_comp] using h2
    haveI : (SheafOfModules.restrictScalars c.hom).Faithful :=
      Functor.IsEquivalence.faithful (F := SheafOfModules.restrictScalars c.hom)
    have hassoc0 : (etaleAssociatedModuleFunctor.{u, u + 1} R T eT).map f' = 0 :=
      (SheafOfModules.restrictScalars c.hom).map_injective (by
        rw [hzero, Functor.map_zero])
    haveI : (etaleAssociatedModuleFunctor.{u, u + 1} R T eT).Faithful :=
      etaleAssociatedModuleFunctor_faithful R eT
    have hf'0 : f' = 0 :=
      (etaleAssociatedModuleFunctor.{u, u + 1} R T eT).map_injective (by
        rw [hassoc0, Functor.map_zero])
    apply LinearMap.ext
    intro m
    have hm : fL m = 0 := by
      have h3 := congrArg (fun (ψ : M1 ⟶ ModuleCat.of R (ULift.{u + 1} J)) => ψ.hom m) hf'0
      simpa [f', ModuleCat.ofHom] using h3
    simpa [fL] using congrArg ULift.down hm
  have hCM1zero : IsZero (Clarge M1) :=
    Functor.map_isZero (etaleAssociatedModuleFunctor.{u, u + 1} R T eT ⋙
      SheafOfModules.restrictScalars c.hom) hM1zero
  have hHm1zero : IsZero ((DerivedCategory.homologyFunctor C_S (-1)).obj Z) :=
    hCM1zero.of_iso eM1
  have hZm2 : Z.IsLE (-2) := by
    rw [DerivedCategory.isLE_iff]
    intro i hi
    by_cases hneg1 : i = -1
    · subst hneg1
      exact hHm1zero
    · have hgt : -1 < i := by omega
      rw [DerivedCategory.isLE_iff] at hZm1
      exact hZm1 i hgt
  exact (derivedCategory_isIso_homology_zero_and_epi_homology_neg_one_iff_isLE_neg_two
    A B Z f g h₀ hT hA' hB').2 hZm2

end HodgeAtoms
