module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Oka.Algebra.Category.ModuleCat.Sheaf.LocallySurjective
import TauCeti.Algebra.Category.ModuleCat.BalancedExtension
import TauCeti.RingTheory.Flat.EffectiveDescent
import TauCeti.RingTheory.RingHom.FaithfullyFlat
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.IsBaseChange
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.qc_derived_subcategory_public.QcohDerivedCategoryData
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.qc_derived_subcategory_public.qcDerivedSubcategory
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Monad.Comonadicity
import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExtensionByZero

/-!
# The small étale site of a stack, its structure sheaf, and `D_qc`

New-layer restatement (over all schemes of a universe `u`, no base) of the old file
`…relative_cotangent_flat_base_change/dm_stack_qcoh_derived_category.lean` (stated there over
`Spec ℂ` at universe 0; nothing in it uses the complex numbers).

For a pseudofunctor `X` on all schemes (TauCeti's `SchPseudofunctor`) we construct the small étale
site `X_et`: objects are pairs `(V, v)` of an algebraic space `V` (TauCeti's `AlgSpace`) and a
morphism `v : V → X` from the stack of `V`, representable by algebraic spaces with étale
projections; a morphism `(V', v') → (V, v)` is a morphism of algebraic spaces `φ : V' → V` with an
invertible modification `α : v' ⇒ v ∘ φ`; coverings are the families whose underlying maps are
étale and jointly surjective on points. The structure sheaf is `(V, v) ↦ Γ(V, O_V)`, and
`D_qc(X)` is the full subcategory of the derived category of `O_X`-modules with quasi-coherent
cohomology sheaves. The same constructions with smooth chart maps and the same étale
coverings give the lisse-étale site and its quasi-coherent derived category.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry Pretriangulated
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory ZeroObject Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u
universe j₁ j₂ j₃

attribute [local instance] CategoryTheory.uliftCategory
















































section AffineSliceSectionsBaseChange

open scoped IsMulCommutative TensorProduct







end AffineSliceSectionsBaseChange







attribute [local instance] HasExt.standard



/-- The quasi-coherent `O_X`-modules form a weak Serre subcategory of `Mod(O_X)`: they are
closed under kernels, cokernels and extensions. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.qcoherent_modules_weak_serre"]
theorem qcoherentModules_weakSerre (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X) :
    (SheafOfModules.isQuasicoherent (structureSheaf X.toSchPseudofunctor)).IsClosedUnderKernels ∧
      (SheafOfModules.isQuasicoherent (structureSheaf X.toSchPseudofunctor)).IsClosedUnderCokernels ∧
      (SheafOfModules.isQuasicoherent (structureSheaf X.toSchPseudofunctor)).IsClosedUnderExtensions := by
  obtain ⟨I, V, hCover, hAff⟩ := dmAffineEtale_coversTop X hX
  have glue (M : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor))
      (hLoc : ∀ i, SheafOfModules.IsQuasicoherent.{u + 1} (M.over (V i))) :
      SheafOfModules.IsQuasicoherent.{u + 1} M := by
    exact SheafOfModules.IsQuasicoherent.of_coversTop (M := M) (X := V) hCover
  let loc := fun i => affineEtale_qcohRestrictions X hX (V i) (hAff i)
  refine ⟨?kernels, ?cokernels, ?extensions⟩
  · refine ⟨fun _ hM => ?_⟩
    cases hM with
    | of_isLimit f k hk hf =>
      exact glue k.pt (fun i => (loc i).1 f k hk hf.1 hf.2)
  · refine ⟨fun _ hM => ?_⟩
    cases hM with
    | of_isColimit f c hc hf =>
      exact glue c.pt (fun i => (loc i).2.1 f c hc hf.1 hf.2)
  · refine ⟨fun {S} hS h₁ h₃ => ?_⟩
    exact glue S.X₂ (fun i => (loc i).2.2 hS h₁ h₃)

attribute [local instance] HasDerivedCategory.standard

/-- `D_qc(X)` is strictly full and triangulated in `D(O_X)` and stable under the truncation
functors of the standard t-structure. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.derived_subcategory_properties"]
theorem derivedSubcategory_properties (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X) :
    let C := SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor)
    (qcDerivedSubcategory X.toSchPseudofunctor).IsClosedUnderIsomorphisms ∧
      (qcDerivedSubcategory X.toSchPseudofunctor).IsTriangulated ∧
      ∀ (K : DerivedCategory C), qcDerivedSubcategory X.toSchPseudofunctor K → ∀ n : ℤ,
        qcDerivedSubcategory X.toSchPseudofunctor (((DerivedCategory.TStructure.t (C := C)).truncLE n).obj K) ∧
          qcDerivedSubcategory X.toSchPseudofunctor (((DerivedCategory.TStructure.t (C := C)).truncGE n).obj K) := by
  obtain ⟨hKer, hCoker, hExt⟩ := qcoherentModules_weakSerre X hX
  let Q := SheafOfModules.isQuasicoherent (structureSheaf X.toSchPseudofunctor)
  haveI : Q.IsClosedUnderKernels := hKer
  haveI : Q.IsClosedUnderCokernels := hCoker
  haveI : Q.IsClosedUnderExtensions := hExt
  let C := SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor)
  let H := DerivedCategory.homologyFunctor C
  -- Quasi-coherence transports along an isomorphism of sheaves of modules by
  -- transporting a local presentation. Mathlib's instance needs binary products
  -- on the site, which this étale site is not given.
  have q_of_iso {M N : C} (e : M ≅ N) (hM : Q M) : Q N := by
    obtain ⟨⟨q⟩⟩ := hM
    exact SheafOfModules.QuasicoherentData.isQuasicoherent
      (C := AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (J := etaleTopology X.toSchPseudofunctor)
      (R := structureSheaf X.toSchPseudofunctor) (M := N)
      { I := q.I
        X := q.X
        coversTop := q.coversTop
        presentation := fun i =>
          (q.presentation i).ofIsIso (SheafOfModules.Hom.over e.hom (q.X i)) }
  have hQ0 : Q (0 : C) := by
    let Rsh := structureSheaf X.toSchPseudofunctor
    have covers : (etaleTopology X.toSchPseudofunctor).CoversTop
        (id : AlgebraicSpaceEtaleObject X.toSchPseudofunctor → AlgebraicSpaceEtaleObject X.toSchPseudofunctor) := by
      intro U
      rw [Sieve.ofObjects_id]
      exact (etaleTopology X.toSchPseudofunctor).top_mem U
    refine SheafOfModules.QuasicoherentData.isQuasicoherent
      (C := AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (J := etaleTopology X.toSchPseudofunctor) (R := Rsh)
      { I := AlgebraicSpaceEtaleObject X.toSchPseudofunctor
        X := id
        coversTop := covers
        presentation := fun U => by
          let S := Rsh.over U
          let M : SheafOfModules.{u + 1} S := (0 : SheafOfModules.{u + 1} Rsh).over U
          let ιTy : Type (u + 1) := PEmpty.{u + 2}
          let F := fun (_ : ιTy) => SheafOfModules.unit S
          have hInit : IsInitial (∐ F) :=
            IsInitial.ofUniqueHom
              (fun N => Sigma.desc (fun i => show F i ⟶ N from PEmpty.elim i))
              (fun N m => Sigma.hom_ext (f := F) m
                (Sigma.desc (fun i => show F i ⟶ N from PEmpty.elim i))
                (fun i => PEmpty.elim i))
          have hFree : IsZero (SheafOfModules.free (R := S) ιTy) := hInit.isZero
          have hM : IsZero M := by
            rw [IsZero.iff_id_eq_zero]
            have hmap : 𝟙 M =
                (SheafOfModules.overFunctor Rsh U).map (𝟙 (0 : SheafOfModules.{u + 1} Rsh)) := rfl
            rw [hmap, id_zero]
            apply SheafOfModules.hom_ext
            have hval :
                ((SheafOfModules.overFunctor Rsh U).map
                  (0 : (0 : SheafOfModules.{u + 1} Rsh) ⟶ 0)).val =
                (PresheafOfModules.pushforward (𝟙 ((Rsh.over U).obj))).map
                  (0 : (0 : SheafOfModules.{u + 1} Rsh).val ⟶ (0 : SheafOfModules.{u + 1} Rsh).val) := rfl
            rw [hval]
            have hpres :
                (PresheafOfModules.pushforward (𝟙 ((Rsh.over U).obj))).map
                  (0 : (0 : SheafOfModules.{u + 1} Rsh).val ⟶ (0 : SheafOfModules.{u + 1} Rsh).val) = 0 := by
              apply PresheafOfModules.hom_ext
              intro V
              rfl
            rw [hpres]
            rfl
          let f0 : SheafOfModules.free (R := S) ιTy ⟶
              SheafOfModules.free (R := S) ιTy := 0
          let g0 : SheafOfModules.free (R := S) ιTy ⟶ M := 0
          have Hg : f0 ≫ g0 = 0 := zero_comp
          haveI : IsIso g0 := hFree.isIso hM g0
          have Hcolim : IsColimit (CokernelCofork.ofπ g0 Hg) :=
            CokernelCofork.IsColimit.ofπ' g0 Hg
              (fun k _ => ⟨inv g0 ≫ k, by
                rw [← Category.assoc]
                exact IsIso.hom_inv_id_assoc g0 k⟩)
          exact SheafOfModules.presentationOfIsCokernelFree f0 g0 Hg Hcolim }
  have q_of_isZero {M : C} (hM : IsZero M) : Q M :=
    q_of_iso (hM.iso (isZero_zero C)).symm hQ0
  have hIso : (qcDerivedSubcategory X.toSchPseudofunctor).IsClosedUnderIsomorphisms :=
    ⟨fun e hK i => q_of_iso ((H i).mapIso e) (hK i)⟩
  have hMiddle (T : Triangle (DerivedCategory C)) (hT : T ∈ distTriang (DerivedCategory C))
      (h₁ : qcDerivedSubcategory X.toSchPseudofunctor T.obj₁) (h₃ : qcDerivedSubcategory X.toSchPseudofunctor T.obj₃) (n : ℤ) :
      Q ((H n).obj T.obj₂) := by
    let δ' := DerivedCategory.HomologySequence.δ T (n - 1) n (by omega)
    let δ := DerivedCategory.HomologySequence.δ T n (n + 1) (by omega)
    let f := (H n).map T.mor₁
    let g := (H n).map T.mor₂
    have hδ'f : δ' ≫ f = 0 :=
      DerivedCategory.HomologySequence.δ_comp T hT (n - 1) n (by omega)
    have hgδ : g ≫ δ = 0 :=
      DerivedCategory.HomologySequence.comp_δ T hT n (n + 1) (by omega)
    have hfg : f ≫ g = 0 := by
      simp only [f, g, ← Functor.map_comp, comp_distTriang_mor_zero₁₂ _ hT, Functor.map_zero]
    let φ : cokernel δ' ⟶ (H n).obj T.obj₂ := cokernel.desc δ' f hδ'f
    have hφmono : Mono φ :=
      (DerivedCategory.HomologySequence.exact₁ T hT (n - 1) n (by omega)).mono_cokernelDesc
    let ψ : (H n).obj T.obj₂ ⟶ kernel δ := kernel.lift δ g hgδ
    have hψepi : Epi ψ :=
      (DerivedCategory.HomologySequence.exact₃ T hT n (n + 1) (by omega)).epi_kernelLift
    have hφg : φ ≫ g = 0 := by
      apply (cancel_epi (cokernel.π δ')).1
      simp [φ, cokernel.π_desc_assoc, hfg]
    have hφψ : φ ≫ ψ = 0 := by
      apply (cancel_mono (kernel.ι δ)).1
      simp [ψ, kernel.lift_ι, hφg]
    let θ : cokernel δ' ⟶ kernel g := kernel.lift g φ hφg
    have hθmono : Mono θ := by
      have : Mono (θ ≫ kernel.ι g) := by simpa [θ, kernel.lift_ι] using hφmono
      exact mono_of_mono θ (kernel.ι g)
    have hπθ : cokernel.π δ' ≫ θ = kernel.lift g f hfg := by
      apply (cancel_mono (kernel.ι g)).1
      simp [θ, φ, kernel.lift_ι, cokernel.π_desc]
    have hθepi : Epi θ := by
      have : Epi (cokernel.π δ' ≫ θ) := by
        simpa [hπθ] using
          (DerivedCategory.HomologySequence.exact₂ T hT n).epi_kernelLift
      exact epi_of_epi (cokernel.π δ') θ
    haveI : IsIso θ := isIso_of_mono_of_epi θ
    have hg_eq : g = ψ ≫ kernel.ι δ := (kernel.lift_ι δ g hgδ).symm
    have hιψ : kernel.ι g ≫ ψ = 0 :=
      (cancel_mono (kernel.ι δ)).1 <|
        calc (kernel.ι g ≫ ψ) ≫ kernel.ι δ
            = kernel.ι g ≫ ψ ≫ kernel.ι δ := Category.assoc _ _ _
          _ = kernel.ι g ≫ g := congrArg (CategoryStruct.comp (kernel.ι g)) hg_eq.symm
          _ = 0 := kernel.condition g
          _ = 0 ≫ kernel.ι δ := zero_comp.symm
    let toKerψ : kernel g ⟶ kernel ψ := kernel.lift ψ (kernel.ι g) hιψ
    have hιρ : kernel.ι ψ ≫ g = 0 :=
      calc kernel.ι ψ ≫ g
          = kernel.ι ψ ≫ ψ ≫ kernel.ι δ := congrArg (CategoryStruct.comp (kernel.ι ψ)) hg_eq
        _ = (kernel.ι ψ ≫ ψ) ≫ kernel.ι δ := (Category.assoc _ _ _).symm
        _ = 0 ≫ kernel.ι δ := congrArg (fun k => k ≫ kernel.ι δ) (kernel.condition ψ)
        _ = 0 := zero_comp
    let ρ : kernel ψ ⟶ kernel g := kernel.lift g (kernel.ι ψ) hιρ
    have htoρ : toKerψ ≫ ρ = 𝟙 _ := by
      apply (cancel_mono (kernel.ι g)).1
      simp only [toKerψ, ρ, Category.assoc, kernel.lift_ι, Category.id_comp]
    have hρto : ρ ≫ toKerψ = 𝟙 _ := by
      apply (cancel_mono (kernel.ι ψ)).1
      simp only [toKerψ, ρ, Category.assoc, kernel.lift_ι, Category.id_comp]
    let eLift : kernel g ≅ kernel ψ := ⟨toKerψ, ρ, htoρ, hρto⟩
    let liftφ : cokernel δ' ⟶ kernel ψ := kernel.lift ψ φ hφψ
    have hliftι : liftφ ≫ kernel.ι ψ = φ := kernel.lift_ι ψ φ hφψ
    have hθι : θ ≫ kernel.ι g = φ := kernel.lift_ι g φ hφg
    have hhomι : eLift.hom ≫ kernel.ι ψ = kernel.ι g :=
      kernel.lift_ι ψ (kernel.ι g) hιψ
    have hinvι : eLift.inv ≫ kernel.ι g = kernel.ι ψ := by
      calc eLift.inv ≫ kernel.ι g
          = eLift.inv ≫ (eLift.hom ≫ kernel.ι ψ) :=
            congrArg (CategoryStruct.comp eLift.inv) hhomι.symm
        _ = (eLift.inv ≫ eLift.hom) ≫ kernel.ι ψ := (Category.assoc _ _ _).symm
        _ = 𝟙 _ ≫ kernel.ι ψ :=
            congrArg (fun k => k ≫ kernel.ι ψ) eLift.inv_hom_id
        _ = kernel.ι ψ := Category.id_comp _
    have hlift_inv : liftφ ≫ eLift.inv = θ := by
      apply (cancel_mono (kernel.ι g)).1
      calc (liftφ ≫ eLift.inv) ≫ kernel.ι g
          = liftφ ≫ (eLift.inv ≫ kernel.ι g) := Category.assoc _ _ _
        _ = liftφ ≫ kernel.ι ψ := congrArg (CategoryStruct.comp liftφ) hinvι
        _ = φ := hliftι
        _ = θ ≫ kernel.ι g := hθι.symm
    have hleft : liftφ ≫ (eLift.inv ≫ inv θ) = 𝟙 (cokernel δ') := by
      calc liftφ ≫ (eLift.inv ≫ inv θ)
          = (liftφ ≫ eLift.inv) ≫ inv θ := (Category.assoc _ _ _).symm
        _ = θ ≫ inv θ := congrArg (fun k => k ≫ inv θ) hlift_inv
        _ = 𝟙 _ := IsIso.hom_inv_id θ
    have hright : (eLift.inv ≫ inv θ) ≫ liftφ = 𝟙 (kernel ψ) := by
      apply (cancel_mono (kernel.ι ψ)).1
      calc ((eLift.inv ≫ inv θ) ≫ liftφ) ≫ kernel.ι ψ
          = (eLift.inv ≫ inv θ) ≫ (liftφ ≫ kernel.ι ψ) := Category.assoc _ _ _
        _ = (eLift.inv ≫ inv θ) ≫ φ :=
            congrArg (CategoryStruct.comp (eLift.inv ≫ inv θ)) hliftι
        _ = (eLift.inv ≫ inv θ) ≫ (θ ≫ kernel.ι g) :=
            congrArg (CategoryStruct.comp (eLift.inv ≫ inv θ)) hθι.symm
        _ = eLift.inv ≫ (inv θ ≫ (θ ≫ kernel.ι g)) := (Category.assoc _ _ _).symm
        _ = eLift.inv ≫ ((inv θ ≫ θ) ≫ kernel.ι g) :=
            congrArg (CategoryStruct.comp eLift.inv) (Category.assoc _ _ _).symm
        _ = eLift.inv ≫ (𝟙 (kernel g) ≫ kernel.ι g) :=
            congrArg (CategoryStruct.comp eLift.inv)
              (congrArg (fun k => k ≫ kernel.ι g) (IsIso.inv_hom_id θ))
        _ = eLift.inv ≫ kernel.ι g :=
            congrArg (CategoryStruct.comp eLift.inv) (Category.id_comp _)
        _ = kernel.ι ψ := hinvι
        _ = 𝟙 (kernel ψ) ≫ kernel.ι ψ := (Category.id_comp _).symm
    haveI : IsIso (kernel.lift ψ φ hφψ) :=
      ⟨⟨eLift.inv ≫ inv θ, hleft, hright⟩⟩
    let S := ShortComplex.mk φ ψ hφψ
    have hSexact : S.Exact :=
      (S.exact_iff_epi_kernel_lift).2 inferInstance
    exact Q.prop_X₂_of_shortExact (ShortComplex.ShortExact.mk' hSexact hφmono hψepi)
      (Q.prop_cokernel δ' (h₃ (n - 1)) (h₁ n))
      (Q.prop_kernel δ (h₃ n) (h₁ (n + 1)))
  have hTri : (qcDerivedSubcategory X.toSchPseudofunctor).IsTriangulated := {
    exists_zero := ⟨0, isZero_zero _, fun i =>
      q_of_isZero (Functor.map_isZero (H i) (isZero_zero _))⟩
    isStableUnderShiftBy := fun n => {
      le_shift := fun K hK i =>
        q_of_iso (((H 0).shiftIso n i (n + i) (by omega)).app K).symm (hK (n + i)) }
    ext₂' := fun T hT h₁ h₃ =>
      (qcDerivedSubcategory X.toSchPseudofunctor).le_isoClosure T.obj₂ (fun n => hMiddle T hT h₁ h₃ n) }
  refine ⟨hIso, hTri, ?_⟩
  intro K hK n
  let t := DerivedCategory.TStructure.t (C := C)
  constructor
  · intro i
    by_cases hi : n < i
    · exact q_of_isZero
        (DerivedCategory.isZero_of_isLE ((t.truncLE n).obj K) n i hi)
    · let T := (t.triangleLEGE n (n + 1) (by omega)).obj K
      have hT : T ∈ distTriang (DerivedCategory C) :=
        t.triangleLEGE_distinguished n (n + 1) (by omega) K
      haveI : T.obj₃.IsGE (n + 1) := by
        change ((t.truncGE (n + 1)).obj K).IsGE (n + 1)
        infer_instance
      have hZ : IsZero ((H i).obj T.obj₃) :=
        DerivedCategory.isZero_of_isGE T.obj₃ (n + 1) i (by omega)
      have hZ' : IsZero ((H (i - 1)).obj T.obj₃) :=
        DerivedCategory.isZero_of_isGE T.obj₃ (n + 1) (i - 1) (by omega)
      have hmono : Mono ((H i).map T.mor₁) :=
        (DerivedCategory.HomologySequence.exact₁ T hT (i - 1) i (by omega)).mono_g
          (hZ'.eq_zero_of_src _)
      have hepi : Epi ((H i).map T.mor₁) :=
        (DerivedCategory.HomologySequence.exact₂ T hT i).epi_f (hZ.eq_zero_of_tgt _)
      haveI : IsIso ((H i).map T.mor₁) := isIso_of_mono_of_epi _
      exact q_of_iso (asIso ((H i).map T.mor₁)).symm (hK i)
  · intro i
    by_cases hi : i < n
    · exact q_of_isZero
        (DerivedCategory.isZero_of_isGE ((t.truncGE n).obj K) n i hi)
    · let T := (t.triangleLEGE (n - 1) n (by omega)).obj K
      have hT : T ∈ distTriang (DerivedCategory C) :=
        t.triangleLEGE_distinguished (n - 1) n (by omega) K
      haveI : T.obj₁.IsLE (n - 1) := by
        change ((t.truncLE (n - 1)).obj K).IsLE (n - 1)
        infer_instance
      have hL : IsZero ((H i).obj T.obj₁) :=
        DerivedCategory.isZero_of_isLE T.obj₁ (n - 1) i (by omega)
      have hL' : IsZero ((H (i + 1)).obj T.obj₁) :=
        DerivedCategory.isZero_of_isLE T.obj₁ (n - 1) (i + 1) (by omega)
      have hmono : Mono ((H i).map T.mor₂) :=
        (DerivedCategory.HomologySequence.exact₂ T hT i).mono_g (hL.eq_zero_of_src _)
      have hepi : Epi ((H i).map T.mor₂) :=
        (DerivedCategory.HomologySequence.exact₃ T hT i (i + 1) (by omega)).epi_f
          (hL'.eq_zero_of_tgt _)
      let f := (H i).map T.mor₂
      let hIso : IsIso f := isIso_of_mono_of_epi f
      exact q_of_iso
        ({ hom := f
           inv := @CategoryTheory.inv _ _ _ _ f hIso
           hom_inv_id := @IsIso.hom_inv_id _ _ _ _ f hIso
           inv_hom_id := @IsIso.inv_hom_id _ _ _ _ f hIso } :
          (H i).obj T.obj₂ ≅ (H i).obj T.obj₃) (hK i)

/-- For a Deligne--Mumford stack `X` with its concrete small étale site and canonical
structure sheaf, construct the unbounded `D_qc(X)` and its cohomological bounds, together
with their defining equalities, weak Serre closure of quasi-coherent modules, strict
fullness and triangulatedness of `D_qc(X)`, and stability under both standard truncations.
The proof components use the existing geometric lemmas; no closure property is an input. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category"]
def dmStackQcohDerivedCategory (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X) :
    let C := SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor)
    { D : QcohDerivedCategoryData X.toSchPseudofunctor //
      D.D_qc = qcDerivedSubcategory X.toSchPseudofunctor ∧
      (∀ (n : ℤ) (K : DerivedCategory C), D.D_le n K ↔
        D.D_qc K ∧ ∀ i : ℤ, n < i → IsZero
          ((HomologicalComplexUpToQuasiIso.homologyFunctor
            (C := C) (c := ComplexShape.up ℤ) i).obj K)) ∧
      (∀ (n : ℤ) (K : DerivedCategory C), D.D_ge n K ↔
        D.D_qc K ∧ ∀ i : ℤ, i < n → IsZero
          ((HomologicalComplexUpToQuasiIso.homologyFunctor
            (C := C) (c := ComplexShape.up ℤ) i).obj K)) ∧
      ((SheafOfModules.isQuasicoherent (structureSheaf X.toSchPseudofunctor)).IsClosedUnderKernels ∧
        (SheafOfModules.isQuasicoherent (structureSheaf X.toSchPseudofunctor)).IsClosedUnderCokernels ∧
        (SheafOfModules.isQuasicoherent (structureSheaf X.toSchPseudofunctor)).IsClosedUnderExtensions) ∧
      D.D_qc.IsClosedUnderIsomorphisms ∧
      D.D_qc.IsTriangulated ∧
      ∀ (K : DerivedCategory C), D.D_qc K → ∀ n : ℤ,
        D.D_qc (((DerivedCategory.TStructure.t (C := C)).truncLE n).obj K) ∧
          D.D_qc (((DerivedCategory.TStructure.t (C := C)).truncGE n).obj K) } :=
  ⟨{ D_qc := qcDerivedSubcategory X.toSchPseudofunctor
     D_le n K := qcDerivedSubcategory X.toSchPseudofunctor K ∧ ∀ i : ℤ, n < i → IsZero
       ((HomologicalComplexUpToQuasiIso.homologyFunctor
         (C := SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor)) (c := ComplexShape.up ℤ) i).obj K)
     D_ge n K := qcDerivedSubcategory X.toSchPseudofunctor K ∧ ∀ i : ℤ, i < n → IsZero
       ((HomologicalComplexUpToQuasiIso.homologyFunctor
         (C := SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor)) (c := ComplexShape.up ℤ) i).obj K) },
   rfl, (fun _ _ => Iff.rfl), (fun _ _ => Iff.rfl),
   qcoherentModules_weakSerre X hX, derivedSubcategory_properties X hX⟩

end HodgeAtoms.Stack
