module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child3
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.sheaf_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.quasicoherent_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.smooth_surjective_pullback_reflects_zero
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.representable_flat_induces_ringed_topos_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_public.smallSheafModuleDerivedCategory_dm_derived_base_change_compa
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image_adjunction_public.moduleDirectImageAdjunction
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category_public.dmStackQcohDerivedCategory
import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExtensionByZero

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans ZeroObject
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u w

namespace HodgeAtoms.Stack

attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] _root_.Child1
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

local notation "Oet" X => ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

/-- Derived pullback along a smooth atlas reflects isomorphisms of complexes
with quasi-coherent cohomology. -/
@[blueprint "dm_smooth_atlas_derived_pullback_conservative"]
theorem dmSmoothAtlasDerivedPullbackConservative
    {S : StackInGroupoids.{u}} (hS : IsDeligneMumford S)
    (T : SmoothAtlas S.toSchPseudofunctor)
    {A B : DerivedCategory.{u + 1} (SheafOfModules.{u + 1} (Oet S))}
    (hA : ∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj A).IsQuasicoherent)
    (hB : ∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj B).IsQuasicoherent)
    (e : A ⟶ B) :
    let hT : IsDeligneMumford (schemeStack T.U) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T.U)
    IsIso ((dmStackDerivedPullback T.map hS hT).map e) → IsIso e := by
  intro hT hIso
  have hrep : IsRepresentableWith (fun _ _ _ => True) T.map := by
    refine ⟨T.isSmooth.1, T.isSmooth.2.1, ?_⟩
    intro U t
    obtain ⟨P, _⟩ := T.isSmooth.2.2 U t
    exact ⟨P, trivial⟩
  have hsurj : SmoothSurjectiveDMStackHom hT hS T.map :=
    (smoothSurjectiveDMStackHom_representable_agreement hT hS T.map hrep).2
      ⟨hrep, T.isSmooth, T.isSurjective⟩
  have hflat : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) T.map := by
    refine ⟨T.isSmooth.1, T.isSmooth.2.1, ?_⟩
    intro U t
    obtain ⟨P, π, hp⟩ := T.isSmooth.2.2 U t
    let _ := hp
    exact ⟨P, π, inferInstance⟩
  let R := structureSheafCommRing S.toSchPseudofunctor
  let O := structureSheafCommRing (schemeStack T.U).toSchPseudofunctor
  let φ := inducedEtaleRingedToposMorphism T.map hS hT
  let _ := Classical.choose (Sheaf.moduleDirectImageAdjunction R O φ)
  let F := Sheaf.modulePullback R O φ
  let L := dmStackDerivedPullback T.map hS hT
  have hexact := (Sheaf.modulePullback_preserves_flat R O φ).2
    (representableFlat_induces_ringedToposFlat T.map hS hT hflat)
  let _ : PreservesFiniteLimits F := hexact.1
  let _ : PreservesFiniteColimits F := hexact.2
  have hstructures := Sheaf.ringedToposTotalLeftPullback_structures R O φ
  obtain ⟨hshift, htri⟩ := hstructures.1
  let _ : L.CommShift ℤ := hshift
  let _ : L.IsTriangulated := htri
  obtain ⟨C, i, j, htriC⟩ := distinguished_cocone_triangle e
  let D := Triangle.mk e i j
  have hC : ∀ n : ℤ, ((DerivedCategory.homologyFunctor _ n).obj C).IsQuasicoherent := by
    let C₀ := SheafOfModules.{u + 1} (structureSheaf S.toSchPseudofunctor)
    let B₀ := SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor))
    let Q₀ := SheafOfModules.isQuasicoherent (structureSheaf S.toSchPseudofunctor)
    let QB := SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor))
    let E := sheafRestrictEquiv.{u + 1} (structureSheafComparison S)
    have hWeak := qcoherentModules_weakSerre S hS
    letI : Limits.PreservesFiniteLimits E.inverse := inferInstance
    letI : Limits.PreservesFiniteColimits E.inverse := inferInstance
    letI : E.inverse.Additive := by
      dsimp [E, sheafRestrictEquiv]
      infer_instance
    have qB_of_iso {M N : B₀} (e : M ≅ N) (hM : QB M) : QB N := by
      obtain ⟨⟨q⟩⟩ := hM
      exact SheafOfModules.QuasicoherentData.isQuasicoherent
        (C := AlgebraicSpaceEtaleObject S.toSchPseudofunctor)
        (J := etaleTopology S.toSchPseudofunctor)
        (R := ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor)) (M := N)
        { I := q.I
          X := q.X
          coversTop := q.coversTop
          presentation := fun i =>
            (q.presentation i).ofIsIso
              (SheafOfModules.Hom.over e.hom (q.X i)) }
    have hQeq : QB = Q₀.inverseImage E.inverse := by
      ext M
      constructor
      · intro hM
        have hM' : QB (E.functor.obj (E.inverse.obj M)) :=
          qB_of_iso (E.counitIso.app M).symm hM
        exact (HodgeAtoms.Stack.quasicoherent_restrict_of_isIso S hS).2 hM'
      · intro hM
        have hM' : QB (E.functor.obj (E.inverse.obj M)) :=
          (HodgeAtoms.Stack.quasicoherent_restrict_of_isIso S hS).1 hM
        exact qB_of_iso (E.counitIso.app M) hM'
    have hKer : QB.IsClosedUnderKernels := by
      letI : Q₀.IsClosedUnderKernels := hWeak.1
      refine ⟨fun _ hM => ?_⟩
      cases hM with
      | of_isLimit f k hk hf =>
        have hK : Q₀ (E.inverse.obj k.pt) :=
          Q₀.prop_of_isLimit_kernelFork (KernelFork.mapIsLimit _ hk E.inverse)
            (by simpa [hQeq] using hf.1) (by simpa [hQeq] using hf.2)
        exact qB_of_iso (E.counitIso.app k.pt)
          ((HodgeAtoms.Stack.quasicoherent_restrict_of_isIso S hS).1 hK)
    have hCoker : QB.IsClosedUnderCokernels := by
      letI : Q₀.IsClosedUnderCokernels := hWeak.2.1
      refine ⟨fun _ hM => ?_⟩
      cases hM with
      | of_isColimit f k hk hf =>
        have hK : Q₀ (E.inverse.obj k.pt) :=
          Q₀.prop_of_isColimit_cokernelCofork (CokernelCofork.mapIsColimit _ hk E.inverse)
            (by simpa [hQeq] using hf.1) (by simpa [hQeq] using hf.2)
        exact qB_of_iso (E.counitIso.app k.pt)
          ((HodgeAtoms.Stack.quasicoherent_restrict_of_isIso S hS).1 hK)
    have hExt : QB.IsClosedUnderExtensions := by
      have hExt' : (Q₀.inverseImage E.inverse).IsClosedUnderExtensions := by
        letI : Q₀.IsClosedUnderExtensions := hWeak.2.2
        infer_instance
      simpa [hQeq] using hExt'
    let H := DerivedCategory.homologyFunctor B₀
    have hMiddle (T : Triangle (DerivedCategory B₀)) (hT : T ∈ distTriang _)
        (h₁ : ∀ i : ℤ, QB ((H i).obj T.obj₁))
        (h₃ : ∀ i : ℤ, QB ((H i).obj T.obj₃)) (n : ℤ) : QB ((H n).obj T.obj₂) := by
      letI : QB.IsClosedUnderKernels := hKer
      letI : QB.IsClosedUnderCokernels := hCoker
      letI : QB.IsClosedUnderExtensions := hExt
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
      exact QB.prop_X₂_of_shortExact (ShortComplex.ShortExact.mk' hSexact hφmono hψepi)
        (QB.prop_cokernel δ' (h₃ (n - 1)) (h₁ n))
        (QB.prop_kernel δ (h₃ n) (h₁ (n + 1)))
    let D' : Triangle (DerivedCategory B₀) := D
    have hrot : D'.rotate ∈ distTriang _ := rot_of_distTriang D' htriC
    have hAshift : ∀ i : ℤ, QB ((H i).obj (A⟦(1 : ℤ)⟧)) := by
      intro i
      exact qB_of_iso (((H 0).shiftIso (1 : ℤ) i (i + 1) (by omega)).app A).symm
        (hA (i + 1))
    intro n
    change QB ((H n).obj C)
    simpa [D', D] using hMiddle D'.rotate hrot hB hAshift n
  have hLC : IsZero (L.obj C) :=
    (L.mapTriangle.obj D).isZero₃_of_isIso₁ (L.map_distinguished D htriC) hIso
  obtain ⟨_, hhom⟩ := hstructures.2.2
  let P := DerivedCategory.Q.objPreimage C
  let c : DerivedCategory.Q.obj P ≅ C := DerivedCategory.Q.objObjPreimageIso C
  have hz (n : ℤ) : IsZero ((DerivedCategory.homologyFunctor _ n).obj C) := by
    obtain ⟨α, _⟩ := hhom P n
    let β := (DerivedCategory.homologyFunctor _ n).mapIso (L.mapIso c)
    let ρ := (DerivedCategory.homologyFunctorFactors (SheafOfModules.{u + 1} (ringCatSheaf R)) n).app P
    let γ := F.mapIso ((DerivedCategory.homologyFunctor _ n).mapIso c)
    let η := β.symm ≪≫ α ≪≫ F.mapIso ρ.symm ≪≫ γ
    exact smoothSurjectivePullbackReflectsZero hS hT T.map hsurj _ (hC n)
      ((Functor.map_isZero _ hLC).of_iso η.symm)
  let z : (0 : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf R))) ⟶ C := 0
  have : IsIso z := (DerivedCategory.isIso_iff (SheafOfModules.{u + 1} (ringCatSheaf R)) z).2 fun n =>
    (Functor.map_isZero _ (isZero_zero _)).isIso (hz n) _
  exact (D.isZero₃_iff_isIso₁ htriC).1 ((isZero_zero _).of_iso (asIso z).symm)

end HodgeAtoms.Stack
