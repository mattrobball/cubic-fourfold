module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_data

@[expose] public section

universe v u

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

variable {A : Type u} [Category.{v} A] [hA : Abelian A]

/-- The maps which a morphism of cochain complexes induces on the kernel and cokernel of the
good truncation arrow are conjugate to its maps on homology in degrees zero and one. -/
theorem goodTruncationArrow_kernel_cokernel_map_conj {K L : CochainComplex A ℤ} (f : K ⟶ L) :
    ∃ (e0K : kernel ((goodTruncationArrow A).obj K).hom ≅ K.homology 0)
      (e0L : kernel ((goodTruncationArrow A).obj L).hom ≅ L.homology 0)
      (e1K : cokernel ((goodTruncationArrow A).obj K).hom ≅ K.homology 1)
      (e1L : cokernel ((goodTruncationArrow A).obj L).hom ≅ L.homology 1),
      Limits.kernel.map ((goodTruncationArrow A).obj K).hom ((goodTruncationArrow A).obj L).hom
          ((goodTruncationArrow A).map f).left ((goodTruncationArrow A).map f).right
          ((goodTruncationArrow A).map f).w.symm =
        e0K.hom ≫ HomologicalComplex.homologyMap f 0 ≫ e0L.inv ∧
      Limits.cokernel.map ((goodTruncationArrow A).obj K).hom ((goodTruncationArrow A).obj L).hom
          ((goodTruncationArrow A).map f).left ((goodTruncationArrow A).map f).right
          ((goodTruncationArrow A).map f).w =
        e1K.hom ≫ HomologicalComplex.homologyMap f 1 ≫ e1L.inv := by
  have hE2K : ((goodTruncationArrow A).obj K).hom ≫ kernel.ι (K.d 1 2) =
      cokernel.desc (K.d (-1) 0) (K.d 0 1) (K.d_comp_d (-1) 0 1) := by
    apply (cancel_epi (cokernel.π (K.d (-1) 0))).1
    simp [goodTruncationArrow]
  have hE1K : cokernel.π (K.d (-1) 0) ≫ ((goodTruncationArrow A).obj K).hom =
      kernel.lift (K.d 1 2) (K.d 0 1) (K.d_comp_d 0 1 2) := by
    simp [goodTruncationArrow]
  have hE2L : ((goodTruncationArrow A).obj L).hom ≫ kernel.ι (L.d 1 2) =
      cokernel.desc (L.d (-1) 0) (L.d 0 1) (L.d_comp_d (-1) 0 1) := by
    apply (cancel_epi (cokernel.π (L.d (-1) 0))).1
    simp [goodTruncationArrow]
  have hE1L : cokernel.π (L.d (-1) 0) ≫ ((goodTruncationArrow A).obj L).hom =
      kernel.lift (L.d 1 2) (L.d 0 1) (L.d_comp_d 0 1 2) := by
    simp [goodTruncationArrow]
  let D_K : cokernel (K.d (-1) 0) ⟶ kernel (K.d 1 2) :=
    cokernel.desc (K.d (-1) 0) (kernel.lift (K.d 1 2) (K.d 0 1) (K.d_comp_d 0 1 2))
      (by apply (cancel_mono (kernel.ι (K.d 1 2))).1; simp)
  have hφK : ((goodTruncationArrow A).obj K).hom = D_K := rfl
  have hE1K' : cokernel.π (K.d (-1) 0) ≫ D_K =
      kernel.lift (K.d 1 2) (K.d 0 1) (K.d_comp_d 0 1 2) :=
    cokernel.π_desc (K.d (-1) 0) (kernel.lift (K.d 1 2) (K.d 0 1) (K.d_comp_d 0 1 2))
      (by apply (cancel_mono (kernel.ι (K.d 1 2))).1; simp)
  let eK_hom : cokernel D_K ⟶
      cokernel (kernel.lift (K.d 1 2) (K.d 0 1) (K.d_comp_d 0 1 2)) :=
    cokernel.desc _ (cokernel.π _) (by
      apply (cancel_epi (cokernel.π (K.d (-1) 0))).1
      simp only [← Category.assoc, hE1K', cokernel.condition, comp_zero])
  let eK_inv : cokernel (kernel.lift (K.d 1 2) (K.d 0 1) (K.d_comp_d 0 1 2)) ⟶
      cokernel D_K :=
    cokernel.desc _ (cokernel.π _) (by
      calc kernel.lift (K.d 1 2) (K.d 0 1) (K.d_comp_d 0 1 2) ≫
            cokernel.π D_K
          = (cokernel.π (K.d (-1) 0) ≫ D_K) ≫ cokernel.π D_K := by rw [hE1K']
        _ = cokernel.π (K.d (-1) 0) ≫ (D_K ≫ cokernel.π D_K) := by rw [Category.assoc]
        _ = cokernel.π (K.d (-1) 0) ≫ 0 := by rw [cokernel.condition]
        _ = 0 := by simp)
  have eK_hom_inv : eK_hom ≫ eK_inv = 𝟙 _ := by
    apply (cancel_epi (cokernel.π D_K)).1
    simp [eK_hom, eK_inv]
  have eK_inv_hom : eK_inv ≫ eK_hom = 𝟙 _ := by
    apply (cancel_epi (cokernel.π (kernel.lift (K.d 1 2) (K.d 0 1) (K.d_comp_d 0 1 2)))).1
    simp [eK_hom, eK_inv]
  let eK : cokernel D_K ≅ cokernel (kernel.lift (K.d 1 2) (K.d 0 1) (K.d_comp_d 0 1 2)) :=
    ⟨eK_hom, eK_inv, eK_hom_inv, eK_inv_hom⟩
  let eKφ : cokernel ((goodTruncationArrow A).obj K).hom ≅
      cokernel (kernel.lift (K.d 1 2) (K.d 0 1) (K.d_comp_d 0 1 2)) := eK
  let D_L : cokernel (L.d (-1) 0) ⟶ kernel (L.d 1 2) :=
    cokernel.desc (L.d (-1) 0) (kernel.lift (L.d 1 2) (L.d 0 1) (L.d_comp_d 0 1 2))
      (by apply (cancel_mono (kernel.ι (L.d 1 2))).1; simp)
  have hφL : ((goodTruncationArrow A).obj L).hom = D_L := rfl
  have hE1L' : cokernel.π (L.d (-1) 0) ≫ D_L =
      kernel.lift (L.d 1 2) (L.d 0 1) (L.d_comp_d 0 1 2) :=
    cokernel.π_desc (L.d (-1) 0) (kernel.lift (L.d 1 2) (L.d 0 1) (L.d_comp_d 0 1 2))
      (by apply (cancel_mono (kernel.ι (L.d 1 2))).1; simp)
  let eL_hom : cokernel D_L ⟶
      cokernel (kernel.lift (L.d 1 2) (L.d 0 1) (L.d_comp_d 0 1 2)) :=
    cokernel.desc _ (cokernel.π _) (by
      apply (cancel_epi (cokernel.π (L.d (-1) 0))).1
      simp only [← Category.assoc, hE1L', cokernel.condition, comp_zero])
  let eL_inv : cokernel (kernel.lift (L.d 1 2) (L.d 0 1) (L.d_comp_d 0 1 2)) ⟶
      cokernel D_L :=
    cokernel.desc _ (cokernel.π _) (by
      calc kernel.lift (L.d 1 2) (L.d 0 1) (L.d_comp_d 0 1 2) ≫
            cokernel.π D_L
          = (cokernel.π (L.d (-1) 0) ≫ D_L) ≫ cokernel.π D_L := by rw [hE1L']
        _ = cokernel.π (L.d (-1) 0) ≫ (D_L ≫ cokernel.π D_L) := by rw [Category.assoc]
        _ = cokernel.π (L.d (-1) 0) ≫ 0 := by rw [cokernel.condition]
        _ = 0 := by simp)
  have eL_hom_inv : eL_hom ≫ eL_inv = 𝟙 _ := by
    apply (cancel_epi (cokernel.π D_L)).1
    simp [eL_hom, eL_inv]
  have eL_inv_hom : eL_inv ≫ eL_hom = 𝟙 _ := by
    apply (cancel_epi (cokernel.π (kernel.lift (L.d 1 2) (L.d 0 1) (L.d_comp_d 0 1 2)))).1
    simp [eL_hom, eL_inv]
  let eL : cokernel D_L ≅ cokernel (kernel.lift (L.d 1 2) (L.d 0 1) (L.d_comp_d 0 1 2)) :=
    ⟨eL_hom, eL_inv, eL_hom_inv, eL_inv_hom⟩
  let eLφ : cokernel ((goodTruncationArrow A).obj L).hom ≅
      cokernel (kernel.lift (L.d 1 2) (L.d 0 1) (L.d_comp_d 0 1 2)) := eL
  have hE2K' : D_K ≫ kernel.ι (K.d 1 2) =
      cokernel.desc (K.d (-1) 0) (K.d 0 1) (K.d_comp_d (-1) 0 1) := hE2K
  have hE2L' : D_L ≫ kernel.ι (L.d 1 2) =
      cokernel.desc (L.d (-1) 0) (L.d 0 1) (L.d_comp_d (-1) 0 1) := hE2L
  let eKk_hom : kernel (cokernel.desc (K.d (-1) 0) (K.d 0 1) (K.d_comp_d (-1) 0 1)) ⟶ kernel D_K :=
    kernel.lift D_K (kernel.ι (cokernel.desc (K.d (-1) 0) (K.d 0 1) (K.d_comp_d (-1) 0 1))) (by
      apply (cancel_mono (kernel.ι (K.d 1 2))).1
      simp [hE2K'])
  let eKk_inv : kernel D_K ⟶ kernel (cokernel.desc (K.d (-1) 0) (K.d 0 1) (K.d_comp_d (-1) 0 1)) :=
    kernel.lift (cokernel.desc (K.d (-1) 0) (K.d 0 1) (K.d_comp_d (-1) 0 1)) (kernel.ι D_K) (by
      simp [← hE2K'])
  have eKk_hom_inv : eKk_hom ≫ eKk_inv = 𝟙 _ := by
    apply (cancel_mono (kernel.ι (cokernel.desc (K.d (-1) 0) (K.d 0 1) (K.d_comp_d (-1) 0 1)))).1
    simp [eKk_hom, eKk_inv]
  have eKk_inv_hom : eKk_inv ≫ eKk_hom = 𝟙 _ := by
    apply (cancel_mono (kernel.ι D_K)).1
    simp [eKk_hom, eKk_inv]
  let eKk : kernel D_K ≅ kernel (cokernel.desc (K.d (-1) 0) (K.d 0 1) (K.d_comp_d (-1) 0 1)) :=
    ⟨eKk_inv, eKk_hom, eKk_inv_hom, eKk_hom_inv⟩
  let eKkφ : kernel ((goodTruncationArrow A).obj K).hom ≅
      kernel (cokernel.desc (K.d (-1) 0) (K.d 0 1) (K.d_comp_d (-1) 0 1)) := eKk
  let eLk_hom : kernel (cokernel.desc (L.d (-1) 0) (L.d 0 1) (L.d_comp_d (-1) 0 1)) ⟶ kernel D_L :=
    kernel.lift D_L (kernel.ι (cokernel.desc (L.d (-1) 0) (L.d 0 1) (L.d_comp_d (-1) 0 1))) (by
      apply (cancel_mono (kernel.ι (L.d 1 2))).1
      simp [hE2L'])
  let eLk_inv : kernel D_L ⟶ kernel (cokernel.desc (L.d (-1) 0) (L.d 0 1) (L.d_comp_d (-1) 0 1)) :=
    kernel.lift (cokernel.desc (L.d (-1) 0) (L.d 0 1) (L.d_comp_d (-1) 0 1)) (kernel.ι D_L) (by
      simp [← hE2L'])
  have eLk_hom_inv : eLk_hom ≫ eLk_inv = 𝟙 _ := by
    apply (cancel_mono (kernel.ι (cokernel.desc (L.d (-1) 0) (L.d 0 1) (L.d_comp_d (-1) 0 1)))).1
    simp [eLk_hom, eLk_inv]
  have eLk_inv_hom : eLk_inv ≫ eLk_hom = 𝟙 _ := by
    apply (cancel_mono (kernel.ι D_L)).1
    simp [eLk_hom, eLk_inv]
  let eLk : kernel D_L ≅ kernel (cokernel.desc (L.d (-1) 0) (L.d 0 1) (L.d_comp_d (-1) 0 1)) :=
    ⟨eLk_inv, eLk_hom, eLk_inv_hom, eLk_hom_inv⟩
  let eLkφ : kernel ((goodTruncationArrow A).obj L).hom ≅
      kernel (cokernel.desc (L.d (-1) 0) (L.d 0 1) (L.d_comp_d (-1) 0 1)) := eLk
  have hi1 : (ComplexShape.up ℤ).prev 1 = 0 := by simp
  have hk1 : (ComplexShape.up ℤ).next 1 = 2 := by simp
  have hi0 : (ComplexShape.up ℤ).prev 0 = -1 := by simp
  have hk0 : (ComplexShape.up ℤ).next 0 = 1 := by simp
  have hnat1 : (K.homologyIsoSc' 0 1 2 hi1 hk1).hom ≫
        CategoryTheory.ShortComplex.homologyMap
          ((HomologicalComplex.shortComplexFunctor' A (ComplexShape.up ℤ) 0 1 2).map f) =
      HomologicalComplex.homologyMap f 1 ≫ (L.homologyIsoSc' 0 1 2 hi1 hk1).hom := by
    simp [HomologicalComplex.homologyIsoSc', HomologicalComplex.homologyMap,
      ← CategoryTheory.ShortComplex.homologyMap_comp]
  have hnat0 : (K.homologyIsoSc' (-1) 0 1 hi0 hk0).hom ≫
        CategoryTheory.ShortComplex.homologyMap
          ((HomologicalComplex.shortComplexFunctor' A (ComplexShape.up ℤ) (-1) 0 1).map f) =
      HomologicalComplex.homologyMap f 0 ≫ (L.homologyIsoSc' (-1) 0 1 hi0 hk0).hom := by
    simp [HomologicalComplex.homologyIsoSc', HomologicalComplex.homologyMap,
      ← CategoryTheory.ShortComplex.homologyMap_comp]
  let HK : cokernel ((goodTruncationArrow A).obj K).hom ≅ K.homology 1 :=
    eKφ ≪≫ (CategoryTheory.ShortComplex.homologyIsoCokernelLift (K.sc' 0 1 2)).symm ≪≫
      (K.homologyIsoSc' 0 1 2 hi1 hk1).symm
  let HL : cokernel ((goodTruncationArrow A).obj L).hom ≅ L.homology 1 :=
    eLφ ≪≫ (CategoryTheory.ShortComplex.homologyIsoCokernelLift (L.sc' 0 1 2)).symm ≪≫
      (L.homologyIsoSc' 0 1 2 hi1 hk1).symm
  let HKD : cokernel D_K ≅ K.homology 1 :=
    eK ≪≫ (CategoryTheory.ShortComplex.homologyIsoCokernelLift (K.sc' 0 1 2)).symm ≪≫
      (K.homologyIsoSc' 0 1 2 hi1 hk1).symm
  let HLD : cokernel D_L ≅ L.homology 1 :=
    eL ≪≫ (CategoryTheory.ShortComplex.homologyIsoCokernelLift (L.sc' 0 1 2)).symm ≪≫
      (L.homologyIsoSc' 0 1 2 hi1 hk1).symm
  have hK1eq : CategoryTheory.ShortComplex.homologyIsoCokernelLift (K.sc' 0 1 2) =
      (CategoryTheory.ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel
        (K.sc' 0 1 2)).homologyIso := rfl
  have hL1eq : CategoryTheory.ShortComplex.homologyIsoCokernelLift (L.sc' 0 1 2) =
      (CategoryTheory.ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel
        (L.sc' 0 1 2)).homologyIso := rfl
  have hmid1 : (K.homologyIsoSc' 0 1 2 hi1 hk1).inv ≫
        HomologicalComplex.homologyMap f 1 ≫ (L.homologyIsoSc' 0 1 2 hi1 hk1).hom =
      CategoryTheory.ShortComplex.homologyMap
        ((HomologicalComplex.shortComplexFunctor' A (ComplexShape.up ℤ) 0 1 2).map f) := by
    have h := hnat1
    calc (K.homologyIsoSc' 0 1 2 hi1 hk1).inv ≫
          HomologicalComplex.homologyMap f 1 ≫ (L.homologyIsoSc' 0 1 2 hi1 hk1).hom
        = (K.homologyIsoSc' 0 1 2 hi1 hk1).inv ≫
          (((K.homologyIsoSc' 0 1 2 hi1 hk1).hom) ≫
            CategoryTheory.ShortComplex.homologyMap
              ((HomologicalComplex.shortComplexFunctor' A (ComplexShape.up ℤ) 0 1 2).map f)) := by rw [← h]
      _ = CategoryTheory.ShortComplex.homologyMap
            ((HomologicalComplex.shortComplexFunctor' A (ComplexShape.up ℤ) 0 1 2).map f) := by simp
  have hmid1L : (CategoryTheory.ShortComplex.homologyIsoCokernelLift
        (K.sc' 0 1 2)).inv ≫
        CategoryTheory.ShortComplex.homologyMap
          ((HomologicalComplex.shortComplexFunctor' A (ComplexShape.up ℤ) 0 1 2).map f) ≫
        (CategoryTheory.ShortComplex.homologyIsoCokernelLift (L.sc' 0 1 2)).hom =
      CategoryTheory.ShortComplex.leftHomologyMap'
        ((HomologicalComplex.shortComplexFunctor' A (ComplexShape.up ℤ) 0 1 2).map f)
        (CategoryTheory.ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel (K.sc' 0 1 2))
        (CategoryTheory.ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel (L.sc' 0 1 2)) := by
    rw [hK1eq, hL1eq]
    calc (CategoryTheory.ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel
            (K.sc' 0 1 2)).homologyIso.inv ≫
          CategoryTheory.ShortComplex.homologyMap
            ((HomologicalComplex.shortComplexFunctor' A (ComplexShape.up ℤ) 0 1 2).map f) ≫
          (CategoryTheory.ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel
            (L.sc' 0 1 2)).homologyIso.hom
        = ((CategoryTheory.ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel
              (K.sc' 0 1 2)).homologyIso.inv ≫
            CategoryTheory.ShortComplex.homologyMap
              ((HomologicalComplex.shortComplexFunctor' A (ComplexShape.up ℤ) 0 1 2).map f)) ≫
            (CategoryTheory.ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel
              (L.sc' 0 1 2)).homologyIso.hom := by rw [← Category.assoc]
      _ = (CategoryTheory.ShortComplex.leftHomologyMap'
              ((HomologicalComplex.shortComplexFunctor' A (ComplexShape.up ℤ) 0 1 2).map f)
              (CategoryTheory.ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel (K.sc' 0 1 2))
              (CategoryTheory.ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel (L.sc' 0 1 2)) ≫
            (CategoryTheory.ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel
              (L.sc' 0 1 2)).homologyIso.inv) ≫
            (CategoryTheory.ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel
              (L.sc' 0 1 2)).homologyIso.hom := by
        rw [CategoryTheory.ShortComplex.LeftHomologyData.leftHomologyIso_inv_naturality]
      _ = CategoryTheory.ShortComplex.leftHomologyMap'
            ((HomologicalComplex.shortComplexFunctor' A (ComplexShape.up ℤ) 0 1 2).map f)
            (CategoryTheory.ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel (K.sc' 0 1 2))
            (CategoryTheory.ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel (L.sc' 0 1 2)) := by
        simp
  have hπK : (CategoryTheory.ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel
        (K.sc' 0 1 2)).π = cokernel.π (kernel.lift (K.d 1 2) (K.d 0 1) (K.d_comp_d 0 1 2)) := rfl
  have hπL : (CategoryTheory.ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel
        (L.sc' 0 1 2)).π = cokernel.π (kernel.lift (L.d 1 2) (L.d 0 1) (L.d_comp_d 0 1 2)) := rfl
  have hCyc : CategoryTheory.ShortComplex.cyclesMap'
        ((HomologicalComplex.shortComplexFunctor' A (ComplexShape.up ℤ) 0 1 2).map f)
        (CategoryTheory.ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel (K.sc' 0 1 2))
        (CategoryTheory.ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel (L.sc' 0 1 2)) =
      ((goodTruncationArrow A).map f).right := rfl
  have hK0eq : CategoryTheory.ShortComplex.homologyIsoKernelDesc (K.sc' (-1) 0 1) =
      (CategoryTheory.ShortComplex.RightHomologyData.ofHasCokernelOfHasKernel
        (K.sc' (-1) 0 1)).homologyIso := rfl
  have hL0eq : CategoryTheory.ShortComplex.homologyIsoKernelDesc (L.sc' (-1) 0 1) =
      (CategoryTheory.ShortComplex.RightHomologyData.ofHasCokernelOfHasKernel
        (L.sc' (-1) 0 1)).homologyIso := rfl
  have hmid0 : (K.homologyIsoSc' (-1) 0 1 hi0 hk0).inv ≫
        HomologicalComplex.homologyMap f 0 ≫ (L.homologyIsoSc' (-1) 0 1 hi0 hk0).hom =
      CategoryTheory.ShortComplex.homologyMap
        ((HomologicalComplex.shortComplexFunctor' A (ComplexShape.up ℤ) (-1) 0 1).map f) := by
    have h := hnat0
    calc (K.homologyIsoSc' (-1) 0 1 hi0 hk0).inv ≫
          HomologicalComplex.homologyMap f 0 ≫ (L.homologyIsoSc' (-1) 0 1 hi0 hk0).hom
        = (K.homologyIsoSc' (-1) 0 1 hi0 hk0).inv ≫
          (((K.homologyIsoSc' (-1) 0 1 hi0 hk0).hom) ≫
            CategoryTheory.ShortComplex.homologyMap
              ((HomologicalComplex.shortComplexFunctor' A (ComplexShape.up ℤ) (-1) 0 1).map f)) := by rw [← h]
      _ = CategoryTheory.ShortComplex.homologyMap
            ((HomologicalComplex.shortComplexFunctor' A (ComplexShape.up ℤ) (-1) 0 1).map f) := by simp
  have hmid0R : (CategoryTheory.ShortComplex.homologyIsoKernelDesc
        (K.sc' (-1) 0 1)).inv ≫
        CategoryTheory.ShortComplex.homologyMap
          ((HomologicalComplex.shortComplexFunctor' A (ComplexShape.up ℤ) (-1) 0 1).map f) ≫
        (CategoryTheory.ShortComplex.homologyIsoKernelDesc (L.sc' (-1) 0 1)).hom =
      CategoryTheory.ShortComplex.rightHomologyMap'
        ((HomologicalComplex.shortComplexFunctor' A (ComplexShape.up ℤ) (-1) 0 1).map f)
        (CategoryTheory.ShortComplex.RightHomologyData.ofHasCokernelOfHasKernel (K.sc' (-1) 0 1))
        (CategoryTheory.ShortComplex.RightHomologyData.ofHasCokernelOfHasKernel (L.sc' (-1) 0 1)) := by
    rw [hK0eq, hL0eq]
    calc (CategoryTheory.ShortComplex.RightHomologyData.ofHasCokernelOfHasKernel
            (K.sc' (-1) 0 1)).homologyIso.inv ≫
          CategoryTheory.ShortComplex.homologyMap
            ((HomologicalComplex.shortComplexFunctor' A (ComplexShape.up ℤ) (-1) 0 1).map f) ≫
          (CategoryTheory.ShortComplex.RightHomologyData.ofHasCokernelOfHasKernel
            (L.sc' (-1) 0 1)).homologyIso.hom
        = ((CategoryTheory.ShortComplex.RightHomologyData.ofHasCokernelOfHasKernel
              (K.sc' (-1) 0 1)).homologyIso.inv ≫
            CategoryTheory.ShortComplex.homologyMap
              ((HomologicalComplex.shortComplexFunctor' A (ComplexShape.up ℤ) (-1) 0 1).map f)) ≫
            (CategoryTheory.ShortComplex.RightHomologyData.ofHasCokernelOfHasKernel
              (L.sc' (-1) 0 1)).homologyIso.hom := by rw [← Category.assoc]
      _ = (CategoryTheory.ShortComplex.rightHomologyMap'
              ((HomologicalComplex.shortComplexFunctor' A (ComplexShape.up ℤ) (-1) 0 1).map f)
              (CategoryTheory.ShortComplex.RightHomologyData.ofHasCokernelOfHasKernel (K.sc' (-1) 0 1))
              (CategoryTheory.ShortComplex.RightHomologyData.ofHasCokernelOfHasKernel (L.sc' (-1) 0 1)) ≫
            (CategoryTheory.ShortComplex.RightHomologyData.ofHasCokernelOfHasKernel
              (L.sc' (-1) 0 1)).homologyIso.inv) ≫
            (CategoryTheory.ShortComplex.RightHomologyData.ofHasCokernelOfHasKernel
              (L.sc' (-1) 0 1)).homologyIso.hom := by
        rw [CategoryTheory.ShortComplex.RightHomologyData.rightHomologyIso_inv_naturality]
      _ = CategoryTheory.ShortComplex.rightHomologyMap'
            ((HomologicalComplex.shortComplexFunctor' A (ComplexShape.up ℤ) (-1) 0 1).map f)
            (CategoryTheory.ShortComplex.RightHomologyData.ofHasCokernelOfHasKernel (K.sc' (-1) 0 1))
            (CategoryTheory.ShortComplex.RightHomologyData.ofHasCokernelOfHasKernel (L.sc' (-1) 0 1)) := by
        simp
  have hOp : CategoryTheory.ShortComplex.opcyclesMap'
        ((HomologicalComplex.shortComplexFunctor' A (ComplexShape.up ℤ) (-1) 0 1).map f)
        (CategoryTheory.ShortComplex.RightHomologyData.ofHasCokernelOfHasKernel (K.sc' (-1) 0 1))
        (CategoryTheory.ShortComplex.RightHomologyData.ofHasCokernelOfHasKernel (L.sc' (-1) 0 1)) =
      ((goodTruncationArrow A).map f).left := rfl
  have hιK : (CategoryTheory.ShortComplex.RightHomologyData.ofHasCokernelOfHasKernel
        (K.sc' (-1) 0 1)).ι = kernel.ι (cokernel.desc (K.d (-1) 0) (K.d 0 1) (K.d_comp_d (-1) 0 1)) := rfl
  have hιL : (CategoryTheory.ShortComplex.RightHomologyData.ofHasCokernelOfHasKernel
        (L.sc' (-1) 0 1)).ι = kernel.ι (cokernel.desc (L.d (-1) 0) (L.d 0 1) (L.d_comp_d (-1) 0 1)) := rfl
  have hMapPsi : CategoryTheory.ShortComplex.rightHomologyMap'
        ((HomologicalComplex.shortComplexFunctor' A (ComplexShape.up ℤ) (-1) 0 1).map f)
        (CategoryTheory.ShortComplex.RightHomologyData.ofHasCokernelOfHasKernel (K.sc' (-1) 0 1))
        (CategoryTheory.ShortComplex.RightHomologyData.ofHasCokernelOfHasKernel (L.sc' (-1) 0 1)) =
      Limits.kernel.map (cokernel.desc (K.d (-1) 0) (K.d 0 1) (K.d_comp_d (-1) 0 1))
        (cokernel.desc (L.d (-1) 0) (L.d 0 1) (L.d_comp_d (-1) 0 1))
        (((goodTruncationArrow A).map f).left) (f.f 1) (by
          apply (cancel_epi (cokernel.π (K.d (-1) 0))).1
          simp [goodTruncationArrow]) := rfl
  let HKDk : kernel D_K ≅ K.homology 0 :=
    eKk ≪≫ (CategoryTheory.ShortComplex.homologyIsoKernelDesc (K.sc' (-1) 0 1)).symm ≪≫
      (K.homologyIsoSc' (-1) 0 1 hi0 hk0).symm
  let HLDk : kernel D_L ≅ L.homology 0 :=
    eLk ≪≫ (CategoryTheory.ShortComplex.homologyIsoKernelDesc (L.sc' (-1) 0 1)).symm ≪≫
      (L.homologyIsoSc' (-1) 0 1 hi0 hk0).symm
  have s1k : eKk.hom ≫ kernel.ι (cokernel.desc (K.d (-1) 0) (K.d 0 1) (K.d_comp_d (-1) 0 1)) =
      kernel.ι D_K := by simp [eKk, eKk_inv]
  have s4k : eLk.inv ≫ kernel.ι D_L =
      kernel.ι (cokernel.desc (L.d (-1) 0) (L.d 0 1) (L.d_comp_d (-1) 0 1)) := by simp [eLk, eLk_hom]
  have s2k : CategoryTheory.ShortComplex.rightHomologyMap'
        ((HomologicalComplex.shortComplexFunctor' A (ComplexShape.up ℤ) (-1) 0 1).map f)
        (CategoryTheory.ShortComplex.RightHomologyData.ofHasCokernelOfHasKernel (K.sc' (-1) 0 1))
        (CategoryTheory.ShortComplex.RightHomologyData.ofHasCokernelOfHasKernel (L.sc' (-1) 0 1)) ≫
        kernel.ι (cokernel.desc (L.d (-1) 0) (L.d 0 1) (L.d_comp_d (-1) 0 1)) =
      kernel.ι (cokernel.desc (K.d (-1) 0) (K.d 0 1) (K.d_comp_d (-1) 0 1)) ≫
        (((goodTruncationArrow A).map f).left) := by
    rw [← hιL, CategoryTheory.ShortComplex.rightHomologyι_naturality', hιK, hOp]
    rfl
  have s5k : (Limits.kernel.map D_K D_L (((goodTruncationArrow A).map f).left)
        (((goodTruncationArrow A).map f).right) (((goodTruncationArrow A).map f).w).symm) ≫
        kernel.ι D_L =
      kernel.ι D_K ≫ (((goodTruncationArrow A).map f).left) := by
    simp [Limits.kernel.map]
    rfl
  have s1 : cokernel.π D_K ≫ eK.hom =
      cokernel.π (kernel.lift (K.d 1 2) (K.d 0 1) (K.d_comp_d 0 1 2)) := by simp [eK, eK_hom]
  have s2 : cokernel.π (kernel.lift (K.d 1 2) (K.d 0 1) (K.d_comp_d 0 1 2)) ≫
        CategoryTheory.ShortComplex.leftHomologyMap'
          ((HomologicalComplex.shortComplexFunctor' A (ComplexShape.up ℤ) 0 1 2).map f)
          (CategoryTheory.ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel (K.sc' 0 1 2))
          (CategoryTheory.ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel (L.sc' 0 1 2)) =
      CategoryTheory.ShortComplex.cyclesMap'
          ((HomologicalComplex.shortComplexFunctor' A (ComplexShape.up ℤ) 0 1 2).map f)
          (CategoryTheory.ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel (K.sc' 0 1 2))
          (CategoryTheory.ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel (L.sc' 0 1 2)) ≫
        cokernel.π (kernel.lift (L.d 1 2) (L.d 0 1) (L.d_comp_d 0 1 2)) := by
    rw [← hπK, CategoryTheory.ShortComplex.leftHomologyπ_naturality', hπL]
  have s4 : cokernel.π (kernel.lift (L.d 1 2) (L.d 0 1) (L.d_comp_d 0 1 2)) ≫ eL.inv =
      cokernel.π D_L := by simp [eL, eL_inv]
  have s5 : cokernel.π D_K ≫ Limits.cokernel.map D_K D_L (((goodTruncationArrow A).map f).left)
        (((goodTruncationArrow A).map f).right) (((goodTruncationArrow A).map f).w) =
      (((goodTruncationArrow A).map f).right) ≫ cokernel.π D_L := by
    simp [Limits.cokernel.map]
    rfl
  have hlast : eK.hom ≫ CategoryTheory.ShortComplex.leftHomologyMap'
        ((HomologicalComplex.shortComplexFunctor' A (ComplexShape.up ℤ) 0 1 2).map f)
        (CategoryTheory.ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel (K.sc' 0 1 2))
        (CategoryTheory.ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel (L.sc' 0 1 2)) ≫ eL.inv =
      Limits.cokernel.map D_K D_L (((goodTruncationArrow A).map f).left)
        (((goodTruncationArrow A).map f).right) (((goodTruncationArrow A).map f).w) := by
    apply (cancel_epi (cokernel.π D_K)).1
    rw [← Category.assoc, s1, ← Category.assoc, s2, hCyc]
    have hAssoc : ((((goodTruncationArrow A).map f).right ≫
          cokernel.π (kernel.lift (L.d 1 2) (L.d 0 1) (L.d_comp_d 0 1 2))) ≫ eL.inv) =
        (((goodTruncationArrow A).map f).right ≫
          (cokernel.π (kernel.lift (L.d 1 2) (L.d 0 1) (L.d_comp_d 0 1 2)) ≫ eL.inv)) :=
      Category.assoc _ _ _
    exact hAssoc.trans ((congrArg (fun m => ((goodTruncationArrow A).map f).right ≫ m) s4).trans s5.symm)
  have hconjD : HKD.hom ≫ HomologicalComplex.homologyMap f 1 ≫ HLD.inv =
      Limits.cokernel.map D_K D_L (((goodTruncationArrow A).map f).left)
        (((goodTruncationArrow A).map f).right) (((goodTruncationArrow A).map f).w) := by
    calc HKD.hom ≫ HomologicalComplex.homologyMap f 1 ≫ HLD.inv
      = eK.hom ≫ ((CategoryTheory.ShortComplex.homologyIsoCokernelLift
            (K.sc' 0 1 2)).inv ≫ ((K.homologyIsoSc' 0 1 2 hi1 hk1).inv ≫
            HomologicalComplex.homologyMap f 1 ≫ (L.homologyIsoSc' 0 1 2 hi1 hk1).hom) ≫
            (CategoryTheory.ShortComplex.homologyIsoCokernelLift (L.sc' 0 1 2)).hom) ≫ eL.inv := by simp [HKD, HLD]
      _ = eK.hom ≫ ((CategoryTheory.ShortComplex.homologyIsoCokernelLift
            (K.sc' 0 1 2)).inv ≫
            (CategoryTheory.ShortComplex.homologyMap
              ((HomologicalComplex.shortComplexFunctor' A (ComplexShape.up ℤ) 0 1 2).map f) ≫
              (CategoryTheory.ShortComplex.homologyIsoCokernelLift (L.sc' 0 1 2)).hom)) ≫ eL.inv := by rw [hmid1]
      _ = eK.hom ≫ CategoryTheory.ShortComplex.leftHomologyMap'
            ((HomologicalComplex.shortComplexFunctor' A (ComplexShape.up ℤ) 0 1 2).map f)
            (CategoryTheory.ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel (K.sc' 0 1 2))
            (CategoryTheory.ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel (L.sc' 0 1 2)) ≫ eL.inv := by rw [hmid1L]
      _ = Limits.cokernel.map D_K D_L (((goodTruncationArrow A).map f).left)
            (((goodTruncationArrow A).map f).right) (((goodTruncationArrow A).map f).w) := hlast
  have hlast0 : eKk.hom ≫ CategoryTheory.ShortComplex.rightHomologyMap'
        ((HomologicalComplex.shortComplexFunctor' A (ComplexShape.up ℤ) (-1) 0 1).map f)
        (CategoryTheory.ShortComplex.RightHomologyData.ofHasCokernelOfHasKernel (K.sc' (-1) 0 1))
        (CategoryTheory.ShortComplex.RightHomologyData.ofHasCokernelOfHasKernel (L.sc' (-1) 0 1)) ≫ eLk.inv =
      Limits.kernel.map D_K D_L (((goodTruncationArrow A).map f).left)
        (((goodTruncationArrow A).map f).right) (((goodTruncationArrow A).map f).w).symm := by
    apply (cancel_mono (kernel.ι D_L)).1
    simp only [Category.assoc]
    rw [s4k, s2k]
    have hAssocK : eKk.hom ≫ (kernel.ι (cokernel.desc (K.d (-1) 0) (K.d 0 1) (K.d_comp_d (-1) 0 1)) ≫
          (((goodTruncationArrow A).map f).left)) =
        ((eKk.hom ≫ kernel.ι (cokernel.desc (K.d (-1) 0) (K.d 0 1) (K.d_comp_d (-1) 0 1))) ≫
          (((goodTruncationArrow A).map f).left)) := (Category.assoc _ _ _).symm
    exact hAssocK.trans ((congrArg (fun m => m ≫ (((goodTruncationArrow A).map f).left)) s1k).trans s5k.symm)
  have hconjDk : HKDk.hom ≫ HomologicalComplex.homologyMap f 0 ≫ HLDk.inv =
      Limits.kernel.map D_K D_L (((goodTruncationArrow A).map f).left)
        (((goodTruncationArrow A).map f).right) (((goodTruncationArrow A).map f).w).symm := by
    calc HKDk.hom ≫ HomologicalComplex.homologyMap f 0 ≫ HLDk.inv
      = eKk.hom ≫ ((CategoryTheory.ShortComplex.homologyIsoKernelDesc
            (K.sc' (-1) 0 1)).inv ≫ ((K.homologyIsoSc' (-1) 0 1 hi0 hk0).inv ≫
            HomologicalComplex.homologyMap f 0 ≫ (L.homologyIsoSc' (-1) 0 1 hi0 hk0).hom) ≫
            (CategoryTheory.ShortComplex.homologyIsoKernelDesc (L.sc' (-1) 0 1)).hom) ≫ eLk.inv := by simp [HKDk, HLDk]
      _ = eKk.hom ≫ ((CategoryTheory.ShortComplex.homologyIsoKernelDesc
            (K.sc' (-1) 0 1)).inv ≫
            (CategoryTheory.ShortComplex.homologyMap
              ((HomologicalComplex.shortComplexFunctor' A (ComplexShape.up ℤ) (-1) 0 1).map f) ≫
              (CategoryTheory.ShortComplex.homologyIsoKernelDesc (L.sc' (-1) 0 1)).hom)) ≫ eLk.inv := by rw [hmid0]
      _ = eKk.hom ≫ CategoryTheory.ShortComplex.rightHomologyMap'
            ((HomologicalComplex.shortComplexFunctor' A (ComplexShape.up ℤ) (-1) 0 1).map f)
            (CategoryTheory.ShortComplex.RightHomologyData.ofHasCokernelOfHasKernel (K.sc' (-1) 0 1))
            (CategoryTheory.ShortComplex.RightHomologyData.ofHasCokernelOfHasKernel (L.sc' (-1) 0 1)) ≫ eLk.inv := by rw [hmid0R]
      _ = Limits.kernel.map D_K D_L (((goodTruncationArrow A).map f).left)
            (((goodTruncationArrow A).map f).right) (((goodTruncationArrow A).map f).w).symm := hlast0
  exact ⟨HKDk, HLDk, HKD, HLD, hconjDk.symm, hconjD.symm⟩

/-- In an abelian category, a quasi-isomorphism of cochain complexes induces isomorphisms on the
kernel and cokernel of its good truncation arrow. -/
@[blueprint "truncated_picard_pushforward_kernel_cokernel_iso"]
theorem truncatedPicardPushforward_kernel_cokernel_iso
    (T : @CochainComplex (A) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _ ⥤
        Arrow (A))
    (W : MorphismProperty (@CochainComplex (A) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _))
    (hT : T = transportedGoodTruncationArrow (A := A)
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive))
    (hW : W = (by
      letI : HasZeroMorphisms (A) :=
        @Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive
      exact HomologicalComplex.quasiIso (A) (.up ℤ))) :
    ∀ {K L} (f : K ⟶ L), W f →
      IsIso (Limits.kernel.map (T.obj K).hom (T.obj L).hom
        (T.map f).left (T.map f).right ((T.map f).w).symm) ∧
      IsIso (Limits.cokernel.map (T.obj K).hom (T.obj L).hom
        (T.map f).left (T.map f).right (T.map f).w) := by
  intro K L f hf
  subst hT
  subst hW
  haveI : QuasiIso f := hf
  have hT_eq : transportedGoodTruncationArrow (A := A)
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) = goodTruncationArrow A := by
    rfl
  have him1 : IsIso (HomologicalComplex.homologyMap f 1) :=
    (quasiIsoAt_iff_isIso_homologyMap f 1).mp (QuasiIso.quasiIsoAt 1)
  have him0 : IsIso (HomologicalComplex.homologyMap f 0) :=
    (quasiIsoAt_iff_isIso_homologyMap f 0).mp (QuasiIso.quasiIsoAt 0)
  obtain ⟨e0K, e0L, e1K, e1L, h0, h1⟩ := goodTruncationArrow_kernel_cokernel_map_conj f
  have hker : IsIso (Limits.kernel.map ((goodTruncationArrow A).obj K).hom
      ((goodTruncationArrow A).obj L).hom (((goodTruncationArrow A).map f).left)
      (((goodTruncationArrow A).map f).right) (((goodTruncationArrow A).map f).w).symm) := by
    rw [h0]
    infer_instance
  have hcoker : IsIso (Limits.cokernel.map ((goodTruncationArrow A).obj K).hom
      ((goodTruncationArrow A).obj L).hom (((goodTruncationArrow A).map f).left)
      (((goodTruncationArrow A).map f).right) (((goodTruncationArrow A).map f).w)) := by
    rw [h1]
    infer_instance
  rw [hT_eq]
  exact ⟨hker, hcoker⟩

end HodgeAtoms.Stack
