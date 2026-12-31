module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_qc_bounded
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_total_qc_weak_serre_aux
public import StacksFrontier.CategoryTheory.Triangulated.KGroup.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Abelian.Basic

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped ZeroObject

namespace HodgeAtoms

universe u

/-- For a distinguished triangle `A → B → Z → A[1]` in the derived category of module
sheaves on the small étale site of a Deligne–Mumford stack, if `A` is perfect of
amplitude `[-1,0]` and every cohomology sheaf of `B` is quasi-coherent, then
`H^{-2}(Z)` is quasi-coherent. This is the quasi-coherence half of Step 2 of the
closed-immersion route (board #103861) for the cone of a map. -/
theorem obstructionConeHMinus2_isQuasicoherent
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1}
        (TauCeti.SheafOfModules.ringCatSheaf
          (HodgeAtoms.Stack.structureSheafCommRing X.toSchPseudofunctor)))]
    (A B Z : DerivedCategory.{u + 1}
      (SheafOfModules.{u + 1}
        (TauCeti.SheafOfModules.ringCatSheaf
          (HodgeAtoms.Stack.structureSheafCommRing X.toSchPseudofunctor))))
    (hA : PerfectAmplitudeComplex X hX A)
    (hB : ∀ i : ℤ, SheafOfModules.isQuasicoherent
      (TauCeti.SheafOfModules.ringCatSheaf
        (HodgeAtoms.Stack.structureSheafCommRing X.toSchPseudofunctor))
      ((DerivedCategory.homologyFunctor
        (SheafOfModules.{u + 1}
          (TauCeti.SheafOfModules.ringCatSheaf
            (HodgeAtoms.Stack.structureSheafCommRing X.toSchPseudofunctor))) i).obj B))
    (f : A ⟶ B) (g : B ⟶ Z) (h : Z ⟶ A⟦(1 : ℤ)⟧)
    (hT : Pretriangulated.Triangle.mk f g h ∈
      Pretriangulated.distinguishedTriangles) :
    SheafOfModules.isQuasicoherent
      (TauCeti.SheafOfModules.ringCatSheaf
        (HodgeAtoms.Stack.structureSheafCommRing X.toSchPseudofunctor))
      ((DerivedCategory.homologyFunctor
        (SheafOfModules.{u + 1}
          (TauCeti.SheafOfModules.ringCatSheaf
            (HodgeAtoms.Stack.structureSheafCommRing X.toSchPseudofunctor))) (-2)).obj Z) := by
  classical
  let R : Sheaf (HodgeAtoms.Stack.etaleTopology X.toSchPseudofunctor) RingCat.{u + 1} :=
    TauCeti.SheafOfModules.ringCatSheaf
      (HodgeAtoms.Stack.structureSheafCommRing X.toSchPseudofunctor)
  let C := SheafOfModules.{u + 1} R
  let H := DerivedCategory.homologyFunctor C
  haveI hWS : Stacks.CategoryTheory.ObjectProperty.IsWeakSerreClass
      (SheafOfModules.isQuasicoherent R) :=
    HodgeAtoms.Stack.isWeakSerreClass_isQuasicoherent_smallRing_aux hX
  have hAqc : ∀ i : ℤ, SheafOfModules.isQuasicoherent R ((H i).obj A) := by
    intro i
    exact (HodgeAtoms.perfectAmplitudeComplex_qc_bounded hX A hA).1 i
  have hT' : Pretriangulated.Triangle.mk f g h ∈
      Pretriangulated.distinguishedTriangles := hT
  let T : Pretriangulated.Triangle (DerivedCategory C) :=
    Pretriangulated.Triangle.mk f g h
  have hT'' : T ∈ Pretriangulated.distinguishedTriangles := hT'
  let E2 : ShortComplex C :=
    ShortComplex.mk ((H (-2)).map T.mor₁) ((H (-2)).map T.mor₂)
      (by simp only [← Functor.map_comp,
        Pretriangulated.comp_distTriang_mor_zero₁₂ _ hT'', Functor.map_zero])
  have hE2 : E2.Exact :=
    DerivedCategory.HomologySequence.exact₂ (C := C) T hT'' (-2)
  let hδ : -2 + 1 = -1 := by norm_num
  let E3 : ShortComplex C :=
    ShortComplex.mk ((H (-2)).map T.mor₂)
      (DerivedCategory.HomologySequence.δ T (-2) (-1) hδ)
      (DerivedCategory.HomologySequence.comp_δ T hT'' (-2) (-1) hδ)
  have hE3 : E3.Exact :=
    DerivedCategory.HomologySequence.exact₃ (C := C) T hT'' (-2) (-1) hδ
  let E1 : ShortComplex C :=
    ShortComplex.mk (DerivedCategory.HomologySequence.δ T (-2) (-1) hδ)
      ((H (-1)).map T.mor₁)
      (DerivedCategory.HomologySequence.δ_comp T hT'' (-2) (-1) hδ)
  have hE1 : E1.Exact :=
    DerivedCategory.HomologySequence.exact₁ (C := C) T hT'' (-2) (-1) hδ
  have hA2 : SheafOfModules.isQuasicoherent R ((H (-2)).obj A) := hAqc (-2)
  have hB2 : SheafOfModules.isQuasicoherent R ((H (-2)).obj B) := hB (-2)
  have hA1 : SheafOfModules.isQuasicoherent R ((H (-1)).obj A) := hAqc (-1)
  have hB1 : SheafOfModules.isQuasicoherent R ((H (-1)).obj B) := hB (-1)
  have hCoker2 : SheafOfModules.isQuasicoherent R (cokernel E2.f) := by
    exact CategoryTheory.ObjectProperty.prop_cokernel
      (SheafOfModules.isQuasicoherent R) E2.f hA2 hB2
  have hImage2 : SheafOfModules.isQuasicoherent R (Abelian.image E2.g) := by
    exact CategoryTheory.ObjectProperty.prop_of_iso (SheafOfModules.isQuasicoherent R)
      (Stacks.ShortComplex.cokernelIsoImage_of_exact C hE2) hCoker2
  have hKerδ : SheafOfModules.isQuasicoherent R (kernel E3.g) := by
    exact CategoryTheory.ObjectProperty.prop_of_iso (SheafOfModules.isQuasicoherent R)
      (Stacks.ShortComplex.imageIsoKernel_of_exact C hE3) hImage2
  have hKer1 : SheafOfModules.isQuasicoherent R (kernel E1.g) := by
    exact CategoryTheory.ObjectProperty.prop_kernel
      (SheafOfModules.isQuasicoherent R) E1.g hA1 hB1
  have hImageδ : SheafOfModules.isQuasicoherent R (Abelian.image E1.f) := by
    exact CategoryTheory.ObjectProperty.prop_of_iso (SheafOfModules.isQuasicoherent R)
      (Stacks.ShortComplex.imageIsoKernel_of_exact C hE1).symm hKer1
  have hCokerδ : SheafOfModules.isQuasicoherent R (cokernel E3.f) := by
    exact CategoryTheory.ObjectProperty.prop_of_iso (SheafOfModules.isQuasicoherent R)
      (Stacks.ShortComplex.cokernelIsoImage_of_exact C hE3).symm hImageδ
  let hd : E3.HomologyData := ShortComplex.HomologyData.ofAbelian E3
  have hShort : (ShortComplex.mk hd.left.i hd.right.p (hd.exact_iff_i_p_zero.1 hE3)).ShortExact :=
    hE3.shortExact hd
  have hX1 : SheafOfModules.isQuasicoherent R hd.left.K := by
    have hK : hd.left.K = kernel E3.g := by
      change (ShortComplex.LeftHomologyData.ofAbelian E3).K = kernel E3.g
      exact ShortComplex.LeftHomologyData.ofAbelian_K E3
    rw [hK]
    exact hKerδ
  have hX3 : SheafOfModules.isQuasicoherent R hd.right.Q := by
    have hQ : hd.right.Q = cokernel E3.f := by
      change (ShortComplex.RightHomologyData.ofAbelian E3).Q = cokernel E3.f
      exact ShortComplex.RightHomologyData.ofAbelian_Q E3
    rw [hQ]
    exact hCokerδ
  have hExt : (SheafOfModules.isQuasicoherent R).IsClosedUnderExtensions :=
    inferInstance
  have hZ2 : SheafOfModules.isQuasicoherent R
      (ShortComplex.mk hd.left.i hd.right.p (hd.exact_iff_i_p_zero.1 hE3)).X₂ :=
    hExt.prop_X₂_of_shortExact hShort hX1 hX3
  simpa [C, H, E3, T] using hZ2

end HodgeAtoms
