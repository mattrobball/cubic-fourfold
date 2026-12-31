module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.good_truncation_map_iso

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

/-- Composition of the good-truncation comparisons for two exact functors agrees
with the comparison for their composite. -/
@[blueprint "good_truncation_nat_iso_comp"]
theorem goodTruncationArrowMapIso_comp {A B C : Type*} [Category* A] [Category* B]
    [Category* C] [HasZeroMorphisms A] [HasZeroMorphisms B] [HasZeroMorphisms C]
    [HasKernels A] [HasCokernels A] [HasKernels B] [HasCokernels B]
    [HasKernels C] [HasCokernels C] (G : A ⥤ B) (H : B ⥤ C)
    [G.PreservesZeroMorphisms] [H.PreservesZeroMorphisms]
    [PreservesFiniteLimits G] [PreservesFiniteLimits H]
    [PreservesFiniteColimits G] [PreservesFiniteColimits H]
    (K : CochainComplex A ℤ) :
    H.mapArrow.mapIso (goodTruncationArrowMapIso G K) ≪≫
        goodTruncationArrowMapIso H ((G.mapHomologicalComplex (.up ℤ)).obj K) =
      goodTruncationArrowMapIso (G ⋙ H) K := by
  have hπG := PreservesCokernel.π_iso_hom G (K.d (-1) 0)
  have hπH := PreservesCokernel.π_iso_hom H (G.map (K.d (-1) 0))
  have hπGH := PreservesCokernel.π_iso_hom (G ⋙ H) (K.d (-1) 0)
  haveI : Epi ((G ⋙ H).map (cokernel.π (K.d (-1) 0))) := by
    have h : (G ⋙ H).map (cokernel.π (K.d (-1) 0)) =
        cokernel.π ((G ⋙ H).map (K.d (-1) 0)) ≫
          (PreservesCokernel.iso (G ⋙ H) (K.d (-1) 0)).inv := by
      rw [← hπGH, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [h]
    infer_instance
  have hleft : H.map (PreservesCokernel.iso G (K.d (-1) 0)).hom ≫
        (PreservesCokernel.iso H (G.map (K.d (-1) 0))).hom =
      (PreservesCokernel.iso (G ⋙ H) (K.d (-1) 0)).hom := by
    apply (cancel_epi ((G ⋙ H).map (cokernel.π (K.d (-1) 0)))).mp
    calc (G ⋙ H).map (cokernel.π (K.d (-1) 0)) ≫
          (H.map (PreservesCokernel.iso G (K.d (-1) 0)).hom ≫
            (PreservesCokernel.iso H (G.map (K.d (-1) 0))).hom)
        = H.map (G.map (cokernel.π (K.d (-1) 0)) ≫
            (PreservesCokernel.iso G (K.d (-1) 0)).hom) ≫
            (PreservesCokernel.iso H (G.map (K.d (-1) 0))).hom := by
          rw [Functor.comp_map, ← Category.assoc, ← H.map_comp]
      _ = H.map (cokernel.π (G.map (K.d (-1) 0))) ≫
            (PreservesCokernel.iso H (G.map (K.d (-1) 0))).hom := by
          rw [hπG]
      _ = cokernel.π (H.map (G.map (K.d (-1) 0))) := hπH
      _ = (G ⋙ H).map (cokernel.π (K.d (-1) 0)) ≫
            (PreservesCokernel.iso (G ⋙ H) (K.d (-1) 0)).hom :=
          (PreservesCokernel.π_iso_hom (G ⋙ H) (K.d (-1) 0)).symm
  have hιG : (PreservesKernel.iso G (K.d 1 2)).hom ≫ kernel.ι (G.map (K.d 1 2)) =
      G.map (kernel.ι (K.d 1 2)) := by
    rw [PreservesKernel.iso_hom]
    exact kernelComparison_comp_ι _ _
  have hιH : (PreservesKernel.iso H (G.map (K.d 1 2))).hom ≫
        kernel.ι (H.map (G.map (K.d 1 2))) =
      H.map (kernel.ι (G.map (K.d 1 2))) := by
    rw [PreservesKernel.iso_hom]
    exact kernelComparison_comp_ι _ _
  have hιGH : (PreservesKernel.iso (G ⋙ H) (K.d 1 2)).hom ≫
        kernel.ι ((G ⋙ H).map (K.d 1 2)) =
      (G ⋙ H).map (kernel.ι (K.d 1 2)) := by
    rw [PreservesKernel.iso_hom]
    exact kernelComparison_comp_ι _ _
  have hright : H.map (PreservesKernel.iso G (K.d 1 2)).hom ≫
        (PreservesKernel.iso H (G.map (K.d 1 2))).hom =
      (PreservesKernel.iso (G ⋙ H) (K.d 1 2)).hom := by
    apply (cancel_mono (kernel.ι ((G ⋙ H).map (K.d 1 2)))).mp
    calc (H.map (PreservesKernel.iso G (K.d 1 2)).hom ≫
            (PreservesKernel.iso H (G.map (K.d 1 2))).hom) ≫
          kernel.ι ((G ⋙ H).map (K.d 1 2))
        = (G ⋙ H).map (kernel.ι (K.d 1 2)) := by
          simp only [Category.assoc, Functor.comp_map, hιH, ← H.map_comp, hιG]
      _ = (PreservesKernel.iso (G ⋙ H) (K.d 1 2)).hom ≫
            kernel.ι ((G ⋙ H).map (K.d 1 2)) := hιGH.symm
  apply Iso.ext
  apply Arrow.hom_ext
  · exact hleft
  · exact hright

end HodgeAtoms.Stack
