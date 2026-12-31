module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.goodTruncationArrowMapIso

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

/-- The natural isomorphism with components given by good truncation comparison. -/
noncomputable def goodTruncationNatIso {A B : Type*} [Category* A] [Category* B]
    [HasZeroMorphisms A] [HasZeroMorphisms B] [HasKernels A] [HasCokernels A]
    [HasKernels B] [HasCokernels B] (G : A ⥤ B)
    [G.PreservesZeroMorphisms] [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    goodTruncationArrow A ⋙ G.mapArrow ≅
        G.mapHomologicalComplex (.up ℤ) ⋙ goodTruncationArrow B := by
  refine NatIso.ofComponents (goodTruncationArrowMapIso G) ?_
  intro K L f
  apply Arrow.hom_ext
  · exact
      (preservesCokernelIso_comp_cokernelMap G (L.d (-1) 0) (K.d (-1) 0)
        (f.f 0) (f.f (-1)) (f.comm (-1) 0)).symm
  · change
      G.map (kernel.map (K.d 1 2) (L.d 1 2)
        (f.f 1) (f.f 2) (f.comm 1 2).symm) ≫ (PreservesKernel.iso G (L.d 1 2)).hom =
        (PreservesKernel.iso G (K.d 1 2)).hom ≫
          kernel.map (G.map (K.d 1 2)) (G.map (L.d 1 2)) (G.map (f.f 1)) (G.map (f.f 2))
            (by rw [← G.map_comp, (f.comm 1 2).symm, G.map_comp])
    simpa only [PreservesKernel.iso_hom] using
      (kernelComparison_comp_kernel_map (K.d 1 2) G (L.d 1 2)
        (f.f 1) (f.f 2) (f.comm 1 2).symm).symm

/-- The component of `goodTruncationNatIso` at a complex is the canonical
good-truncation comparison for that complex. -/
theorem goodTruncationNatIso_app {A B : Type*} [Category* A] [Category* B]
    [HasZeroMorphisms A] [HasZeroMorphisms B] [HasKernels A] [HasCokernels A]
    [HasKernels B] [HasCokernels B] (G : A ⥤ B)
    [G.PreservesZeroMorphisms] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (K : CochainComplex A ℤ) :
    (goodTruncationNatIso G).app K = goodTruncationArrowMapIso G K := by
  rfl

/-- The existing componentwise comparison of good truncation with an exact functor is natural
in the cochain complex. -/
@[blueprint "good_truncation_map_iso"]
theorem goodTruncationMapIso {A B : Type*} [Category* A] [Category* B]
    [HasZeroMorphisms A] [HasZeroMorphisms B] [HasKernels A] [HasCokernels A]
    [HasKernels B] [HasCokernels B] (G : A ⥤ B)
    [G.PreservesZeroMorphisms] [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    ∃ e : goodTruncationArrow A ⋙ G.mapArrow ≅
        G.mapHomologicalComplex (.up ℤ) ⋙ goodTruncationArrow B,
      ∀ K, e.app K = goodTruncationArrowMapIso G K :=
  ⟨goodTruncationNatIso G, fun K => goodTruncationNatIso_app G K⟩

end HodgeAtoms.Stack
