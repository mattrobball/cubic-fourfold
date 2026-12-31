module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.HomologicalComplex

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

/-- Good truncation to degrees zero and one, viewed as a single arrow. -/
@[blueprint "good_truncation_arrow"]
def goodTruncationArrow (A : Type*) [Category* A] [HasZeroMorphisms A]
    [HasKernels A] [HasCokernels A] : CochainComplex A ℤ ⥤ Arrow A where
  obj K := Arrow.mk (cokernel.desc (K.d (-1) 0)
    (kernel.lift (K.d 1 2) (K.d 0 1) (K.d_comp_d 0 1 2)) (by
      apply (cancel_mono (kernel.ι (K.d 1 2))).1
      simp))
  map {K L} f := Arrow.homMk
    (cokernel.map (K.d (-1) 0) (L.d (-1) 0) (f.f (-1)) (f.f 0) (f.comm (-1) 0))
    (kernel.map (K.d 1 2) (L.d 1 2) (f.f 1) (f.f 2) (f.comm 1 2).symm) (by
      apply (cancel_epi (cokernel.π (K.d (-1) 0))).1
      apply (cancel_mono (kernel.ι (L.d 1 2))).1
      simp)
  map_id K := by
    ext
    · apply (cancel_epi (cokernel.π (K.d (-1) 0))).1
      simp
    · apply (cancel_mono (kernel.ι (K.d 1 2))).1
      simp
  map_comp {K L M} f g := by
    ext
    · apply (cancel_epi (cokernel.π (K.d (-1) 0))).1
      simp
    · apply (cancel_mono (kernel.ι (M.d 1 2))).1
      simp

end HodgeAtoms
