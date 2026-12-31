module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Comma.Arrow

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

universe u v

set_option linter.style.haveILetI false

/-- The induced maps of a composite square of arrows on kernels and cokernels are the
composites of the induced maps. Hence a composite of two squares that induce isomorphisms on
kernels and cokernels again induces isomorphisms on kernels and cokernels. -/
theorem isIso_kernel_cokernel_map_comp {C : Type u} [Category.{v} C]
    [HasZeroMorphisms C] [HasKernels C] [HasCokernels C]
    {d e f : Arrow C} (sq1 : d ⟶ e) (sq2 : e ⟶ f)
    (hker1 : IsIso (Limits.kernel.map d.hom e.hom sq1.left sq1.right sq1.w.symm))
    (hker2 : IsIso (Limits.kernel.map e.hom f.hom sq2.left sq2.right sq2.w.symm))
    (hcoker1 : IsIso (Limits.cokernel.map d.hom e.hom sq1.left sq1.right sq1.w))
    (hcoker2 : IsIso (Limits.cokernel.map e.hom f.hom sq2.left sq2.right sq2.w)) :
    IsIso (Limits.kernel.map d.hom f.hom (sq1 ≫ sq2).left (sq1 ≫ sq2).right
      (sq1 ≫ sq2).w.symm) ∧
    IsIso (Limits.cokernel.map d.hom f.hom (sq1 ≫ sq2).left (sq1 ≫ sq2).right
      (sq1 ≫ sq2).w) := by
  have hK : Limits.kernel.map d.hom f.hom (sq1 ≫ sq2).left (sq1 ≫ sq2).right
      (sq1 ≫ sq2).w.symm =
      Limits.kernel.map d.hom e.hom sq1.left sq1.right sq1.w.symm ≫
        Limits.kernel.map e.hom f.hom sq2.left sq2.right sq2.w.symm := by
    apply (cancel_mono (Limits.kernel.ι f.hom)).1
    simp only [Category.assoc, Limits.kernel.map, Limits.kernel.lift_ι,
      Limits.kernel.lift_ι_assoc, Arrow.comp_left]
  have hC : Limits.cokernel.map d.hom f.hom (sq1 ≫ sq2).left (sq1 ≫ sq2).right
      (sq1 ≫ sq2).w =
      Limits.cokernel.map d.hom e.hom sq1.left sq1.right sq1.w ≫
        Limits.cokernel.map e.hom f.hom sq2.left sq2.right sq2.w := by
    apply (cancel_epi (Limits.cokernel.π d.hom)).1
    simp only [Category.assoc, Limits.cokernel.map, Limits.cokernel.π_desc,
      Limits.cokernel.π_desc_assoc, Arrow.comp_right]
  constructor
  · rw [hK]
    infer_instance
  · rw [hC]
    infer_instance

end HodgeAtoms.Stack
