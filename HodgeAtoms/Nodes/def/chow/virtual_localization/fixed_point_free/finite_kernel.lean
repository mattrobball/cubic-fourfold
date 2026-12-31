module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.GroupScheme.Kernel
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
import TauCeti.CategoryTheory.Monoidal.Grp.KernelPair
import StacksFrontier.AlgebraicGeometry.Descent.FppfLocalOnBase.Entries

public section

open CategoryTheory Limits AlgebraicGeometry CartesianMonoidalCategory

universe u

namespace HodgeAtoms.Stack

/-- A surjective fppf homomorphism of group schemes with finite kernel is finite. -/
theorem isFinite_of_fppf_of_isFinite_kernel {S : Scheme.{u}} {G H : Grp (Over S)} (f : G ⟶ H)
    [Surjective f.hom.hom.left] [Flat f.hom.hom.left] [LocallyOfFinitePresentation f.hom.hom.left]
    [IsFinite (kernel f).X.hom] : IsFinite f.hom.hom.left := by
  have := Stacks.Descent.isFinite_isStableUnderBaseChange_and_isLocalAtTarget_fpqc_fppf.{u}.2.2
  apply (MorphismProperty.IsLocalAtTarget.iff_of_forall_pullbackSnd
    (P := @IsFinite) f.hom.hom.left.singleton_mem_fppfPrecoverage).mpr
  intro U g _ hg
  cases hg
  -- Translation identifies the self-pullback over G with the projection ker(f) ×ₛ G → G.
  have hp := (TauCeti.isPullback_mul_of_isPullback_one f.hom.hom (kernel.ι f).hom.hom
    (TauCeti.GroupScheme.isPullback_kernel_hom f)).map (Over.forget S)
  simp only [Over.forget_map] at hp
  have hs : IsFinite (snd (kernel f).X G.X).left := by
    rw [Over.snd_left]
    infer_instance
  rw [← hp.isoPullback_inv_snd]
  exact IsFinite.comp_iff.mpr inferInstance

end HodgeAtoms.Stack
