module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.Limits

public section

open CategoryTheory Limits

namespace HodgeAtoms.Stack

universe v

/-- If a map from a free sheaf is determined by its restriction to a retract, then
generators of the kernel on the retract, together with the projected free sections,
generate its full kernel. -/
@[blueprint "slice_free_kernel_of_split"]
theorem nonempty_generatingSections_kernel_of_split {C : Type v} [SmallCategory C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{v}}
    {I : Type v} {A M : SheafOfModules.{v} R}
    (f : SheafOfModules.free (R := R) I ⟶ M)
    (g : A ⟶ M) (i : A ⟶ SheafOfModules.free (R := R) I)
    (p : SheafOfModules.free (R := R) I ⟶ A)
    (hi : i ≫ f = g) (hp : p ≫ g = f)
    (G : (kernel g).GeneratingSections) : Nonempty (kernel f).GeneratingSections := by
  classical
  let r := kernel.lift f (kernel.ι g ≫ i) (by simp [Category.assoc, hi])
  let l := kernel.lift f (𝟙 _ - p ≫ i) (by simp [Preadditive.sub_comp, Category.assoc, hi, hp])
  let q := kernel.lift g (kernel.ι f ≫ p) (by simp [Category.assoc, hp])
  have hsplit : q ≫ r + kernel.ι f ≫ l = 𝟙 (kernel f) := by
    apply (cancel_mono (kernel.ι f)).mp
    simp [r, l, q, Preadditive.add_comp, Preadditive.comp_sub]
  let d := biprod.desc (G.π ≫ r) l
  have hEpi : Epi d := by
    apply Preadditive.epi_of_cancel_zero
    intro Z z hz
    have hleft : G.π ≫ (r ≫ z) = 0 := by
      have h := congrArg (fun a => biprod.inl ≫ a) hz
      simpa [d, ← Category.assoc] using h
    have hr : r ≫ z = 0 := (cancel_epi G.π).mp (by simpa using hleft)
    have hl : l ≫ z = 0 := by
      have h := congrArg (fun a => biprod.inr ≫ a) hz
      simpa [d, ← Category.assoc] using h
    rw [← Category.id_comp z, ← hsplit]
    simp [Preadditive.add_comp, Category.assoc, hr, hl]
  let α := (SheafOfModules.freeSumIso (R := R) G.I I).symm ≪≫
    (biprod.isoCoprod _ _).symm
  let s := (kernel f).freeHomEquiv (α.hom ≫ d)
  refine ⟨⟨G.I ⊕ I, s, ?_⟩⟩
  change Epi ((kernel f).freeHomEquiv.symm ((kernel f).freeHomEquiv (α.hom ≫ d)))
  rw [Equiv.symm_apply_apply]
  infer_instance

end HodgeAtoms.Stack
