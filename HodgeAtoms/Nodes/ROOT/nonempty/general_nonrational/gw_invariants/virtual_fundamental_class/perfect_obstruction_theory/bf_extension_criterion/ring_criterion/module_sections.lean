module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Sections of the kernel of a map of sheaves of modules
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

universe w

/-- If `0 ⟶ J ⟶ M ⟶ N` is exact, a section of `M` that is killed by `M ⟶ N` comes from a unique
section of `J`. -/
theorem existsUnique_section_of_exact {C : Type w} [SmallCategory C] {τ : GrothendieckTopology C}
    {R : Sheaf τ RingCat.{w}} [HasSheafify τ AddCommGrpCat.{w}]
    [τ.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {J M N : SheafOfModules.{w} R} (ι : J ⟶ M) (d : M ⟶ N) (z : ι ≫ d = 0) [Mono ι]
    (h : (ShortComplex.mk ι d z).Exact) (U : C) (e : M.val.obj (op U))
    (he : d.val.app (op U) e = 0) :
    ∃! s : J.val.obj (op U), ι.val.app (op U) s = e := by
  let F := SheafOfModules.forget R ⋙ PresheafOfModules.evaluation R.obj (op U)
  have hex := h.map_of_mono_of_preservesKernel F (inferInstanceAs (Mono ι)) inferInstance
  have hmono : Mono (F.map ι) := inferInstance
  have hinj : Function.Injective (F.map ι) := (ModuleCat.mono_iff_injective _).1 hmono
  obtain ⟨s, hs⟩ := (ShortComplex.moduleCat_exact_iff _).1 hex e he
  exact ⟨s, hs, fun t ht => hinj (ht.trans hs.symm)⟩

end HodgeAtoms.Stack
