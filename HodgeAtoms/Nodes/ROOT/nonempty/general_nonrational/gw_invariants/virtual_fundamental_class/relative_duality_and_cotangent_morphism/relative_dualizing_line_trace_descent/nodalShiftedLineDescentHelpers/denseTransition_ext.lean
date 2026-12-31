module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic

public noncomputable section

open CategoryTheory Opposite

namespace HodgeAtoms

universe w v u

/-- Sections of a sheaf of modules on a slice are equal if their restrictions along every arrow from a member of a cover-dense family of the underlying site agree. -/
theorem denseTransition_ext
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{w}) {B : Type u} (D : B → C)
    (hd : (inducedFunctor D).IsCoverDense J)
    {U W : C} (M : SheafOfModules.{w} (R.over U)) (f : W ⟶ U)
    (x y : M.val.obj (op (Over.mk f)))
    (h : ∀ (b : B) (g : D b ⟶ W),
      (M.val.map (Over.homMk g rfl : Over.mk (g ≫ f) ⟶ Over.mk f).op).hom x =
      (M.val.map (Over.homMk g rfl : Over.mk (g ≫ f) ⟶ Over.mk f).op).hom y) : x = y := by
  let S := Sieve.coverByImage (inducedFunctor D) W
  have hs := (isSheaf_iff_isSheaf_of_type _ _).mp
    ((Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget AddCommGrpCat.{w})).mp M.isSheaf)
    ((Sieve.overEquiv (Over.mk f)).symm S)
    (J.overEquiv_symm_mem_over (Over.mk f) S (hd.is_cover W))
  apply hs.isSeparatedFor.ext
  intro Z a ha
  change S a.left at ha
  obtain ⟨b, m, n, e⟩ := ha
  let l : Z ⟶ Over.mk (n ≫ f) := Over.homMk m (by
    change m ≫ n ≫ f = Z.hom
    rw [← Category.assoc, e]
    exact Over.w a)
  let r : Over.mk (n ≫ f) ⟶ Over.mk f := Over.homMk n rfl
  have eq : a = l ≫ r := by ext; exact e.symm
  change M.val.presheaf.map a.op x = M.val.presheaf.map a.op y
  rw [eq, op_comp, Functor.map_comp]
  exact congrArg (fun z => M.val.presheaf.map l.op z) (h b n)

end HodgeAtoms
