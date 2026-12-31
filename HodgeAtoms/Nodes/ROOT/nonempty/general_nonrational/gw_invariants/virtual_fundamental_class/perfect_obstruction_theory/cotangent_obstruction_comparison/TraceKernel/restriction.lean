module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.Deformation.AlgebraExtension.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import StacksFrontier.CategoryTheory.Sites.Modules.SquareZeroPullback
import StacksFrontier.AlgebraicGeometry.Spaces.Thickenings.FirstOrderAlgebraExtension

public section

open CategoryTheory Stacks.Deformation Stacks.Sites.SqZeroPullback

namespace HodgeAtoms.Stack

universe u

/-- Restrict an algebra extension along a map of algebras, retaining the projection
to the original extension and its action on the specified module kernel. -/
theorem fibreSheaf_algebraExtension
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    {A B R : Sheaf J CommRingCat.{u}} (a : A ⟶ B) (g : B ⟶ R)
    {M : SheafOfModules.{u} ((sheafCompose J (forget₂ CommRingCat RingCat)).obj R)}
    (P : AlgebraExtension (a ≫ g) M) :
    ∃ (Q : AlgebraExtension a ((SheafOfModules.restrictScalars
        ((sheafCompose J (forget₂ CommRingCat RingCat)).map g)).obj M))
      (h : Q.extension ⟶ P.extension),
      Q.algebraMap ≫ h = P.algebraMap ∧ h ≫ P.reduction = Q.reduction ≫ g ∧
      (∀ (U : Cᵒᵖ) (m : M.val.obj U), h.hom.app U (Q.incl (U := U) m) = P.incl m) ∧
      IsPullback h Q.reduction P.reduction g := by
  let p := P.reduction
  let E := fibreSheaf p g
  let r := fibreSnd p g
  let N := (SheafOfModules.restrictScalars
    ((sheafCompose J (forget₂ CommRingCat RingCat)).map g)).obj M
  let ι : FibreInrData p M.val.presheaf :=
    { app := fun U => (P.kernelInclusion.val.app U).hom.toAddMonoidHom
      app_map := fun f n => P.incl_naturality f n
      app_injective := fun U => P.incl_injective (U := U)
      range := fun U x => ⟨P.exists_incl x, by
        rintro ⟨n, rfl⟩
        exact P.reduction_incl n⟩ }
  let L : (SheafOfModules.restrictScalars
      ((sheafCompose J (forget₂ CommRingCat RingCat)).map r)).obj N ⟶
      SheafOfModules.unit ((sheafCompose J (forget₂ CommRingCat RingCat)).obj E) := by
    refine ⟨PresheafOfModules.homMk
      { app := fun U => AddCommGrpCat.ofHom (fibreInrHom p g ι U)
        naturality := by
          intro U V f
          ext n
          exact (fibreInr_map p g ι f n).symm } ?_⟩
    intro U z n
    symm
    apply fibreMk_mul_fibreInr p g ι U z n
    have h := P.mul_incl (U := U) (fibreVal p g U z).1 n
    rw [show P.reduction.hom.app U (fibreVal p g U z).1 =
        g.hom.app U (fibreVal p g U z).2 from fibreVal_mem p g U z] at h
    exact h
  let : Presheaf.IsLocallySurjective J p.hom := P.locallySurjective
  let Q : AlgebraExtension a N :=
    AlgebraExtension.ofKernelInclusion E r (isLocallySurjective_fibreSnd p g)
      (fibreLift p g P.algebraMap a P.algebraMap_reduction)
      (fibreLift_comp_snd p g _ _ _) _ rfl L
      (fun U n => fibreSnd_fibreInr p g ι U n)
      (fun U x => (fibreSnd_app_eq_zero_iff_exists_fibreInr p g ι U x).mp)
      (fun U => fibreInr_injective p g ι U) (by
        intro U x y hx hy
        obtain ⟨n, rfl⟩ := (fibreSnd_app_eq_zero_iff_exists_fibreInr p g ι U x).mp hx
        obtain ⟨m, rfl⟩ := (fibreSnd_app_eq_zero_iff_exists_fibreInr p g ι U y).mp hy
        exact fibreInr_mul_fibreInr p g ι U n m (P.incl_mul_incl n m))
  refine ⟨Q, fibreFst p g, fibreLift_comp_fst p g _ _ P.algebraMap_reduction,
    fibreFst_comp_eq p g, ?_, IsPullback.mk' (fibreFst_comp_eq p g) ?_ ?_⟩
  · intro U m
    exact congrArg Prod.fst (fibreVal_fibreInr p g ι U m)
  · intro T x y h k
    exact fibre_hom_ext p g h k
  · intro T x y h
    exact ⟨fibreLift p g x y h, fibreLift_comp_fst p g x y h, fibreLift_comp_snd p g x y h⟩

end HodgeAtoms.Stack
