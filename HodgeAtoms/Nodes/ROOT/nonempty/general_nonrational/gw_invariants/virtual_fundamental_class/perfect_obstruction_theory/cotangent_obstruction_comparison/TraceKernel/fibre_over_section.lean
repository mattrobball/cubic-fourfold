module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.Deformation.AlgebraExtension.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Sites.Over
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.WeakSerreSets.OverPullbackLimits
import Mathlib.Algebra.Category.Ring.Limits

public section

open CategoryTheory Opposite Stacks.Deformation

namespace HodgeAtoms.Stack

universe u

/-- A splitting over the target of a square-zero extension lifts to a splitting of its
restriction along a map of algebras, on every slice. -/
theorem traceKernel_fibre_over_lift
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    {A B R E E' : Sheaf J CommRingCat.{u}} {a : A ⟶ B} {g : B ⟶ R}
    {h : E ⟶ E'} {r : E ⟶ B} {r' : E' ⟶ R} {c : A ⟶ E} {c' : A ⟶ E'}
    (ha : c ≫ h = c') (hc : c ≫ r = a) (hpb : IsPullback h r r' g) (V : C) :
    let F := J.overPullback CommRingCat.{u} V
    ∀ l : F.obj B ⟶ F.obj E', l ≫ F.map r' = F.map g → F.map a ≫ l = F.map c' →
      ∃ s : F.obj B ⟶ F.obj E, s ≫ F.map r = 𝟙 _ ∧ F.map a ≫ s = F.map c ∧
        s ≫ F.map h = l := by
  intro F l hl hal
  have hF : IsPullback (F.map h) (F.map r) (F.map r') (F.map g) := hpb.map F
  have w : l ≫ F.map r' = 𝟙 _ ≫ F.map g := by rw [hl, Category.id_comp]
  refine ⟨hF.lift l (𝟙 _) w, hF.lift_snd _ _ _, hF.hom_ext ?_ ?_, hF.lift_fst _ _ _⟩
  · rw [Category.assoc, hF.lift_fst, hal, ← F.map_comp, ha]
  · rw [Category.assoc, hF.lift_snd, Category.comp_id, ← F.map_comp, hc]

/-- Splittings over the target of an algebra extension lift to its restriction along a map
of algebras on every slice, and the difference of two sections with the same reduction is
detected in the original extension. -/
theorem traceKernel_fibre_over_section
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    {A B R : Sheaf J CommRingCat.{u}} (a : A ⟶ B) (g : B ⟶ R)
    {M : SheafOfModules.{u} ((sheafCompose J (forget₂ CommRingCat RingCat)).obj R)}
    (P : AlgebraExtension (a ≫ g) M)
    (Q : AlgebraExtension a ((SheafOfModules.restrictScalars
        ((sheafCompose J (forget₂ CommRingCat RingCat)).map g)).obj M))
    (h : Q.extension ⟶ P.extension)
    (ha : Q.algebraMap ≫ h = P.algebraMap) (_hr : h ≫ P.reduction = Q.reduction ≫ g)
    (hinc : ∀ (U : Cᵒᵖ) (m : M.val.obj U), h.hom.app U (Q.incl (U := U) m) = P.incl m)
    (hpb : IsPullback h Q.reduction P.reduction g) :
    (∀ V : C,
      let F := J.overPullback CommRingCat.{u} V
      ∀ l : F.obj B ⟶ F.obj P.extension, l ≫ F.map P.reduction = F.map g →
        F.map a ≫ l = F.map P.algebraMap →
        ∃ s : F.obj B ⟶ F.obj Q.extension, s ≫ F.map Q.reduction = 𝟙 _ ∧
          F.map a ≫ s = F.map Q.algebraMap ∧ s ≫ F.map h = l) ∧
    ∀ (U : Cᵒᵖ) (x y : Q.extension.obj.obj U) (m : M.val.obj U),
      Q.reduction.hom.app U x = Q.reduction.hom.app U y →
      h.hom.app U x - h.hom.app U y = P.incl m → x - y = Q.incl (U := U) m := by
  refine ⟨fun V => traceKernel_fibre_over_lift ha Q.algebraMap_reduction hpb V, ?_⟩
  intro U x y m hxy hm
  have h₀ : Q.reduction.hom.app U (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  obtain ⟨n, hn⟩ := Q.exists_incl (x - y) h₀
  have hnm : P.incl (U := U) n = P.incl m := by
    rw [← hinc U n, ← hm, ← map_sub]
    exact congrArg _ hn
  rw [← hn]
  exact congrArg _ (P.incl_injective hnm)

end HodgeAtoms.Stack
