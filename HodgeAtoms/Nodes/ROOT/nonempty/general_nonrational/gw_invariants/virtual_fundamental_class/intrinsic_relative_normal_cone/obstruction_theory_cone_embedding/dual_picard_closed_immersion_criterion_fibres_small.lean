module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.FiberedCategory.Fiber

/-!
# Fibres of a category mapping fully faithfully over the base
-/

public section

open CategoryTheory

namespace HodgeAtoms

/-- A fully faithful functor over the base transports essential smallness of a fibre of the
target to the corresponding fibre of the source. -/
theorem essentiallySmall_fiber_of_fully_faithful {E E' D : Type*} [Category* E] [Category* E']
    [Category* D] (M : E ⥤ E') (p : E ⥤ D) (q : E' ⥤ D) (e : M ⋙ q = p) [M.Full] [M.Faithful]
    (U : D) [EssentiallySmall.{w} (q.Fiber U)] : EssentiallySmall.{w} (p.Fiber U) := by
  subst e
  have hF : (Functor.Fiber.fiberInclusion (p := M ⋙ q) (S := U) ⋙ M) ⋙ q =
      (Functor.const ((M ⋙ q).Fiber U)).obj U :=
    Functor.Fiber.fiberInclusion_comp_eq_const
  let Φ : (M ⋙ q).Fiber U ⥤ q.Fiber U := Functor.Fiber.inducedFunctor hF
  have hΦ : Φ ⋙ Functor.Fiber.fiberInclusion =
      Functor.Fiber.fiberInclusion (p := M ⋙ q) (S := U) ⋙ M :=
    Functor.Fiber.inducedFunctor_comp hF
  have : Φ.Faithful := by
    have : (Φ ⋙ Functor.Fiber.fiberInclusion).Faithful := by
      rw [hΦ]
      infer_instance
    exact Functor.Faithful.of_comp Φ Functor.Fiber.fiberInclusion
  have : Φ.Full := by
    refine ⟨fun {a b} ψ => ?_⟩
    let ψ' : M.obj a.1 ⟶ M.obj b.1 := Functor.Fiber.fiberInclusion.map ψ
    have hψ : q.IsHomLift (𝟙 U) ψ' := ψ.2
    have hφ : q.IsHomLift (𝟙 U) (M.map (M.preimage ψ')) := by
      rw [M.map_preimage]
      exact hψ
    have hlift : (M ⋙ q).IsHomLift (𝟙 U) (M.preimage ψ') :=
      IsHomLift.of_fac' (M ⋙ q) (𝟙 U) (M.preimage ψ') a.2 b.2
        (IsHomLift.fac' q (𝟙 U) (M.map (M.preimage ψ')))
    refine ⟨⟨M.preimage ψ', hlift⟩, ?_⟩
    apply Functor.Fiber.hom_ext
    exact M.map_preimage ψ'
  exact essentiallySmall_of_fully_faithful Φ

end HodgeAtoms
