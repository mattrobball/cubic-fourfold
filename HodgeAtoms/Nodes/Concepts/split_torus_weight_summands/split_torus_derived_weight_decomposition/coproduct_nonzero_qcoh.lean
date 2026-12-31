module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Basic
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import HodgeAtoms.Nodes.«change».«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh.api

/-!
# Quasi-coherence of the nontrivial weight coproduct

If `K` is derived quasi-coherent, a family of morphisms `incl χ : Kχ χ ⟶ K` exhibits `K`
as the coproduct of the `Kχ χ` (in the sense that `Sigma.desc incl` is an isomorphism), then
the coproduct of the summands with `χ ≠ 1` is again derived quasi-coherent, as a retract of
`K`.
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms

universe u

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory

/-- The coproduct of the nontrivial summands of a coproduct decomposition of `K` is derived
quasi-coherent whenever `K` is. -/
theorem isDmSmallQcoh_coproduct_nonzero
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (r : ℕ)
    [HasCoproducts.{u + 1} (DerivedCategory.{u + 1} (DifferentialStackModules X))]
    {K : DerivedCategory.{u + 1} (DifferentialStackModules X)}
    (hK : IsDmSmallQcoh hX K)
    (Kχ : TauCeti.SplitTorus.characterGroup (Fin r) →
      DerivedCategory.{u + 1} (DifferentialStackModules X))
    (incl : ∀ χ, Kχ χ ⟶ K)
    (hiso : IsIso (Limits.Sigma.desc
      (fun χ : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) =>
        incl χ.down))) :
    IsDmSmallQcoh hX
      (∐ fun χ : ULift.{u + 1}
        {χ : TauCeti.SplitTorus.characterGroup (Fin r) // χ ≠ 1} => Kχ χ.down.1) := by
  classical
  have hIso : IsIso (Limits.Sigma.desc
      (fun χ : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) =>
        incl χ.down)) := hiso
  let e : (∐ fun χ : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) =>
      Kχ χ.down) ≅ K :=
    asIso (Limits.Sigma.desc
      (fun χ : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) =>
        incl χ.down))
  let iMov :
      (∐ fun χ : ULift.{u + 1}
        {χ : TauCeti.SplitTorus.characterGroup (Fin r) // χ ≠ 1} =>
          Kχ χ.down.1) ⟶ K :=
    Limits.Sigma.desc (fun χ => incl χ.down.1)
  let hMap :
      (∐ fun χ : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) =>
          Kχ χ.down) ⟶
        (∐ fun χ : ULift.{u + 1}
          {χ : TauCeti.SplitTorus.characterGroup (Fin r) // χ ≠ 1} =>
            Kχ χ.down.1) :=
    Limits.Sigma.desc (fun χ : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) =>
      if h : χ.down = 1 then 0 else
        Limits.Sigma.ι (fun χ : ULift.{u + 1}
          {χ : TauCeti.SplitTorus.characterGroup (Fin r) // χ ≠ 1} => Kχ χ.down.1)
          ⟨χ.down, h⟩)
  refine isDmSmallQcoh_of_retract hX hK iMov (e.inv ≫ hMap) ?_
  apply Limits.Sigma.hom_ext
  intro j
  have h1 : Limits.Sigma.ι
      (fun χ : ULift.{u + 1}
        {χ : TauCeti.SplitTorus.characterGroup (Fin r) // χ ≠ 1} =>
          Kχ χ.down.1) j ≫ iMov = incl j.down.1 := by
    dsimp only [iMov]
    rw [Limits.Sigma.ι_comp_desc]
  have h2 : incl j.down.1 ≫ e.inv =
      Limits.Sigma.ι (fun χ : ULift.{u + 1}
          (TauCeti.SplitTorus.characterGroup (Fin r)) => Kχ χ.down)
        (ULift.up j.down.1) := by
    have h3 : Limits.Sigma.ι (fun χ : ULift.{u + 1}
          (TauCeti.SplitTorus.characterGroup (Fin r)) => Kχ χ.down)
          (ULift.up j.down.1) ≫ e.hom = incl j.down.1 := by
      dsimp only [e]
      rw [asIso_hom, Limits.Sigma.ι_comp_desc]
    rw [← h3, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h4 : Limits.Sigma.ι (fun χ : ULift.{u + 1}
        (TauCeti.SplitTorus.characterGroup (Fin r)) => Kχ χ.down)
        (ULift.up j.down.1) ≫ hMap =
      Limits.Sigma.ι (fun χ : ULift.{u + 1}
        {χ : TauCeti.SplitTorus.characterGroup (Fin r) // χ ≠ 1} =>
          Kχ χ.down.1) j := by
    dsimp only [hMap]
    rw [Limits.Sigma.ι_comp_desc]
    split_ifs with h
    · exact (j.down.2 h).elim
    · rfl
  calc Limits.Sigma.ι (fun χ : ULift.{u + 1}
        {χ : TauCeti.SplitTorus.characterGroup (Fin r) // χ ≠ 1} =>
          Kχ χ.down.1) j ≫ iMov ≫ e.inv ≫ hMap
      = (Limits.Sigma.ι (fun χ : ULift.{u + 1}
          {χ : TauCeti.SplitTorus.characterGroup (Fin r) // χ ≠ 1} =>
            Kχ χ.down.1) j ≫ iMov) ≫ e.inv ≫ hMap := by
          simp only [Category.assoc]
    _ = (incl j.down.1 ≫ e.inv) ≫ hMap := by rw [h1]; simp only [Category.assoc]
    _ = Limits.Sigma.ι (fun χ : ULift.{u + 1}
          {χ : TauCeti.SplitTorus.characterGroup (Fin r) // χ ≠ 1} =>
            Kχ χ.down.1) j := by rw [h2, h4]
    _ = Limits.Sigma.ι (fun χ : ULift.{u + 1}
          {χ : TauCeti.SplitTorus.characterGroup (Fin r) // χ ≠ 1} =>
            Kχ χ.down.1) j ≫ 𝟙 _ := by rw [Category.comp_id]

end HodgeAtoms
