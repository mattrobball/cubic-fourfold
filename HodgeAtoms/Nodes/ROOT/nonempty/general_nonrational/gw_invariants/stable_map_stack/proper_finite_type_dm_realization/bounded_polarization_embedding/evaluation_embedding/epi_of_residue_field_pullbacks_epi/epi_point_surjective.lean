module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.AlgebraicGeometry.Modules.Stalk
import StacksFrontier.AlgebraicGeometry.Divisors.MultiplePointLength

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

private lemma germ_top_injective {Y : Scheme.{u}} [Unique Y] (Q : Y.Modules) (x : Y)
    {s t : Γ(Q, ⊤)} (h : Q.presheaf.germ ⊤ x trivial s = Q.presheaf.germ ⊤ x trivial t) :
    s = t := by
  obtain ⟨W, hxW, iU, iV, e⟩ := TopCat.Presheaf.germ_eq Q.presheaf x trivial trivial s t h
  obtain rfl := Stacks.AlgebraicGeometry.MultiplePointLength.eq_top_of_mem_of_subsingleton x W hxW
  rw [Subsingleton.elim iU (𝟙 _), Subsingleton.elim iV (𝟙 _)] at e
  simpa using e

/-- On a scheme with exactly one point, an epimorphism of modules is surjective on global
sections. -/
@[blueprint "point_scheme_epi_surjective_global_sections"]
theorem surjective_app_top_of_epi_of_unique {Y : Scheme.{u}} [Unique Y] {P Q : Y.Modules}
    (ψ : P ⟶ Q) [Epi ψ] : Function.Surjective (ψ.app ⊤) := by
  intro q
  let x : Y := default
  obtain ⟨m, hm⟩ := ψ.stalkₗ_surjective_of_epi x (Q.presheaf.germ ⊤ x trivial q)
  obtain ⟨U, hxU, s, rfl⟩ := P.presheaf.exists_germ_eq m
  obtain rfl := Stacks.AlgebraicGeometry.MultiplePointLength.eq_top_of_mem_of_subsingleton x U hxU
  refine ⟨s, germ_top_injective Q x ?_⟩
  rw [← hm, Scheme.Modules.Hom.stalkₗ_germ]

end HodgeAtoms
