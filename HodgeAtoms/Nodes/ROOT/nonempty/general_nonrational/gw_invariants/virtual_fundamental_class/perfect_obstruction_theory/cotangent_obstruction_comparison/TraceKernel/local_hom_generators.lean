module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.local_hom_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.local_hom_value

public section
namespace HodgeAtoms.Stack
open CategoryTheory MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open Functor.LaxMonoidal

universe u

set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {R : Sheaf J CommRingCat.{u}}

/-- Let `Q` be a family of sections of `N` that determines maps over `V` into
`U`. If the difference of two such maps is, on every section in `Q`, `i` applied
to the contraction with a section `z`, then the corresponding sections differ by
the image of `z` under `i`. -/
theorem localHom_sections_sub_of_generators
    (W N : SheafOfModules.{u} (ringCatSheaf R)) [ExactPairing W N]
    {U M : SheafOfModules.{u} (ringCatSheaf R)} (i : M ⟶ U) (V : C)
    (Q : ∀ Z : C, N.val.obj (op Z) → Prop)
    (hQ : ∀ x y : N.over V ⟶ U.over V,
      (∀ {Z : C} (h : Z ⟶ V) (n : N.val.obj (op Z)), Q Z n →
        x.val.app (op (Over.mk h)) n = y.val.app (op (Over.mk h)) n) → x = y)
    (s t : N.over V ⟶ U.over V) (z : (W ⊗ M).val.obj (op V))
    (hst : ∀ {Z : C} (h : Z ⟶ V) (n : N.val.obj (op Z)), Q Z n →
      (s.val.app (op (Over.mk h))).hom n - (t.val.app (op (Over.mk h))).hom n =
        (i.val.app (op Z)).hom
          (((α_ N W M).inv ≫ ε_ W N ▷ M ≫ (λ_ M).hom).val.app (op Z)
            ((μ (SheafOfModules.forget (ringCatSheaf R)) N (W ⊗ M)).app (op Z)
              (n ⊗ₜ[R.obj.obj (op Z)] (W ⊗ M).val.map h.op z)))) :
    (exists_localHom_sections W N).choose U V s - (exists_localHom_sections W N).choose U V t =
      (W ◁ i).val.app (op V) z := by
  let v := (exists_localHom_sections W N).choose
  obtain ⟨r, hr⟩ := (v M V).surjective z
  subst hr
  have hs : s = t + r ≫ i.over V := by
    refine hQ _ _ fun h n hn => ?_
    have h₁ := hst h n hn
    rw [← localHom_sections_value W N M h r n] at h₁
    exact sub_eq_iff_eq_add'.mp h₁
  have hsum : v U V s = v U V t + v U V (r ≫ i.over V) :=
    (congrArg (v U V) hs).trans (map_add (v U V) _ _)
  exact (sub_eq_iff_eq_add'.mpr hsum).trans
    ((exists_localHom_sections W N).choose_spec.2.1 i V r).symm

end HodgeAtoms.Stack
