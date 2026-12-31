module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_collapse
import HodgeAtoms.Nodes.«def».chow.two_cartesian_square_paste_exact
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.source.squares

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open HodgeAtoms.DmSquare
universe u
set_option backward.isDefEq.respectTransparency false
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X

/-- The pointwise comparison of two tests is preserved on the glued curves. -/
theorem bigJFixed_test_overlap {X₁ T₁ X₂ T₂ A B C D P E : StackInGroupoids.{u}}
    {π : St[A] ⟶ St[B]} {h : St[A] ⟶ St[C]} {q : St[C] ⟶ St[E]} {g : St[B] ⟶ St[E]}
    {y : h ≫ q ≅ π ≫ g} {p : St[P] ⟶ St[D]} {j : St[P] ⟶ St[A]} {γ : St[D] ⟶ St[E]}
    (b : p ≫ γ ≅ (j ≫ π) ≫ g)
    {v₁ : St[X₁] ⟶ St[A]} {s₁ : St[X₁] ⟶ St[T₁]} {w₁ : St[T₁] ⟶ St[A]}
    {χ₁ : v₁ ≫ π ≅ s₁ ≫ (w₁ ≫ π)}
    {t₁ : St[T₁] ⟶ St[P]}
    {d₁ : St[T₁] ⟶ St[D]}
    (α₁ : w₁ ≅ t₁ ≫ j) (ζ₁ : d₁ ≅ t₁ ≫ p)
    {c₁ : (v₁ ≫ h) ≫ q ≅ s₁ ≫ (d₁ ≫ γ)}
    (hc₁ : ∀ V x, let z := (s₁.app V).toFunctor.obj x
        cellAt c₁.hom V x = cellAt y.hom V ((v₁.app V).toFunctor.obj x) ≫
          (g.app V).toFunctor.map (cellAt χ₁.hom V x) ≫
          (g.app V).toFunctor.map ((π.app V).toFunctor.map (cellAt α₁.hom V z)) ≫
          cellAt b.inv V ((t₁.app V).toFunctor.obj z) ≫
          (γ.app V).toFunctor.map (cellAt ζ₁.inv V z))
    {v₂ : St[X₂] ⟶ St[A]} {s₂ : St[X₂] ⟶ St[T₂]} {w₂ : St[T₂] ⟶ St[A]}
    {χ₂ : v₂ ≫ π ≅ s₂ ≫ (w₂ ≫ π)}
    {t₂ : St[T₂] ⟶ St[P]}
    {d₂ : St[T₂] ⟶ St[D]}
    (α₂ : w₂ ≅ t₂ ≫ j) (ζ₂ : d₂ ≅ t₂ ≫ p)
    {c₂ : (v₂ ≫ h) ≫ q ≅ s₂ ≫ (d₂ ≫ γ)}
    (hc₂ : ∀ V x, let z := (s₂.app V).toFunctor.obj x
        cellAt c₂.hom V x = cellAt y.hom V ((v₂.app V).toFunctor.obj x) ≫
          (g.app V).toFunctor.map (cellAt χ₂.hom V x) ≫
          (g.app V).toFunctor.map ((π.app V).toFunctor.map (cellAt α₂.hom V z)) ≫
          cellAt b.inv V ((t₂.app V).toFunctor.obj z) ≫
          (γ.app V).toFunctor.map (cellAt ζ₂.inv V z))
    (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x₁ : St[X₁].obj V) (x₂ : St[X₂].obj V)
    (z₁ : St[T₁].obj V) (z₂ : St[T₂].obj V)
    (r₁ : (s₁.app V).toFunctor.obj x₁ ⟶ z₁) (r₂ : (s₂.app V).toFunctor.obj x₂ ⟶ z₂)
    (e : (v₁.app V).toFunctor.obj x₁ ⟶ (v₂.app V).toFunctor.obj x₂)
    (f : (t₁.app V).toFunctor.obj z₁ ⟶ (t₂.app V).toFunctor.obj z₂)
    (he : cellAt χ₁.hom V x₁ ≫ ((w₁ ≫ π).app V).toFunctor.map r₁ ≫
        (π.app V).toFunctor.map (cellAt α₁.hom V z₁ ≫ (j.app V).toFunctor.map f) =
      (π.app V).toFunctor.map e ≫ cellAt χ₂.hom V x₂ ≫ ((w₂ ≫ π).app V).toFunctor.map r₂ ≫
        (π.app V).toFunctor.map (cellAt α₂.hom V z₂)) :
    cellAt c₁.hom V x₁ ≫ ((d₁ ≫ γ).app V).toFunctor.map r₁ ≫
        (γ.app V).toFunctor.map (cellAt ζ₁.hom V z₁ ≫ (p.app V).toFunctor.map f) =
      (q.app V).toFunctor.map ((h.app V).toFunctor.map e) ≫ cellAt c₂.hom V x₂ ≫
        ((d₂ ≫ γ).app V).toFunctor.map r₂ ≫ (γ.app V).toFunctor.map (cellAt ζ₂.hom V z₂) := by
  have h₁ := bigJFixed_test_collapse α₁ b ζ₁ hc₁ V x₁ z₁ r₁
  have h₂ := bigJFixed_test_collapse α₂ b ζ₂ hc₂ V x₂ z₂ r₂
  have hb := (b.inv.as.app V).toNatTrans.naturality f
  have hy := (y.hom.as.app V).toNatTrans.naturality e
  erw [Functor.map_comp, ← Category.assoc (((d₁ ≫ γ).app V).toFunctor.map r₁), ← Category.assoc, h₁, h₂,
    Category.assoc, Category.assoc, ← hb, ← Category.assoc _ _ (cellAt b.inv V _),
    ← Functor.map_comp (g.app V).toFunctor, Category.assoc, Category.assoc,
    ← Functor.map_comp (π.app V).toFunctor, he, Functor.map_comp (g.app V).toFunctor,
    Category.assoc, ← Category.assoc, ← hy, Category.assoc]
  rfl

end HodgeAtoms.Stack
