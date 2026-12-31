module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_glued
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

/-- Transport a glued comparison along an arrow of test points, cancelling
the choice of identification of the base map. -/
theorem bigJFixed_test_collapse {X T A B C D P E : StackInGroupoids.{u}}
    {v : St[X] ⟶ St[A]} {s : St[X] ⟶ St[T]} {w : St[T] ⟶ St[A]}
    {π : St[A] ⟶ St[B]} {h : St[A] ⟶ St[C]} {q : St[C] ⟶ St[E]} {g : St[B] ⟶ St[E]}
    {y : h ≫ q ≅ π ≫ g} {χ : v ≫ π ≅ s ≫ (w ≫ π)}
    {t : St[T] ⟶ St[P]} {p : St[P] ⟶ St[D]} {j : St[P] ⟶ St[A]}
    {γ : St[D] ⟶ St[E]} {d : St[T] ⟶ St[D]}
    (α : w ≅ t ≫ j) (b : p ≫ γ ≅ (j ≫ π) ≫ g) (ζ : d ≅ t ≫ p)
    {c : (v ≫ h) ≫ q ≅ s ≫ (d ≫ γ)}
    (hc : ∀ V x, let z := (s.app V).toFunctor.obj x
        cellAt c.hom V x = cellAt y.hom V ((v.app V).toFunctor.obj x) ≫
          (g.app V).toFunctor.map (cellAt χ.hom V x) ≫
          (g.app V).toFunctor.map ((π.app V).toFunctor.map (cellAt α.hom V z)) ≫
          cellAt b.inv V ((t.app V).toFunctor.obj z) ≫
          (γ.app V).toFunctor.map (cellAt ζ.inv V z))
    (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : St[X].obj V) (z : St[T].obj V)
    (r : (s.app V).toFunctor.obj x ⟶ z) :
    cellAt c.hom V x ≫ ((d ≫ γ).app V).toFunctor.map r ≫ (γ.app V).toFunctor.map (cellAt ζ.hom V z) =
      cellAt y.hom V ((v.app V).toFunctor.obj x) ≫
      (g.app V).toFunctor.map (cellAt χ.hom V x ≫ ((w ≫ π).app V).toFunctor.map r ≫
        (π.app V).toFunctor.map (cellAt α.hom V z)) ≫ cellAt b.inv V ((t.app V).toFunctor.obj z) := by
  let x₀ := (s.app V).toFunctor.obj x
  have hz : cellAt ζ.inv V x₀ ≫ (d.app V).toFunctor.map r ≫ cellAt ζ.hom V z =
      (p.app V).toFunctor.map ((t.app V).toFunctor.map r) := by
    have he : cellAt ζ.inv V x₀ ≫ cellAt ζ.hom V x₀ = 𝟙 _ :=
      congrArg (fun l => cellAt l V x₀) ζ.inv_hom_id
    erw [(ζ.hom.as.app V).toNatTrans.naturality r, ← Category.assoc, he, Category.id_comp]
    rfl
  have ha : (w.app V).toFunctor.map r ≫ cellAt α.hom V z =
      cellAt α.hom V x₀ ≫ (j.app V).toFunctor.map ((t.app V).toFunctor.map r) :=
    (α.hom.as.app V).toNatTrans.naturality r
  have hb : (g.app V).toFunctor.map ((π.app V).toFunctor.map
      ((j.app V).toFunctor.map ((t.app V).toFunctor.map r))) ≫ cellAt b.inv V ((t.app V).toFunctor.obj z) =
      cellAt b.inv V ((t.app V).toFunctor.obj x₀) ≫
        (γ.app V).toFunctor.map ((p.app V).toFunctor.map ((t.app V).toFunctor.map r)) :=
    (b.inv.as.app V).toNatTrans.naturality ((t.app V).toFunctor.map r)
  erw [hc V x, Category.assoc, Category.assoc, Category.assoc, Category.assoc]
  have hζ := congrArg (γ.app V).toFunctor.map hz
  rw [Functor.map_comp, Functor.map_comp] at hζ
  have hα := congrArg (π.app V).toFunctor.map ha
  rw [Functor.map_comp, Functor.map_comp] at hα
  erw [hζ, Functor.map_comp (g.app V).toFunctor, hα, Functor.map_comp (g.app V).toFunctor,
    Category.assoc, Category.assoc, hb]

end HodgeAtoms.Stack
