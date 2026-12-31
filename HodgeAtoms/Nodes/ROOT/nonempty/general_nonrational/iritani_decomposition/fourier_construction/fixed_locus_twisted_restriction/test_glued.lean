module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_paste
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

/-- Paste a normalized test of the smoothing family with the prestable
curve and transport along the clutching comparison. -/
theorem bigJFixed_test_glued {X T A B C D P E : StackInGroupoids.{u}}
    {v : St[X] ⟶ St[A]} {s : St[X] ⟶ St[T]} {w : St[T] ⟶ St[A]}
    {π : St[A] ⟶ St[B]} {h : St[A] ⟶ St[C]} {q : St[C] ⟶ St[E]} {g : St[B] ⟶ St[E]}
    {y : h ≫ q ≅ π ≫ g} {χ : v ≫ π ≅ s ≫ (w ≫ π)}
    (hy : IsTwoCartesianWithCell (F := C) (X := E) (F' := A) (X' := B) q g h π y)
    (hχ : IsTwoCartesianWithCell (F := A) (X := B) (F' := X) (X' := T) π (w ≫ π) v s χ)
    {t : St[T] ⟶ St[P]} {p : St[P] ⟶ St[D]} {j : St[P] ⟶ St[A]}
    {γ : St[D] ⟶ St[E]} {d : St[T] ⟶ St[D]}
    (α : w ≅ t ≫ j) (b : p ≫ γ ≅ (j ≫ π) ≫ g) (ζ : d ≅ t ≫ p) :
    ∃ c : (v ≫ h) ≫ q ≅ s ≫ (d ≫ γ),
      IsTwoCartesianWithCell (F := C) (X := E) (F' := X) (X' := T) q (d ≫ γ) (v ≫ h) s c ∧
      ∀ V x, let z := (s.app V).toFunctor.obj x
        cellAt c.hom V x = cellAt y.hom V ((v.app V).toFunctor.obj x) ≫
          (g.app V).toFunctor.map (cellAt χ.hom V x) ≫
          (g.app V).toFunctor.map ((π.app V).toFunctor.map (cellAt α.hom V z)) ≫
          cellAt b.inv V ((t.app V).toFunctor.obj z) ≫
          (γ.app V).toFunctor.map (cellAt ζ.inv V z) := by
  let e : (w ≫ π) ≫ g ≅ d ≫ γ :=
    ((α ▷ᵢ π) ▷ᵢ g) ≪≫ ((α_ t j π) ▷ᵢ g) ≪≫ (α_ t (j ≫ π) g) ≪≫
    (t ◁ᵢ b.symm) ≪≫ (α_ t p γ).symm ≪≫ (ζ.symm ▷ᵢ γ)
  obtain ⟨_,hc,he⟩ := bigJFixed_test_paste hy hχ
  obtain ⟨c,hh,hm⟩ := bigJFixed_test_bottom hc e
  refine ⟨c,hh,fun V x => ?_⟩
  rw [hm, he, Category.assoc]
  simp only [e, cellAt_trans_hom, cellAt_whiskerLeftIso_hom, cellAt_whiskerRightIso_hom,
    Iso.symm_hom]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp, Category.id_comp]
end HodgeAtoms.Stack
