module
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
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

/-- A comparison lifted through a square can be read on any other chart
isomorphic to the lift over the test. -/
theorem bigJFixed_test_refineCell {A B C D R S T : StackInGroupoids.{u}}
    {p : St[C] ⟶ St[B]} {q : St[D] ⟶ St[B]} {g : St[A] ⟶ St[C]} {h : St[A] ⟶ St[D]}
    {f : St[S] ⟶ St[C]} {k : St[S] ⟶ St[D]} {l : St[S] ⟶ St[A]}
    {a : St[R] ⟶ St[A]} {δ : St[T] ⟶ St[R]} {e : St[T] ⟶ St[S]}
    {r : St[R] ⟶ St[C]} {s : St[R] ⟶ St[D]}
    (χ : g ≫ p ≅ h ≫ q) (β : f ≫ p ≅ k ≫ q)
    (i : l ≫ g ≅ f) (j : l ≫ h ≅ k)
    (H : ∀ V x, (p.app V).toFunctor.map (cellAt i.hom V x) ≫ cellAt β.hom V x =
      cellAt χ.hom V ((l.app V).toFunctor.obj x) ≫ (q.app V).toFunctor.map (cellAt j.hom V x))
    (E : δ ≫ a ≅ e ≫ l) (hr : a ≫ g = r) (hs : a ≫ h = s) :
    ∃ γ : r ≫ p ≅ s ≫ q, ∀ V (x : St[T].obj V),
      ∃ (b₁ : (r.app V).toFunctor.obj ((δ.app V).toFunctor.obj x) ⟶
            (f.app V).toFunctor.obj ((e.app V).toFunctor.obj x))
        (b₂ : (s.app V).toFunctor.obj ((δ.app V).toFunctor.obj x) ⟶
            (k.app V).toFunctor.obj ((e.app V).toFunctor.obj x)),
        cellAt γ.hom V ((δ.app V).toFunctor.obj x) ≫ (q.app V).toFunctor.map b₂ =
          (p.app V).toFunctor.map b₁ ≫ cellAt β.hom V ((e.app V).toFunctor.obj x) := by
  subst r s
  refine ⟨(α_ a g p) ≪≫ (a ◁ᵢ χ) ≪≫ (α_ a h q).symm, ?_⟩
  intro V x
  let y := (e.app V).toFunctor.obj x
  let m := cellAt E.hom V x
  refine ⟨(g.app V).toFunctor.map m ≫ cellAt i.hom V y,
    (h.app V).toFunctor.map m ≫ cellAt j.hom V y, ?_⟩
  have n := (χ.hom.as.app V).toNatTrans.naturality m
  simp only [cellAt_trans_hom, cellAt_whiskerLeftIso_hom, Iso.symm_hom]
  erw [Category.id_comp, Category.comp_id, Functor.map_comp, Functor.map_comp,
    Category.assoc, H V y, ← Category.assoc, ← Category.assoc, n]
  rfl

end HodgeAtoms.Stack
