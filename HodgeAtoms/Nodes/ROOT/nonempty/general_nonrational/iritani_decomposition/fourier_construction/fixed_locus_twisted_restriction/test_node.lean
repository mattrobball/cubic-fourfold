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

theorem bigJFixed_test_node {X T A B C D P E : StackInGroupoids.{u}}
    {v : St[X] ⟶ St[A]} {s : St[X] ⟶ St[T]} {w : St[T] ⟶ St[A]}
    {π : St[A] ⟶ St[B]} {h : St[A] ⟶ St[C]} {q : St[C] ⟶ St[E]} {g : St[B] ⟶ St[E]}
    {y : h ≫ q ≅ π ≫ g} {χ : v ≫ π ≅ s ≫ (w ≫ π)}
    {t : St[T] ⟶ St[P]} {p : St[P] ⟶ St[D]} {j : St[P] ⟶ St[A]}
    {γ : St[D] ⟶ St[E]} {d : St[T] ⟶ St[D]}
    (α : w ≅ t ≫ j) (b : p ≫ γ ≅ (j ≫ π) ≫ g) (ζ : d ≅ t ≫ p)
    {u : St[D] ⟶ St[C]} (o : u ≫ q ≅ γ) (i : p ≫ u ≅ j ≫ h)
    (c : (v ≫ h) ≫ q ≅ s ≫ (d ≫ γ))
    (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : (St[X]).obj V) (z : (St[T]).obj V)
    (r : (s.app V).toFunctor.obj x ⟶ z) (η : (v.app V).toFunctor.obj x ⟶ (w.app V).toFunctor.obj z)
    (hη : cellAt χ.hom V x ≫ ((w ≫ π).app V).toFunctor.map r = (π.app V).toFunctor.map η)
    (hb : ∀ a, cellAt b.hom V a = cellAt o.inv V ((p.app V).toFunctor.obj a) ≫
      (q.app V).toFunctor.map (cellAt i.hom V a) ≫ cellAt y.hom V ((j.app V).toFunctor.obj a))
    (hc : cellAt c.hom V x ≫ ((d ≫ γ).app V).toFunctor.map r ≫
        (γ.app V).toFunctor.map (cellAt ζ.hom V z) =
      cellAt y.hom V ((v.app V).toFunctor.obj x) ≫
        (g.app V).toFunctor.map (cellAt χ.hom V x) ≫
        (g.app V).toFunctor.map (((w ≫ π).app V).toFunctor.map r) ≫
        (g.app V).toFunctor.map ((π.app V).toFunctor.map (cellAt α.hom V z)) ≫
        cellAt b.inv V ((t.app V).toFunctor.obj z)) :
    ∃ f : ((v ≫ h).app V).toFunctor.obj x ⟶ ((t ≫ p ≫ u).app V).toFunctor.obj z,
      (q.app V).toFunctor.map f ≫ cellAt o.hom V (((t ≫ p).app V).toFunctor.obj z) =
        cellAt c.hom V x ≫ (γ.app V).toFunctor.map
          ((d.app V).toFunctor.map r ≫ cellAt ζ.hom V z) := by
  let a := (t.app V).toFunctor.obj z
  let l := η ≫ cellAt α.hom V z
  refine ⟨(h.app V).toFunctor.map l ≫ cellAt i.inv V a, ?_⟩
  have ho : cellAt o.hom V ((p.app V).toFunctor.obj a) ≫ cellAt o.inv V _ = 𝟙 _ :=
    congrArg (fun e => cellAt e V ((p.app V).toFunctor.obj a)) o.hom_inv_id
  have hi : cellAt i.inv V a ≫ cellAt i.hom V a = 𝟙 _ :=
    congrArg (fun e => cellAt e V a) i.inv_hom_id
  have hh : cellAt b.inv V a ≫ cellAt b.hom V a = 𝟙 _ :=
    congrArg (fun e => cellAt e V a) b.inv_hom_id
  have := (E.isGroupoid V.as.unop).all_isIso (cellAt b.hom V a)
  erw [CategoryTheory.Functor.map_comp (γ.app V).toFunctor,hc]
  apply (cancel_mono (cellAt b.hom V a)).mp
  simp only [Category.assoc]
  erw [hh, Category.comp_id, hb, ← Category.assoc (cellAt o.hom V _),
    ho, Category.id_comp, CategoryTheory.Functor.map_comp, Category.assoc,
    ← Category.assoc _ ((q.app V).toFunctor.map (cellAt i.hom V a)), ← CategoryTheory.Functor.map_comp,
    hi, CategoryTheory.Functor.map_id, Category.id_comp]
  erw [← Category.assoc _ ((g.app V).toFunctor.map (((w ≫ π).app V).toFunctor.map r)),
    ← CategoryTheory.Functor.map_comp, hη, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  exact (y.hom.as.app V).toNatTrans.naturality l
end HodgeAtoms.Stack
