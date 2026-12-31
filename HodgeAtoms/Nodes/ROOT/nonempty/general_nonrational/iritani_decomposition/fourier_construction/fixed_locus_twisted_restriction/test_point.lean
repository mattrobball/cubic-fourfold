module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_collapse
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_identity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_node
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
theorem bigJFixed_test_point {X A B C D P E : StackInGroupoids.{u}} {T : Scheme.{u}}
    {v : St[X] ⟶ St[A]} {s : St[X] ⟶ St[schemeStack T]} {w : St[schemeStack T] ⟶ St[A]}
    {π : St[A] ⟶ St[B]} {h : St[A] ⟶ St[C]} {q : St[C] ⟶ St[E]} {g : St[B] ⟶ St[E]}
    {y : h ≫ q ≅ π ≫ g} {χ : v ≫ π ≅ s ≫ (w ≫ π)}
    (hy : IsTwoCartesianWithCell (F := C) (X := E) (F' := A) (X' := B) q g h π y)
    (hχ : IsTwoCartesianWithCell (F := A) (X := B) (F' := X) (X' := schemeStack T) π (w ≫ π) v s χ)
    {t : St[schemeStack T] ⟶ St[P]} {p : St[P] ⟶ St[D]} {j : St[P] ⟶ St[A]}
    {γ : St[D] ⟶ St[E]} 
    (α : w ≅ t ≫ j) (b : p ≫ γ ≅ (j ≫ π) ≫ g)
    {u : St[D] ⟶ St[C]} (o : u ≫ q ≅ γ) (i : p ≫ u ≅ j ≫ h)
    (hb : ∀ V a, cellAt b.hom V a = cellAt o.inv V ((p.app V).toFunctor.obj a) ≫
      (q.app V).toFunctor.map (cellAt i.hom V a) ≫ cellAt y.hom V ((j.app V).toFunctor.obj a))
    (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : (St[X]).obj V) (z : (St[schemeStack T]).obj V)
    (r : (s.app V).toFunctor.obj x ⟶ z) (η : (v.app V).toFunctor.obj x ⟶ (w.app V).toFunctor.obj z)
    (hη : cellAt χ.hom V x ≫ ((w ≫ π).app V).toFunctor.map r = (π.app V).toFunctor.map η) :
    let m : St[schemeStack T] ⟶ St[schemeStack T] := schemeStackMap (𝟙 T)
    let d := m ≫ (t ≫ p)
    ∃ (ζ : d ≅ t ≫ p) (c : (v ≫ h) ≫ q ≅ s ≫ (d ≫ γ)),
      IsTwoCartesianWithCell (F := C) (X := E) (F' := X) (X' := schemeStack T)
        q (d ≫ γ) (v ≫ h) s c ∧
      (∀ V x, let z := (s.app V).toFunctor.obj x
        cellAt c.hom V x = cellAt y.hom V ((v.app V).toFunctor.obj x) ≫
          (g.app V).toFunctor.map (cellAt χ.hom V x) ≫
          (g.app V).toFunctor.map ((π.app V).toFunctor.map (cellAt α.hom V z)) ≫
          cellAt b.inv V ((t.app V).toFunctor.obj z) ≫
          (γ.app V).toFunctor.map (cellAt ζ.inv V z)) ∧
      (∀ V x z (r : x ⟶ z), ∃ β : (m.app V).toFunctor.obj x ⟶ z,
        (d.app V).toFunctor.map r ≫ cellAt ζ.hom V z = ((t ≫ p).app V).toFunctor.map β) ∧
      ∃ (f : ((v ≫ h).app V).toFunctor.obj x ⟶ ((t ≫ p ≫ u).app V).toFunctor.obj z)
        (β : ((s ≫ m).app V).toFunctor.obj x ⟶ z),
        (q.app V).toFunctor.map f ≫ cellAt o.hom V (((t ≫ p).app V).toFunctor.obj z) =
          cellAt c.hom V x ≫ (γ.app V).toFunctor.map (((t ≫ p).app V).toFunctor.map β) := by
  intro m d
  obtain ⟨ζ,hζ⟩ := bigJFixed_test_identity (t ≫ p)
  obtain ⟨c,hc,hf⟩ := bigJFixed_test_glued hy hχ α b ζ
  refine ⟨ζ,c,hc,hf,hζ,?_⟩
  have he := bigJFixed_test_collapse α b ζ hf V x z r
  rw [CategoryTheory.Functor.map_comp (g.app V).toFunctor,
    CategoryTheory.Functor.map_comp (g.app V).toFunctor, Category.assoc, Category.assoc] at he
  obtain ⟨f,h⟩ := bigJFixed_test_node α b ζ o i c V x z r η hη (hb V) he
  obtain ⟨β,hβ⟩ := hζ V _ _ r
  rw [hβ] at h
  exact ⟨f,β,h⟩
end HodgeAtoms.Stack
