module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_cell_test
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.source.squares
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

local notation "fib[" f "," V "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f V)
open HodgeAtoms.DmSquare
open CategoryTheory.Bicategory
local notation "St" => StackInGroupoids.toSchPseudofunctor
theorem bigJFixed_loop_pointwise {N S Q Z T C B U X T₀ L D : StackInGroupoids.{0}}
    {i : St N ⟶ St U} {π : St U ⟶ St S}
    {n : St L ⟶ St N} {r : St Q ⟶ St N} {t : St T₀ ⟶ St Q}
    {j : St T ⟶ St Z} {l : St Z ⟶ St L} {u : St L ⟶ St X}
    {h : St U ⟶ St C} {q : St C ⟶ St B} {g : St S ⟶ St B} {p : St Q ⟶ St D}
    {γ : St D ⟶ St B} {v : St X ⟶ St U} {E : St T ⟶ St T₀}
    {a : St T₀ ⟶ St L} {a₀ : St T₀ ⟶ St X}
    (y : h ≫ q ≅ π ≫ g) (d : p ≫ γ ≅ (r ≫ i ≫ π) ≫ g)
    (ν : (E ≫ t) ≫ r ≅ j ≫ (l ≫ n)) (A : (l ≫ n) ≫ i ≅ (l ≫ u) ≫ v)
    (e : n ≫ i ≅ u ≫ v) (ζ : a ≫ n ≅ t ≫ r) (p₀ : a₀ ≅ a ≫ u)
    (M : j ≫ (l ≫ u) ≅ E ≫ a₀) (η : p ≅ p) (ε : a₀ ≫ (v ≫ h) ≅ a₀ ≫ (v ≫ h))
    (hE : ∀ V x, cellAt A.hom V x = cellAt e.hom V (fib[l,V].obj x))
    (hν : ∀ V x,
      let b := fib[E,V].obj x
      let z := fib[a,V].obj b
      let w := fib[l,V].obj (fib[j,V].obj x)
      (fib[v,V].map (cellAt M.hom V x) ≫ fib[v,V].map (cellAt p₀.hom V b) ≫
        cellAt e.inv V z ≫ fib[i,V].map (cellAt ζ.hom V b)) ≫
        fib[i,V].map (cellAt ν.hom V x) ≫ cellAt e.hom V w = 𝟙 _)
    (hε : ∀ V x (m : fib[a₀,V].obj x ⟶ fib[u,V].obj (fib[a,V].obj x)),
      let z := fib[t,V].obj x
      let α := fib[h,V].map (fib[v,V].map m ≫ cellAt e.inv V (fib[a,V].obj x) ≫
        fib[i,V].map (cellAt ζ.hom V x))
      (fib[q,V].map α ≫ cellAt y.hom V (fib[r ≫ i,V].obj z) ≫ cellAt d.inv V z) ≫
        fib[γ,V].map (cellAt η.inv V z) =
      fib[q,V].map (cellAt ε.hom V x) ≫ fib[q,V].map α ≫
        cellAt y.hom V (fib[r ≫ i,V].obj z) ≫ cellAt d.inv V z) :
    ∀ V x,
      let z := fib[E ≫ t,V].obj x
      let o := fib[v,V].obj (fib[E ≫ a₀,V].obj x)
      ∃ α : o ⟶ fib[i,V].obj (fib[r,V].obj z),
        let L := fib[q,V].map (fib[h,V].map α) ≫ cellAt y.hom V (fib[i,V].obj (fib[r,V].obj z)) ≫
          cellAt d.inv V z
        (fib[v,V].map (cellAt M.hom V x) ≫ α) ≫ fib[i,V].map (cellAt ν.hom V x) ≫
          cellAt A.hom V (fib[j,V].obj x) = 𝟙 _ ∧
        L ≫ cellAt (whiskerRightIso η γ).inv V z = fib[q,V].map (cellAt ε.hom V (fib[E,V].obj x)) ≫ L := by
  intro V x z o
  let m₀ := cellAt p₀.hom V (fib[E,V].obj x)
  refine ⟨fib[v,V].map m₀ ≫ cellAt e.inv V (fib[a,V].obj (fib[E,V].obj x)) ≫
    fib[i,V].map (cellAt ζ.hom V (fib[E,V].obj x)),?_,hε V _ m₀⟩
  erw [hE]
  exact hν V x
end HodgeAtoms.Stack
