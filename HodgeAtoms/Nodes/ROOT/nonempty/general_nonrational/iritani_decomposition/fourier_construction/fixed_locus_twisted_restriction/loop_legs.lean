module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_refined
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.source.squares
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

local notation "fib[" f "," V "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f V)
open HodgeAtoms.DmSquare
open CategoryTheory.Bicategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- A common lift of the marked test to the two node legs and the base
comparison intertwining the given loop. -/
structure BigJFixedLoopLegs {N S Q Z Y T R B : StackInGroupoids.{0}}
    {v : St N ⟶ St S} {w : St Z ⟶ St Y} {s : St T ⟶ St R}
    {n : St Z ⟶ St N} {b : St Y ⟶ St S} {r : St Q ⟶ St N} {t : St T ⟶ St Q}
    {j : St T ⟶ St Z} {φ₁ φ₂ : St R ⟶ St Y} {g : St S ⟶ St B} {p : St Q ⟶ St B}
    (d : p ≅ (r ≫ v) ≫ g) (e : n ≫ v ≅ w ≫ b)
    (c₁ : j ≫ w ≅ s ≫ φ₁) (c₂ : j ≫ w ≅ s ≫ φ₂) (η : p ≅ p) where
  ν : t ≫ r ≅ j ≫ n
  β : (φ₁ ≫ b) ≫ g ≅ (φ₂ ≫ b) ≫ g
  comm :
    let d₁ := whiskerLeftIso t d ≪≫ (α_ t (r ≫ v) g).symm ≪≫
      whiskerRightIso (bigJFixed_loop_leg (ρ_ (r ≫ v)).symm e ν c₁) g ≪≫ α_ s (φ₁ ≫ b) g
    let d₂ := whiskerLeftIso t d ≪≫ (α_ t (r ≫ v) g).symm ≪≫
      whiskerRightIso (bigJFixed_loop_leg (ρ_ (r ≫ v)).symm e ν c₂) g ≪≫ α_ s (φ₂ ≫ b) g
    whiskerLeftIso t η ≪≫ d₁ ≪≫ whiskerLeftIso s β = d₂

theorem bigJFixed_loop_legs {N S Q Z Y T R C B U X F T₀ : StackInGroupoids.{0}}
    {i : St N ⟶ St U} {π : St U ⟶ St S} {w : St Z ⟶ St Y} {s : St T ⟶ St R}
    {n : St Z ⟶ St N} {b : St Y ⟶ St F} {r : St Q ⟶ St N} {t : St T ⟶ St Q}
    {j : St T ⟶ St Z} {φ₁ φ₂ : St R ⟶ St Y}
    {h : St U ⟶ St C} {q : St C ⟶ St B} {g : St S ⟶ St B} {p : St Q ⟶ St B}
    {v : St X ⟶ St U} {l : St F ⟶ St S} {f : St X ⟶ St F} {u : St Z ⟶ St X}
    (y : h ≫ q ≅ π ≫ g) (d : p ≅ (r ≫ i ≫ π) ≫ g)
    (e : n ≫ (i ≫ π) ≅ w ≫ (b ≫ l)) (ν : t ≫ r ≅ j ≫ n)
    (c₁ : j ≫ w ≅ s ≫ φ₁) (w₁ : (j ≫ u) ≫ f ≅ s ≫ (φ₁ ≫ b))
    (c₂ : j ≫ w ≅ s ≫ φ₂) (w₂ : (j ≫ u) ≫ f ≅ s ≫ (φ₂ ≫ b))
    (D : (v ≫ h) ≫ q ≅ f ≫ (l ≫ g)) (A : n ≫ i ≅ u ≫ v)
    (a : v ≫ π ≅ f ≫ l) (I : u ≫ f ≅ w ≫ b)
    (he : ∀ V x, cellAt e.hom V x = fib[π,V].map (cellAt A.hom V x) ≫
      cellAt a.hom V (fib[u,V].obj x) ≫ fib[l,V].map (cellAt I.hom V x))
    (hd : ∀ V x, cellAt D.hom V x = cellAt y.hom V (fib[v,V].obj x) ≫
      fib[g,V].map (cellAt a.hom V x))
    (ht : ∀ V, Quiver.IsThin ((St F).obj V)) (η : p ≅ p)
    {E : St T ⟶ St T₀} {a₀ : St T₀ ⟶ St X}
    (M : j ≫ u ≅ E ≫ a₀) (ε : a₀ ≫ (v ≫ h) ≅ a₀ ≫ (v ≫ h))
    (β : (φ₁ ≫ b) ≫ (l ≫ g) ≅ (φ₂ ≫ b) ≫ (l ≫ g))
    (hβ : ∀ V x,
      let Z := fib[j ≫ u,V].obj x
      let m₀ := fib[v ≫ h,V].map (cellAt M.hom V x)
      let m₀' := fib[v ≫ h,V].map (cellAt M.inv V x)
      let P₁ := cellAt D.hom V Z ≫ fib[l ≫ g,V].map (cellAt w₁.hom V x)
      let P₂ := cellAt D.hom V Z ≫ fib[l ≫ g,V].map (cellAt w₂.hom V x)
      P₁ ≫ cellAt β.hom V (fib[s,V].obj x) =
        fib[q,V].map (m₀ ≫ cellAt ε.hom V (fib[E,V].obj x) ≫ m₀') ≫ P₂)
    (hp : ∀ V x,
      let z := fib[t,V].obj x
      let o := fib[v,V].obj (fib[E ≫ a₀,V].obj x)
      ∃ α : o ⟶ fib[i,V].obj (fib[r,V].obj z),
        let L := fib[q,V].map (fib[h,V].map α) ≫ cellAt y.hom V (fib[i,V].obj (fib[r,V].obj z)) ≫
          cellAt d.inv V z
        (fib[v,V].map (cellAt M.hom V x) ≫ α) ≫ fib[i,V].map (cellAt ν.hom V x) ≫
          cellAt A.hom V (fib[j,V].obj x) = 𝟙 _ ∧
        L ≫ cellAt η.inv V z = fib[q,V].map (cellAt ε.hom V (fib[E,V].obj x)) ≫ L) :
    Nonempty (BigJFixedLoopLegs (r := r) (t := t) (b := b ≫ l) d e c₁ c₂ η) := by
  obtain ⟨β',hβ'⟩ := bigJFixed_loop_refined y d e ν c₁ w₁ c₂ w₂ D A a I he hd ht η M ε β hβ hp
  exact ⟨⟨ν,β',hβ'⟩⟩

end HodgeAtoms.Stack
