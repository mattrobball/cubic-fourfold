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

local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X
/-- Reassociate both base legs without changing the arrow in any fibre. -/
theorem bigJFixed_loop_reassoc {R Y F S B : StackInGroupoids.{0}}
    (u v : St[R] ⟶ St[Y]) (b : St[Y] ⟶ St[F]) (l : St[F] ⟶ St[S]) (g : St[S] ⟶ St[B])
    (β : (u ≫ b) ≫ (l ≫ g) ≅ (v ≫ b) ≫ (l ≫ g)) :
    ∃ β' : (u ≫ b ≫ l) ≫ g ≅ (v ≫ b ≫ l) ≫ g, ∀ V x,
      cellAt β'.hom V x = cellAt β.hom V x := by
  let a₁ := whiskerRightIso (α_ u b l).symm g ≪≫ (α_ (u ≫ b) l g)
  let a₂ := whiskerRightIso (α_ v b l).symm g ≪≫ (α_ (v ≫ b) l g)
  refine ⟨a₁ ≪≫ β ≪≫ a₂.symm,?_⟩
  intro V x
  simp only [a₁,a₂,cellAt_trans_hom,cellAt_whiskerRightIso_hom,Iso.symm_hom,Iso.trans_inv]
  simp [cellAt]

local notation "St" => StackInGroupoids.toSchPseudofunctor
theorem bigJFixed_loop_refined {N S Q Z Y T R C B U X F T₀ : StackInGroupoids.{0}}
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
    ∃ β : (φ₁ ≫ b ≫ l) ≫ g ≅ (φ₂ ≫ b ≫ l) ≫ g,
    let d₁ := whiskerLeftIso t d ≪≫ (α_ t (r ≫ i ≫ π) g).symm ≪≫
      whiskerRightIso (bigJFixed_loop_leg (ρ_ (r ≫ i ≫ π)).symm e ν c₁) g ≪≫ α_ s (φ₁ ≫ b ≫ l) g
    let d₂ := whiskerLeftIso t d ≪≫ (α_ t (r ≫ i ≫ π) g).symm ≪≫
      whiskerRightIso (bigJFixed_loop_leg (ρ_ (r ≫ i ≫ π)).symm e ν c₂) g ≪≫ α_ s (φ₂ ≫ b ≫ l) g
    whiskerLeftIso t η ≪≫ d₁ ≪≫ whiskerLeftIso s β = d₂ := by
  obtain ⟨β',hβ'⟩ := bigJFixed_loop_reassoc φ₁ φ₂ b l g β
  refine ⟨β', bigJFixed_loop_cell_test y d e ν c₁ w₁ c₂ w₂ D A a I he hd ht η β' ?_⟩
  intro V x z X₀ P₁ P₂
  obtain ⟨α,hα,hL⟩ := hp V x
  refine ⟨_,fib[v,V].map (cellAt M.hom V x),fib[v,V].map (cellAt M.inv V x),α,
    cellAt ε.hom V (fib[E,V].obj x),?_,hα,hL,?_⟩
  · have hm : cellAt M.inv V x ≫ cellAt M.hom V x = 𝟙 _ :=
      congrArg (fun f => cellAt f V x) M.inv_hom_id
    erw [← Functor.map_comp,hm,CategoryTheory.Functor.map_id]
  · exact (congrArg (fun m => P₁ ≫ m) (hβ' V (fib[s,V].obj x))).trans (hβ V x)
end HodgeAtoms.Stack
