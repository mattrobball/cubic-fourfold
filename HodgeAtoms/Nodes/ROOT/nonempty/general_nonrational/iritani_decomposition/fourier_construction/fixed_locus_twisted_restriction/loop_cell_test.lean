module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_leg_project
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.source.squares
public section
open CategoryTheory CategoryTheory.Bicategory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" => StackInGroupoids.toSchPseudofunctor
open HodgeAtoms.DmSquare
local notation "fib[" f "," V "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f V)

theorem bigJFixed_loop_cell_test {N S Q Z Y T R C B U X F : StackInGroupoids.{0}}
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
    (β : (φ₁ ≫ b ≫ l) ≫ g ≅ (φ₂ ≫ b ≫ l) ≫ g)
    (hp : ∀ V (x : (St T).obj V),
      let z := fib[t,V].obj x
      let X₀ := fib[j,V].obj x
      let P₁ := cellAt D.hom V (fib[u,V].obj X₀) ≫ fib[g,V].map (fib[l,V].map (cellAt w₁.hom V x))
      let P₂ := cellAt D.hom V (fib[u,V].obj X₀) ≫ fib[g,V].map (fib[l,V].map (cellAt w₂.hom V x))
      ∃ (o : (St U).obj V) (m : fib[v,V].obj (fib[u,V].obj X₀) ⟶ o)
        (m' : o ⟶ fib[v,V].obj (fib[u,V].obj X₀)) (α : o ⟶ fib[i,V].obj (fib[r,V].obj z))
        (ε : fib[h,V].obj o ⟶ fib[h,V].obj o),
        let L := fib[q,V].map (fib[h,V].map α) ≫ cellAt y.hom V (fib[i,V].obj (fib[r,V].obj z)) ≫
          cellAt d.inv V z
        m' ≫ m = 𝟙 _ ∧
        (m ≫ α) ≫ fib[i,V].map (cellAt ν.hom V x) ≫ cellAt A.hom V X₀ = 𝟙 _ ∧
        L ≫ cellAt η.inv V z = fib[q,V].map ε ≫ L ∧
        P₁ ≫ cellAt β.hom V (fib[s,V].obj x) =
          fib[q,V].map (fib[h,V].map m ≫ ε ≫ fib[h,V].map m') ≫ P₂) :
    let d₁ := whiskerLeftIso t d ≪≫ (α_ t (r ≫ i ≫ π) g).symm ≪≫
      whiskerRightIso (bigJFixed_loop_leg (ρ_ (r ≫ i ≫ π)).symm e ν c₁) g ≪≫ α_ s (φ₁ ≫ b ≫ l) g
    let d₂ := whiskerLeftIso t d ≪≫ (α_ t (r ≫ i ≫ π) g).symm ≪≫
      whiskerRightIso (bigJFixed_loop_leg (ρ_ (r ≫ i ≫ π)).symm e ν c₂) g ≪≫ α_ s (φ₂ ≫ b ≫ l) g
    whiskerLeftIso t η ≪≫ d₁ ≪≫ whiskerLeftIso s β = d₂ := by
  intro d₁ d₂
  apply Iso.ext
  ext V x
  haveI := ht V
  letI : Groupoid ((St B).obj V) := @Groupoid.ofIsGroupoid _ _ (B.isGroupoid V.as.unop)
  obtain ⟨o,m,m',α,ε,hm,ha,hl,hp⟩ := hp V x
  have h₁ := bigJFixed_loop_leg_project y d e ν c₁ w₁ D A a I he hd V x (m ≫ α) ha
  have h₂ := bigJFixed_loop_leg_project y d e ν c₂ w₂ D A a I he hd V x (m ≫ α) ha
  erw [Functor.map_comp (fib[h,V]) m α,Functor.map_comp (fib[q,V]),Category.assoc (fib[q,V].map _)] at h₁ h₂
  exact bigJFixed_loop_cancel_base fib[q,V] (fib[h,V].map m) (fib[h,V].map m') ε _
    (cellAt η.hom V (fib[t,V].obj x)) _ _ _ _ _ _
    (by rw [← Functor.map_comp,hm,CategoryTheory.Functor.map_id])
    (congrArg (fun f => cellAt f V (fib[t,V].obj x)) η.hom_inv_id) hl h₁ h₂ hp
end HodgeAtoms.Stack
