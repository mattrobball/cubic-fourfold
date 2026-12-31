module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_face.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_base
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.source.squares
public section
open CategoryTheory CategoryTheory.Bicategory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" => StackInGroupoids.toSchPseudofunctor
open HodgeAtoms.DmSquare
local notation "fib[" f "," V "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f V)

/-- Project the chart comparison to the curve base after canceling the
common origin lift. -/
theorem bigJFixed_loop_leg_project {N S Q Z Y T R C B U X F : StackInGroupoids.{0}}
    {i : St N ⟶ St U} {π : St U ⟶ St S} {w : St Z ⟶ St Y} {s : St T ⟶ St R}
    {n : St Z ⟶ St N} {b : St Y ⟶ St F} {r : St Q ⟶ St N} {t : St T ⟶ St Q}
    {j : St T ⟶ St Z} {φ : St R ⟶ St Y}
    {h : St U ⟶ St C} {q : St C ⟶ St B} {g : St S ⟶ St B} {p : St Q ⟶ St B}
    {v : St X ⟶ St U} {l : St F ⟶ St S} {f : St X ⟶ St F} {u : St Z ⟶ St X}
    (y : h ≫ q ≅ π ≫ g) (d : p ≅ (r ≫ i ≫ π) ≫ g)
    (e : n ≫ (i ≫ π) ≅ w ≫ (b ≫ l)) (ν : t ≫ r ≅ j ≫ n)
    (c : j ≫ w ≅ s ≫ φ) (c' : (j ≫ u) ≫ f ≅ s ≫ (φ ≫ b))
    (D : (v ≫ h) ≫ q ≅ f ≫ (l ≫ g)) (A : n ≫ i ≅ u ≫ v)
    (a : v ≫ π ≅ f ≫ l) (I : u ≫ f ≅ w ≫ b)
    (he : ∀ V x, cellAt e.hom V x = fib[π,V].map (cellAt A.hom V x) ≫
      cellAt a.hom V (fib[u,V].obj x) ≫ fib[l,V].map (cellAt I.hom V x))
    (hd : ∀ V x, cellAt D.hom V x = cellAt y.hom V (fib[v,V].obj x) ≫
      fib[g,V].map (cellAt a.hom V x))
    (V : LocallyDiscrete Scheme.{0}ᵒᵖ) [Quiver.IsThin ((St F).obj V)] (x : (St T).obj V) :
    let z := fib[t,V].obj x
    let X₀ := fib[j,V].obj x
    let d₁ := whiskerLeftIso t d ≪≫ (α_ t (r ≫ i ≫ π) g).symm ≪≫
      whiskerRightIso (bigJFixed_loop_leg (ρ_ (r ≫ i ≫ π)).symm e ν c) g ≪≫ α_ s (φ ≫ b ≫ l) g
    ∀ m : fib[v,V].obj (fib[u,V].obj X₀) ⟶ fib[i,V].obj (fib[r,V].obj z),
      m ≫ fib[i,V].map (cellAt ν.hom V x) ≫ cellAt A.hom V X₀ = 𝟙 _ →
      (fib[q,V].map (fib[h,V].map m) ≫ cellAt y.hom V (fib[i,V].obj (fib[r,V].obj z)) ≫
        cellAt d.inv V z) ≫ cellAt d₁.hom V x =
      cellAt D.hom V (fib[u,V].obj X₀) ≫ fib[g,V].map (fib[l,V].map (cellAt c'.hom V x)) := by
  intro z X₀ d₁ m hm
  let d₀ : fib[p,V].obj z ≅ fib[g,V].obj (fib[π,V].obj (fib[i,V].obj (fib[r,V].obj z))) :=
    ⟨cellAt d.hom V z,cellAt d.inv V z,congrArg (fun m => cellAt m V z) d.hom_inv_id,
      congrArg (fun m => cellAt m V z) d.inv_hom_id⟩
  have hc : cellAt c'.hom V x = cellAt I.hom V X₀ ≫ fib[b,V].map (cellAt c.hom V x) :=
    Subsingleton.elim _ _
  have hh := bigJFixed_loop_project_base fib[h,V] fib[q,V] fib[π,V] fib[g,V]
    (y.hom.as.app V).toNatTrans d₀ m _ hm
    (cellAt a.hom V (fib[u,V].obj X₀) ≫ fib[l,V].map (cellAt c'.hom V x))
  simp only [d₁,cellAt_trans_hom,cellAt_whiskerLeftIso_hom,cellAt_whiskerRightIso_hom,
    Iso.symm_hom,bigJFixed_loop_leg_eq,he,hd]
  erw [Category.id_comp,Category.comp_id,Category.id_comp]
  erw [hc,Functor.map_comp (fib[l,V]),Functor.map_comp (fib[π,V]),
    Functor.map_comp (fib[g,V]) (cellAt a.hom V _), Category.assoc (fib[π,V].map _)] at hh
  erw [hc,Functor.map_comp (fib[l,V]),Category.assoc (fib[π,V].map _),Category.assoc (cellAt a.hom V _),
    Category.assoc (cellAt y.hom V (fib[v,V].obj _))]
  exact hh
end HodgeAtoms.Stack
