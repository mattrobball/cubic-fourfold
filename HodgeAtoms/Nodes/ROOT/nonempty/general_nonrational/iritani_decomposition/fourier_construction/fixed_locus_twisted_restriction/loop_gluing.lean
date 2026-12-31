module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_pull
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.paste_curve
public section
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option quotPrecheck false
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "F(" f "," V ")" => ((f).app V).toFunctor

/-- After translation by the specified loop, the gluing isomorphism
changes by the inverse loop on the intermediate base. -/
theorem bigJFixed_loop_gluing {M B C D Q Z L X : StackInGroupoids.{0}}
    (g : St M ⟶ St B) (q : St C ⟶ St B) (p : St Q ⟶ St D)
    (τ : St Q ⟶ St M) (γ : St D ⟶ St B) (c : τ ≫ g ≅ p ≫ γ) (η : p ≅ p)
    (r : St Z ⟶ St Q) (s : St Z ⟶ St L) (π : St L ⟶ St D) (v : St L ⟶ St C)
    (α : r ≫ p ≅ s ≫ π) (β : π ≫ γ ≅ v ≫ q)
    (f : St X ⟶ St M) (ρ : St X ⟶ St C) (t : f ≫ g ≅ ρ ≫ q)
    (θ : St Z ⟶ St X) (O : θ ≫ f ≅ r ≫ τ) (R : θ ≫ ρ ≅ s ≫ v)
    (h : ∀ V x, F(g,V).map (cellAt O.hom V x) ≫ cellAt c.hom V (F(r,V).obj x) ≫
         F(γ,V).map (cellAt α.hom V x) = cellAt t.hom V (F(θ,V).obj x) ≫
         F(q,V).map (cellAt R.hom V x) ≫ cellAt β.inv V (F(s,V).obj x))
    (k : St Z ⟶ St Z) (A : k ≫ r ≅ r ≫ 𝟙 _) (b : k ≫ s ≅ s)
    (O' : (k ≫ θ) ≫ f ≅ r ≫ τ)
    (hk : ∀ V x, F(p,V).map (cellAt A.hom V x) ≫ cellAt η.inv V (F(r,V).obj x) ≫
         cellAt α.hom V x = cellAt α.hom V (F(k,V).obj x) ≫ F(π,V).map (cellAt b.hom V x))
    (ho : ∀ V x, cellAt O'.hom V x = cellAt O.hom V (F(k,V).obj x) ≫ F(τ,V).map (cellAt A.hom V x)) :
    let R' := (α_ k θ ρ) ≪≫ whiskerLeftIso k R ≪≫ (α_ k s v).symm ≪≫ whiskerRightIso b v
    ∀ V x, let P := F(γ,V).map (cellAt α.hom V x) ≫ cellAt β.hom V (F(s,V).obj x)
           (cellAt t.hom V (F(θ,V).obj x) ≫ F(q,V).map (cellAt R.hom V x) =
             F(g,V).map (cellAt O.hom V x) ≫ cellAt c.hom V (F(r,V).obj x) ≫ P) ∧
           (cellAt t.hom V (F(θ,V).obj (F(k,V).obj x)) ≫ F(q,V).map (cellAt R'.hom V x) =
             F(g,V).map (cellAt O'.hom V x) ≫ cellAt c.hom V (F(r,V).obj x) ≫
             F(γ,V).map (cellAt η.inv V (F(r,V).obj x)) ≫ P) := by
  intro R' V x P
  have hb (y : (St Z).obj V) : cellAt β.inv V (F(s,V).obj y) ≫ cellAt β.hom V (F(s,V).obj y) = 𝟙 _ :=
    congrArg (fun m => cellAt m V (F(s,V).obj y)) β.inv_hom_id
  have hx (y : (St Z).obj V) :
      F(g,V).map (cellAt O.hom V y) ≫ cellAt c.hom V (F(r,V).obj y) ≫
        F(γ,V).map (cellAt α.hom V y) ≫ cellAt β.hom V (F(s,V).obj y) =
      cellAt t.hom V (F(θ,V).obj y) ≫ F(q,V).map (cellAt R.hom V y) := by
    erw [← Category.assoc (cellAt c.hom V _), ← Category.assoc, h,
      Category.assoc, Category.assoc, hb, Category.comp_id]
    rfl
  refine ⟨(hx x).symm, ?_⟩
  let y := F(k,V).obj x
  have hc := (c.hom.as.app V).toNatTrans.naturality (cellAt A.hom V x)
  change F(g,V).map (F(τ,V).map (cellAt A.hom V x)) ≫ cellAt c.hom V (F(r,V).obj x) =
    cellAt c.hom V (F(r,V).obj y) ≫ F(γ,V).map (F(p,V).map (cellAt A.hom V x)) at hc
  have hd := (β.hom.as.app V).toNatTrans.naturality (cellAt b.hom V x)
  change F(γ,V).map (F(π,V).map (cellAt b.hom V x)) ≫ cellAt β.hom V (F(s,V).obj x) =
    cellAt β.hom V (F(s,V).obj y) ≫ F(q,V).map (F(v,V).map (cellAt b.hom V x)) at hd
  have hr : cellAt R'.hom V x = cellAt R.hom V y ≫ F(v,V).map (cellAt b.hom V x) := by
    change 𝟙 _ ≫ cellAt R.hom V y ≫ 𝟙 _ ≫ _ = _
    erw [Category.id_comp, Category.id_comp]
    rfl
  dsimp only [P]
  erw [hr, Functor.map_comp, ← Category.assoc, ← hx y, ho, Functor.map_comp,
    Category.assoc, Category.assoc, Category.assoc, Category.assoc, ← hd,
    ← Category.assoc (F(g,V).map (F(τ,V).map _)), hc, Category.assoc,
    ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ← hk,
    Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, Functor.map_comp, Category.assoc]
  rfl

end HodgeAtoms
