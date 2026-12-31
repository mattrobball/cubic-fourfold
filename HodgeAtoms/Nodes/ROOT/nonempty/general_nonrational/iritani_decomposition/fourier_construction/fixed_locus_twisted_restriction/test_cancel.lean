module
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_family

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)

/-- A Cartesian chart over the composite base lifts to a Cartesian chart of
the base-changed universal curve with its prescribed comparison. -/
theorem bigJFixed_test_cancel {A B C D T : StackInGroupoids.{0}}
    {q : St[C] ⟶ St[B]} {a : St[D] ⟶ St[B]} {v : St[A] ⟶ St[C]}
    {s : St[A] ⟶ St[T]} {d : St[T] ⟶ St[D]} {c : v ≫ q ≅ s ≫ (d ≫ a)}
    (h : IsTwoCartesianWithCell (F := C) (X := B) (F' := A) (X' := T) q (d ≫ a) v s c)
    (e : (s ≫ d) ≫ a ≅ v ≫ q)
    (he : ∀ V x, cellAt e.inv V x = cellAt c.hom V x) :
    IsTwoCartesianWithCell (F := twoFibreProductStack a q) (X := D) (F' := A) (X' := T)
      (pulledCurves a q) d (TauCeti.Stack.twoFiberProduct.lift.{1,0} a q (s ≫ d) v e) s
      (TauCeti.Stack.twoFiberProduct.liftCompFst.{1,0} a q (s ≫ d) v e) := by
  obtain ⟨faith,full,surj⟩ := isTwoCartesianWithCell_iff_points.mp h
  let L := TauCeti.Stack.twoFiberProduct.lift.{1,0} a q (s ≫ d) v e
  have hl (V) (x : (St[A]).obj V) :
      (fib[L,V].obj x).iso.inv = cellAt c.hom V x := by
    exact he V x
  refine isTwoCartesianWithCell_iff_points.mpr ⟨?_,?_,?_⟩
  · intro V x y f g hf hs
    exact faith V x y f g (congrArg CategoricalPullback.Hom.snd hf) hs
  · intro V x y α β hα
    change α.fst ≫ 𝟙 _ = 𝟙 _ ≫ fib[d,V].map β at hα
    rw [Category.comp_id, Category.id_comp] at hα
    have hw := α.w
    have hc : fib[q,V].map α.snd ≫ (fib[L,V].obj y).iso.inv =
        (fib[L,V].obj x).iso.inv ≫ fib[a,V].map α.fst := by
      rw [Iso.eq_inv_comp, ← Category.assoc]
      exact (Iso.comp_inv_eq _).mpr hw.symm
    rw [hl, hl, hα] at hc
    obtain ⟨f,hf,hs⟩ := full V x y α.snd β hc
    refine ⟨f, ?_, hs⟩
    apply CategoricalPullback.hom_ext
    · exact (congrArg (fib[d,V].map) hs).trans hα.symm
    · exact hf
  · intro V x y θ
    obtain ⟨z,f,g,hg⟩ := surj V x.snd y (x.iso.inv ≫ fib[a,V].map θ)
    let u := fib[d,V].map g ≫ inv θ
    have hu : u ≫ θ = fib[d,V].map g := by
      unfold u
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    refine ⟨z, ⟨u,f,?_⟩, g, ?_⟩
    · apply (cancel_epi (fib[L,V].obj z).iso.inv).mp
      rw [← Category.assoc, Iso.inv_hom_id_assoc, hl]
      have eq : fib[q,V].map f ≫ x.iso.inv = cellAt c.hom V z ≫ fib[a,V].map u := by
        apply (cancel_mono (fib[a,V].map θ)).mp
        rw [Category.assoc, Category.assoc, ← Functor.map_comp, hu]
        exact hg
      erw [← eq, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    · exact hu.trans (Category.id_comp _).symm
end HodgeAtoms.Stack
