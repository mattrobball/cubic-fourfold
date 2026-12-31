module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ambient_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.source.squares

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open HodgeAtoms.DmSquare
universe u
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X
open TauCeti.AlgebraicGeometry.Spaces
local notation "Ground" => Spec (CommRingCat.of ℂ)
local notation "sm(" f ";" X "," Y ")" => (id (α := St[schemeStack X] ⟶ St[schemeStack Y]) (schemeStackMap f))
local notation "fib[" f "," V "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f V)

/-- In a Cartesian presentation, the comparison between two lifts at a
section is determined by the equation in the base and the first lift. -/
theorem bigJFixed_ambient_section {B C : StackInGroupoids.{0}}
    {D X : Scheme.{0}} {p : St[B] ⟶ St[C]} {w : St[schemeStack X] ⟶ St[C]}
    {v : St[schemeStack D] ⟶ St[B]} {s : D ⟶ X}
    {χ : v ≫ p ≅ sm(s;D,X) ≫ w}
    (h : IsTwoCartesianWithCell p w v sm(s;D,X) χ)
    {T : Scheme.{0}} (f g : T ⟶ D) (r : T ⟶ X)
    (hf : f ≫ s = r) (hg : g ≫ s = r)
    {u : St[schemeStack T] ⟶ St[B]}
    (a : u ≅ sm(f;T,D) ≫ v) (b : u ≅ sm(g;T,D) ≫ v)
    (ha : ∀ V (t : St[schemeStack T].obj V),
      let x := fib[schemeStackMap f,V].obj t
      let y := fib[schemeStackMap g,V].obj t
      let z := fib[schemeStackMap r,V].obj t
      ∀ (i : fib[schemeStackMap s,V].obj x ⟶ z)
        (j : fib[schemeStackMap s,V].obj y ⟶ z),
        fib[p,V].map (cellAt a.hom V t) ≫ cellAt χ.hom V x ≫ fib[w,V].map i =
          fib[p,V].map (cellAt b.hom V t) ≫ cellAt χ.hom V y ≫ fib[w,V].map j) :
    f = g ∧ ∀ V (t : St[schemeStack T].obj V)
      (l : fib[schemeStackMap f,V].obj t ⟶ fib[schemeStackMap g,V].obj t),
      cellAt a.hom V t ≫ fib[v,V].map l = cellAt b.hom V t := by
  have aux (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (t : St[schemeStack T].obj V) :
      fib[schemeStackMap f,V].obj t = fib[schemeStackMap g,V].obj t ∧
      ∀ l : fib[schemeStackMap f,V].obj t ⟶ fib[schemeStackMap g,V].obj t,
        cellAt a.hom V t ≫ fib[v,V].map l = cellAt b.hom V t := by
    let i := cellAt (eqToIso (show sm(f;T,D) ≫ sm(s;D,X) = sm(r;T,X) from
      (schemeStackMap_comp_eq f s).symm.trans (congrArg schemeStackMap hf))).hom V t
    let j := cellAt (eqToIso (show sm(g;T,D) ≫ sm(s;D,X) = sm(r;T,X) from
      (schemeStackMap_comp_eq g s).symm.trans (congrArg schemeStackMap hg))).hom V t
    let l : fib[u,V].obj t ⟶ fib[v,V].obj (fib[schemeStackMap f,V].obj t) := cellAt a.hom V t
    let m : fib[u,V].obj t ⟶ fib[v,V].obj (fib[schemeStackMap g,V].obj t) := cellAt b.hom V t
    have hl : IsIso l := (B.isGroupoid V.as.unop).all_isIso l
    have hh := ha V t i j
    obtain ⟨e,he⟩ := bigJFixed_ambient_point h V (fib[schemeStackMap f,V].obj t)
      (fib[schemeStackMap g,V].obj t) (fib[schemeStackMap r,V].obj t) i j (inv l ≫ m) (by
        erw [Functor.map_comp,Category.assoc,← hh,← Category.assoc,← Functor.map_comp,
          IsIso.inv_hom_id,CategoryTheory.Functor.map_id,Category.id_comp]
        rfl)
    refine ⟨e,fun k => ?_⟩
    change l ≫ _ = m
    erw [show k = eqToHom e from Discrete.hom_eq (X := _) (Y := _),he,IsIso.hom_inv_id_assoc]
  refine ⟨?_,fun V t => (aux V t).2⟩
  have hfg := (aux ⟨op T⟩ (ULift.up (Discrete.mk (𝟙 T)))).1
  rw [schemeStackMap_def,schemeStackMap_def] at hfg
  have he : 𝟙 T ≫ f = 𝟙 T ≫ g := congrArg (fun z => z.down.as) hfg
  simpa using he
end HodgeAtoms.Stack
