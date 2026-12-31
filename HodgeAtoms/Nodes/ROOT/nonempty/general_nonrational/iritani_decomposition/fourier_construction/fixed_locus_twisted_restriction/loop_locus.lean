module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ambient_pair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_refine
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

/-- The origin lifts through the node and through the smooth curve are
inverse paths after inserting the marked test comparison. -/
theorem bigJFixed_loop_locus {Q T R Z L N C Y : StackInGroupoids.{0}}
    {s : St[Z] ⟶ St[L]} {i : St[N] ⟶ St[C]} {y : St[L] ⟶ St[Y]}
    {n : St[L] ⟶ St[N]} {v : St[Y] ⟶ St[C]} {j : St[T] ⟶ St[Z]}
    {a : St[R] ⟶ St[L]} {t : St[R] ⟶ St[Q]} {z : St[Q] ⟶ St[N]}
    {E : St[T] ⟶ St[R]} {w : St[R] ⟶ St[Y]}
    (e : n ≫ i ≅ y ≫ v) (D : j ≫ s ≅ E ≫ a) (ζ : a ≫ n ≅ t ≫ z)
    (p : w ≅ a ≫ y) :
    ∃ (ν : (E ≫ t) ≫ z ≅ j ≫ (s ≫ n)) (m : j ≫ (s ≫ y) ≅ E ≫ w),
    ∀ V x,
      let b := fib[E,V].obj x
      let r := fib[a,V].obj b
      let l := fib[s,V].obj (fib[j,V].obj x)
      (fib[v,V].map (cellAt m.hom V x) ≫ fib[v,V].map (cellAt p.hom V b) ≫
        cellAt e.inv V r ≫ fib[i,V].map (cellAt ζ.hom V b)) ≫
        fib[i,V].map (cellAt ν.hom V x) ≫ cellAt e.hom V l = 𝟙 _ := by
  refine ⟨(α_ E t z) ≪≫ (E ◁ᵢ ζ.symm) ≪≫ (α_ E a n).symm ≪≫
    (D.symm ▷ᵢ n) ≪≫ (α_ j s n), (α_ j s y).symm ≪≫ (D ▷ᵢ y) ≪≫
      (α_ E a y) ≪≫ (E ◁ᵢ p.symm),?_⟩
  intro V x b r l
  have hn : fib[i,V].map (fib[n,V].map (cellAt D.inv V x)) ≫ cellAt e.hom V l =
      cellAt e.hom V r ≫ fib[v,V].map (fib[y,V].map (cellAt D.inv V x)) :=
    (e.hom.as.app V).toNatTrans.naturality (cellAt D.inv V x)
  have hp : cellAt p.inv V b ≫ cellAt p.hom V b = 𝟙 _ := congrArg (fun f => cellAt f V b) p.inv_hom_id
  have hz : cellAt ζ.hom V b ≫ cellAt ζ.inv V b = 𝟙 _ := congrArg (fun f => cellAt f V b) ζ.hom_inv_id
  have he : cellAt e.inv V r ≫ cellAt e.hom V r = 𝟙 _ := congrArg (fun f => cellAt f V r) e.inv_hom_id
  have hd : cellAt D.hom V x ≫ cellAt D.inv V x = 𝟙 _ := congrArg (fun f => cellAt f V x) D.hom_inv_id
  simp only [cellAt_trans_hom,cellAt_whiskerLeftIso_hom,cellAt_whiskerRightIso_hom,Iso.symm_hom]
  erw [Category.id_comp,Category.id_comp,Category.id_comp,Category.id_comp,Category.comp_id]
  erw [← Category.assoc (fib[v,V].map _),← Functor.map_comp,Category.assoc (fib[y,V].map _),hp,Category.comp_id,
    Functor.map_comp (fib[i,V]) (cellAt ζ.inv V b)]
  erw [Category.assoc,Category.assoc,Category.assoc, ← Category.assoc (fib[i,V].map _),
    ← Functor.map_comp,hz,CategoryTheory.Functor.map_id,Category.id_comp,hn,reassoc_of% he,
    ← Functor.map_comp,← Functor.map_comp,hd,CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id]
end HodgeAtoms.Stack
