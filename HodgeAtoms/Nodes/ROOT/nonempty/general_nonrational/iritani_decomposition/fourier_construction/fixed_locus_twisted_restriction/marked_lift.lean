module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_normalized_projection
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

/-- Pasting a marked square and normalizing at the section retains both
the comparison with the node lift and the projection to the base square. -/
theorem bigJFixed_marked_lift {C M N Y B U X D : StackInGroupoids.{0}}
    {f : St[Y] ⟶ St[B]} {m : St[U] ⟶ St[Y]} {p : St[C] ⟶ St[M]}
    {l : St[B] ⟶ St[M]} {t : St[Y] ⟶ St[C]} {n : St[U] ⟶ St[N]} {j : St[N] ⟶ St[C]}
    {a : St[X] ⟶ St[U]} {d : St[D] ⟶ St[Y]} {s : St[D] ⟶ St[X]} {δ : St[X] ⟶ St[D]}
    {r : St[X] ⟶ St[B]} {c : t ≫ p ≅ f ≫ l} {b : d ≫ f ≅ s ≫ r}
    (hc : IsTwoCartesianWithCell p l t f c) (hb : IsTwoCartesianWithCell f r d s b)
    (e : n ≫ j ≅ m ≫ t) (E : δ ≫ d ≅ a ≫ m) (q : δ ≫ s ≅ 𝟙 _) :
    let w := (a ≫ n) ≫ j
    let v := d ≫ t
    ∃ (η : δ ≫ v ≅ w) (χ : v ≫ p ≅ s ≫ (w ≫ p)),
      IsTwoCartesianWithCell p (w ≫ p) v s χ ∧
      (∀ V x, cellAt χ.hom V (fib[δ,V].obj x) ≫ fib[w ≫ p,V].map (cellAt q.hom V x) =
        fib[p,V].map (cellAt η.hom V x)) ∧
      (∀ V x, cellAt η.hom V x = fib[t,V].map (cellAt E.hom V x) ≫ cellAt e.inv V (fib[a,V].obj x)) ∧
      ∃ β : r ≫ l ≅ w ≫ p, ∀ V x, cellAt χ.hom V x =
        cellAt c.hom V (fib[d,V].obj x) ≫ fib[l,V].map (cellAt b.hom V x) ≫
          cellAt β.hom V (fib[s,V].obj x) := by
  intro w v
  obtain ⟨c₀,h,H⟩ := bigJFixed_test_paste hc hb
  let η : δ ≫ v ≅ w := (α_ δ d t).symm ≪≫ (E ▷ᵢ t) ≪≫ (α_ a m t) ≪≫ (a ◁ᵢ e.symm) ≪≫ (α_ a n j).symm
  obtain ⟨χ,hχ,hN,β,Hχ⟩ := bigJFixed_test_normalized_projection h δ q w η
  refine ⟨η,χ,hχ,hN,?_,β,?_⟩
  · intro V x
    simp only [η,cellAt_trans_hom,cellAt_whiskerLeftIso_hom,cellAt_whiskerRightIso_hom,Iso.symm_hom]
    erw [Category.id_comp,Category.id_comp,Category.comp_id]
    rfl
  · intro V x
    erw [Hχ,H,Category.assoc]
    rfl
end HodgeAtoms.Stack
