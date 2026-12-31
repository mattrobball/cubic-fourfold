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

/-- At a point of a test, paste the two chart equations with the base and
total comparisons, cancelling the chosen changes of lifts. -/
theorem bigJFixed_ambient_paste {B C X Y : Type u}
    [Category B] [Category C] [Category X] [Category Y]
    (p : B ⥤ C) (w : X ⥤ C) (v : Y ⥤ C)
    {x x' y y' : B} {a a' d r : X} {b b' e s : Y}
    (f : x ⟶ x') (g : y ⟶ y') (m : a ⟶ a') (n : b ⟶ b')
    (c : p.obj x ⟶ w.obj a) (c' : p.obj x' ⟶ w.obj a')
    (k : p.obj y ⟶ v.obj b) (k' : p.obj y' ⟶ v.obj b')
    (u : a' ⟶ d) (z : b' ⟶ e) (i : a ⟶ r) (j : b ⟶ s)
    [IsIso i] [IsIso j] [IsIso n] [IsIso z]
    (η : x' ⟶ y') (θ : x ⟶ y) (β : w.obj r ⟶ v.obj s) (l : w.obj d ⟶ v.obj e)
    (hc : p.map f ≫ c' = c ≫ w.map m) (hk : p.map g ≫ k' = k ≫ v.map n)
    (ht : θ ≫ g = f ≫ η)
    (hb : (c' ≫ w.map u) ≫ l = p.map η ≫ k' ≫ v.map z)
    (h : ∀ (t : r ⟶ d) (q : s ⟶ e), β ≫ v.map q = w.map t ≫ l) :
    c ≫ w.map i ≫ β = p.map θ ≫ k ≫ v.map j := by
  apply (cancel_mono (v.map (inv j ≫ n ≫ z))).mp
  rw [Category.assoc,Category.assoc,h,← Category.assoc (w.map i),← Functor.map_comp,
    IsIso.hom_inv_id_assoc,Category.assoc (p.map θ),Category.assoc k,
    ← Functor.map_comp,IsIso.hom_inv_id_assoc,w.map_comp,v.map_comp,
    Category.assoc,← Category.assoc c,← hc,← Category.assoc k,← hk]
  simp only [Category.assoc]
  rw [← Category.assoc c',hb,← Category.assoc,← Functor.map_comp,← ht,Functor.map_comp,Category.assoc]
end HodgeAtoms.Stack
