module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank
public import HodgeAtoms.Nodes.def.stack_layer.stack_over
public import HodgeAtoms.Nodes.def.stack_layer.deligne_mumford_stack
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.good_truncation_arrow.cycle_class
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.derived_extension
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.realize_extension

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u v w z

/-- For a derived isomorphism between complexes concentrated in degrees zero and one,
suppose a restriction to the small étale site preserves short exact sequences
with the given degree-zero kernels and opposite degree-one quotients. If the
restricted terms have the indicated ranks and degree-one markings, a single
bundle realizes both projections by étale epimorphisms. The original projections
agree on first cohomology via the specified isomorphism before restriction. -/
theorem realizeRestrictedDerivedExtension {S : Scheme.{u}} (X : StackOver S)
    (hX : IsDeligneMumford X.X) (G H : StackFiniteLocallyFreeModule X.X)
    {r s a b : ℕ}
    (hr : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (G.pullback x).rank t = r)
    (hs : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (H.pullback x).rank t = s)
    {A : Type z} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
    (C D : CochainComplex A ℤ) [C.IsStrictlyGE 0] [C.IsStrictlyLE 1]
    [D.IsStrictlyGE 0] [D.IsStrictlyLE 1] (e : DerivedCategory.Q.obj C ≅ DerivedCategory.Q.obj D)
    (R : A ⥤ SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor))
    [R.PreservesZeroMorphisms]
    (ha : EtaleModuleHasRank (R.obj (C.X 0)) a) (hb : EtaleModuleHasRank (R.obj (D.X 0)) b)
    (c : R.obj (C.X 1) ≅ stackFiniteLocallyFree_toEtale G)
    (d : R.obj (D.X 1) ≅ stackFiniteLocallyFree_toEtale H)
    (hp : ∀ {W : A} (i : D.X 0 ⟶ W) (p : W ⟶ C.X 1) (hi : i ≫ p = 0),
      (ShortComplex.mk i p hi).ShortExact → ((ShortComplex.mk i p hi).map R).ShortExact)
    (hq : ∀ {W : A} (j : C.X 0 ⟶ W) (q : W ⟶ D.X 1) (hj : j ≫ q = 0),
      (ShortComplex.mk j q hj).ShortExact → ((ShortComplex.mk j q hj).map R).ShortExact) :
    ∃ (W : A) (p : W ⟶ C.X 1) (q : W ⟶ D.X 1)
      (N : StackFiniteLocallyFreeModule X.X) (t : stackFiniteLocallyFree_toEtale N ≅ R.obj W)
      (g : N.carrier ⟶ G.carrier) (h : N.carrier ⟶ H.carrier),
      (∀ x y, (N.pullback x).rank y = r + b) ∧ (∀ x y, (N.pullback x).rank y = s + a) ∧
      Epi (stackFiniteLocallyFree_toEtaleMap g) ∧ Epi (stackFiniteLocallyFree_toEtaleMap h) ∧
      stackFiniteLocallyFree_toEtaleMap g = t.hom ≫ R.map p ≫ c.hom ∧
      stackFiniteLocallyFree_toEtaleMap h = t.hom ≫ R.map q ≫ d.hom ∧
      derivedCycleClass C p ((C.isZero_of_isStrictlyLE 1 2 (by decide)).eq_of_tgt _ _) ≫
        (DerivedCategory.homologyFunctor A 1).map e.hom =
      derivedCycleClass D q ((D.isZero_of_isStrictlyLE 1 2 (by decide)).eq_of_tgt _ _) := by
  obtain ⟨W, p, q, i, j, hi, hj, sp, sq, -, -, he⟩ := twoTermDerivedExtension C D e
  have sp' := hp i p hi sp
  have sq' := hq j q hj sq
  obtain ⟨N, t, g, h, hn, hn', hg, hh⟩ := realizeCommonEtaleExtension X hX G H hr hs
    ha hb c d (R.map p) (R.map q) (R.map i) (R.map j) sp' sq'
  have : Epi (R.map p) := sp'.epi_g
  have : Epi (R.map q) := sq'.epi_g
  refine ⟨W, p, q, N, t, g, h, hn, hn', ?_, ?_, hg, hh, he⟩
  · rw [hg]; infer_instance
  · rw [hh]; infer_instance

end HodgeAtoms.Stack
