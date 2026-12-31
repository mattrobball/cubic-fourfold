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
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.restricted_extension
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.adjunction_cycle
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_adjunction

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u v w z

theorem derivedCycleClass_of_marked_projection
    {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
    {B : Type*} [Category* B] (L : B ⥤ A) (R : A ⥤ B) (adj : L ⊣ R)
    (C : CochainComplex A ℤ) [C.IsStrictlyLE 1] {W : A} {T M : B}
    (p : W ⟶ C.X 1) (t : T ⟶ R.obj W) (g : T ⟶ M)
    (c : R.obj (C.X 1) ≅ M) (i : L.obj M ≅ C.X 1)
    (hc : L.map c.inv ≫ adj.counit.app (C.X 1) = i.hom)
    (hg : g = t ≫ R.map p ≫ c.hom) :
    L.map g ≫ i.hom ≫ derivedCycleClass C (𝟙 (C.X 1))
        ((C.isZero_of_isStrictlyLE 1 2 (by decide)).eq_of_tgt _ _) =
      L.map t ≫ adj.counit.app W ≫ derivedCycleClass C p
        ((C.isZero_of_isStrictlyLE 1 2 (by decide)).eq_of_tgt _ _) := by
  have hgc : g ≫ c.inv = t ≫ R.map p := by simp [hg]
  obtain ⟨hx, he⟩ := derivedCycleClass_of_adjunction L R adj C p
    ((C.isZero_of_isStrictlyLE 1 2 (by decide)).eq_of_tgt _ _) t _ hgc
  have hfac : L.map g ≫ i.hom = L.map (g ≫ c.inv) ≫ adj.counit.app (C.X 1) := by
    rw [Functor.map_comp, Category.assoc, hc]
  rw [← Category.assoc, hfac, comp_derivedCycleClass, ← he,
    derivedCycleClass_eq, derivedCycleClass_eq, cycleClass_congr C (Category.comp_id _) _]

theorem realizeMarkedDerivedExtension {S : Scheme.{u}} (X : StackOver S)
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
    (L : SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor) ⥤ A)
    (adj : L ⊣ R)
    [IsIso (adj.unit.app (stackFiniteLocallyFree_toEtale G))]
    [IsIso (adj.unit.app (stackFiniteLocallyFree_toEtale H))]
    (i : L.obj (stackFiniteLocallyFree_toEtale G) ≅ C.X 1)
    (j : L.obj (stackFiniteLocallyFree_toEtale H) ≅ D.X 1)
    (hp : ∀ {W : A} (i : D.X 0 ⟶ W) (p : W ⟶ C.X 1) (hi : i ≫ p = 0),
      (ShortComplex.mk i p hi).ShortExact → ((ShortComplex.mk i p hi).map R).ShortExact)
    (hq : ∀ {W : A} (j : C.X 0 ⟶ W) (q : W ⟶ D.X 1) (hj : j ≫ q = 0),
      (ShortComplex.mk j q hj).ShortExact → ((ShortComplex.mk j q hj).map R).ShortExact) :
    ∃ (N : StackFiniteLocallyFreeModule X.X)
      (g : N.carrier ⟶ G.carrier) (h : N.carrier ⟶ H.carrier),
      (∀ x y, (N.pullback x).rank y = r + b) ∧ (∀ x y, (N.pullback x).rank y = s + a) ∧
      Epi (stackFiniteLocallyFree_toEtaleMap g) ∧ Epi (stackFiniteLocallyFree_toEtaleMap h) ∧
      L.map (stackFiniteLocallyFree_toEtaleMap g) ≫ i.hom ≫
        derivedCycleClass C (𝟙 (C.X 1)) ((C.isZero_of_isStrictlyLE 1 2 (by decide)).eq_of_tgt _ _) ≫
          (DerivedCategory.homologyFunctor A 1).map e.hom =
      L.map (stackFiniteLocallyFree_toEtaleMap h) ≫ j.hom ≫
        derivedCycleClass D (𝟙 (D.X 1)) ((D.isZero_of_isStrictlyLE 1 2 (by decide)).eq_of_tgt _ _) := by
  obtain ⟨c, hc⟩ := markedAdjunctionIso L R adj _ _ i
  obtain ⟨d, hd⟩ := markedAdjunctionIso L R adj _ _ j
  obtain ⟨W, p, q, N, t, g, h, hn, hn', hg, hh, gp, hq', he⟩ :=
    realizeRestrictedDerivedExtension X hX G H hr hs C D e R ha hb c d hp hq
  refine ⟨N, g, h, hn, hn', hg, hh, ?_⟩
  have h₁ := derivedCycleClass_of_marked_projection L R adj C p t.hom _ c i hc gp
  have h₂ := derivedCycleClass_of_marked_projection L R adj D q t.hom _ d j hd hq'
  rw [← Category.assoc i.hom, ← Category.assoc,
    h₁, Category.assoc, Category.assoc, he, h₂]

end HodgeAtoms.Stack
