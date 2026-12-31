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
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.realize_extension
import HodgeAtoms.Nodes.def.chern_operations_dm_stacks.whitney_formula.segre_whitney_carrier_lift2
import HodgeAtoms.Nodes.def.chern_operations_dm_stacks.whitney_formula.segre_whitney_etale_lift3
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_euler_cap_independent.foundations

import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_extension
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_adjunction
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.counit_extension
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.epi_extension

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u v w z

set_option backward.isDefEq.respectTransparency false in
theorem realizeMarkedDerivedEpiExtension {S : Scheme.{u}} (X : StackOver S)
    (hX : IsDeligneMumford X.X) (G H : StackFiniteLocallyFreeModule X.X)
    {r s b : ℕ}
    (hr : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (G.pullback x).rank t = r)
    (hs : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (H.pullback x).rank t = s)
    {A : Type z} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
    (C D : CochainComplex A ℤ) [C.IsStrictlyGE 0] [C.IsStrictlyLE 1]
    [D.IsStrictlyGE 0] [D.IsStrictlyLE 1] (e : DerivedCategory.Q.obj C ⟶ DerivedCategory.Q.obj D)
    [Epi ((DerivedCategory.homologyFunctor A 1).map e)]
    (R : A ⥤ SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor))
    [R.Additive]
    (hb : EtaleModuleHasRank (R.obj (D.X 0)) b)
    (L : SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor) ⥤ A)
    (adj : L ⊣ R) [L.Additive] [PreservesFiniteColimits L]
    (hD : IsIso (adj.counit.app (D.X 0)))
    [IsIso (adj.unit.app (stackFiniteLocallyFree_toEtale G))]
    [IsIso (adj.unit.app (stackFiniteLocallyFree_toEtale H))]
    (i : L.obj (stackFiniteLocallyFree_toEtale G) ≅ C.X 1)
    (j : L.obj (stackFiniteLocallyFree_toEtale H) ≅ D.X 1)
    (hp : ∀ {W : A} (i : D.X 0 ⟶ W) (p : W ⟶ C.X 1) (hi : i ≫ p = 0),
      (ShortComplex.mk i p hi).ShortExact → ((ShortComplex.mk i p hi).map R).ShortExact) :
    ∃ (N : StackFiniteLocallyFreeModule X.X)
      (g : N.carrier ⟶ G.carrier) (h : N.carrier ⟶ H.carrier),
      (∀ x y, (N.pullback x).rank y = r + b) ∧
      Epi (stackFiniteLocallyFree_toEtaleMap g) ∧ Epi (L.map (stackFiniteLocallyFree_toEtaleMap h)) ∧
      L.map (stackFiniteLocallyFree_toEtaleMap g) ≫ i.hom ≫
        derivedCycleClass C (𝟙 (C.X 1)) ((C.isZero_of_isStrictlyLE 1 2 (by decide)).eq_of_tgt _ _) ≫
          (DerivedCategory.homologyFunctor A 1).map e =
      L.map (stackFiniteLocallyFree_toEtaleMap h) ≫ j.hom ≫
        derivedCycleClass D (𝟙 (D.X 1)) ((D.isZero_of_isStrictlyLE 1 2 (by decide)).eq_of_tgt _ _) := by
  obtain ⟨c, hc⟩ := markedAdjunctionIso L R adj _ _ i
  obtain ⟨d, hd⟩ := markedAdjunctionIso L R adj _ _ j
  obtain ⟨W, p, q, k, hk, sp, hq, -, he⟩ := twoTermDerivedEpiExtension C D e
  have sp' := hp k p hk sp
  obtain ⟨N, t, g, _, hn, _, gp, _⟩ := realizeCommonEtaleExtension X hX G G hr hr
    hb hb c c (R.map p) (R.map p) (R.map k) (R.map k) sp' sp'
  let h := etaleMap_carrierMap X hX N H hn hs (t.hom ≫ R.map q ≫ d.hom)
  have hq' : stackFiniteLocallyFree_toEtaleMap h = t.hom ≫ R.map q ≫ d.hom :=
    etaleMap_carrierMap_toEtaleMap X hX N H hn hs _
  have : Epi (R.map p) := sp'.epi_g
  refine ⟨N, g, h, hn, ?_, ?_, ?_⟩
  · rw [gp]
    infer_instance
  · have hC : IsIso (adj.counit.app (C.X 1)) := by
      have : IsIso (L.map c.inv ≫ adj.counit.app (C.X 1)) := hc.symm ▸ i.isIso_hom
      exact IsIso.of_isIso_comp_left (L.map c.inv) _
    have : IsIso (adj.counit.app (D.X 1)) := by
      have : IsIso (L.map d.inv ≫ adj.counit.app (D.X 1)) := hd.symm ▸ j.isIso_hom
      exact IsIso.of_isIso_comp_left (L.map d.inv) _
    have : IsIso (adj.counit.app W) := isIso_counit_of_shortExact adj sp sp' hD hC
    have : Epi (L.map (R.map q)) := by
      apply (epi_comp_iff_of_isIso _ (adj.counit.app (D.X 1))).mp
      have eq : L.map (R.map q) ≫ adj.counit.app (D.X 1) = adj.counit.app W ≫ q :=
        adj.counit.naturality q
      rw [eq]
      infer_instance
    rw [hq', Functor.map_comp, Functor.map_comp]
    infer_instance
  have h₁ := derivedCycleClass_of_marked_projection L R adj C p t.hom _ c i hc gp
  have h₂ := derivedCycleClass_of_marked_projection L R adj D q t.hom _ d j hd hq'
  rw [← Category.assoc i.hom, ← Category.assoc,
    h₁, Category.assoc, Category.assoc, he, h₂]

end HodgeAtoms.Stack
