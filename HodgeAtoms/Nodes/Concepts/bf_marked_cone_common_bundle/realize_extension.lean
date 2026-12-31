module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank
public import HodgeAtoms.Nodes.def.stack_layer.stack_over
public import HodgeAtoms.Nodes.def.stack_layer.deligne_mumford_stack
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.dualModules
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_open_restriction_cone_witness.geometry
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.chern.extension_rank
import HodgeAtoms.Nodes.def.chern_operations_dm_stacks.whitney_formula.segre_whitney_etale_lift3
import HodgeAtoms.Nodes.def.chern_operations_dm_stacks.whitney_formula.segre_whitney_carrier_lift2
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_euler_cap_independent.foundations
import HodgeAtoms.Nodes.def.chow.equivariant_chern_operations_compatible.padding

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A common extension on the small étale site gives one Cartesian bundle with both
pointwise rank formulas and carrier maps realizing the two projections. -/
theorem realizeCommonEtaleExtension {S : Scheme.{u}} (X : StackOver S)
    (hX : IsDeligneMumford X.X) (G H : StackFiniteLocallyFreeModule X.X)
    {r s a b : ℕ}
    (hr : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (G.pullback x).rank t = r)
    (hs : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (H.pullback x).rank t = s)
    {W A B C D : SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor)}
    (ha : EtaleModuleHasRank A a) (hb : EtaleModuleHasRank B b)
    (c : C ≅ stackFiniteLocallyFree_toEtale G) (d : D ≅ stackFiniteLocallyFree_toEtale H)
    (p : W ⟶ C) (q : W ⟶ D) (i : B ⟶ W) (j : A ⟶ W)
    {hi : i ≫ p = 0} {hj : j ≫ q = 0}
    (sp : (ShortComplex.mk i p hi).ShortExact) (sq : (ShortComplex.mk j q hj).ShortExact) :
    ∃ (N : StackFiniteLocallyFreeModule X.X) (e : stackFiniteLocallyFree_toEtale N ≅ W)
      (g : N.carrier ⟶ G.carrier) (h : N.carrier ⟶ H.carrier),
      (∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (N.pullback x).rank t = r + b) ∧
      (∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (N.pullback x).rank t = s + a) ∧
      stackFiniteLocallyFree_toEtaleMap g = e.hom ≫ p ≫ c.hom ∧
      stackFiniteLocallyFree_toEtaleMap h = e.hom ≫ q ≫ d.hom := by
  have hc : EtaleModuleHasRank C r := etaleModuleHasRank_of_iso c.symm
    (stackFiniteLocallyFree_toEtale_hasRank hX G r hr)
  have hd : EtaleModuleHasRank D s := etaleModuleHasRank_of_iso d.symm
    (stackFiniteLocallyFree_toEtale_hasRank hX H s hs)
  have hw : EtaleModuleHasRank W (r + b) := by
    rw [Nat.add_comm]
    exact etaleModuleHasRank_of_shortExact (ShortComplex.mk i p hi) sp hb hc
  have hw' : EtaleModuleHasRank W (s + a) := by
    rw [Nat.add_comm]
    exact etaleModuleHasRank_of_shortExact (ShortComplex.mk j q hj) sq ha hd
  obtain ⟨N, hn, ⟨e⟩⟩ := stackFiniteLocallyFree_ofEtale_hasRank hX W (r + b) hw
  obtain ⟨N', hn', ⟨e'⟩⟩ := stackFiniteLocallyFree_ofEtale_hasRank hX W (s + a) hw'
  let f := etaleIso_carrierIsoVar X hX N N' hn hn' (e ≪≫ e'.symm)
  refine ⟨N, e, etaleMap_carrierMap X hX N G hn hr (e.hom ≫ p ≫ c.hom),
    etaleMap_carrierMap X hX N H hn hs (e.hom ≫ q ≫ d.hom), hn, ?_, ?_, ?_⟩
  · exact fun x t => (stackFiniteLocallyFree_rank_eq_of_iso (F := N) (G := N') f x t).trans
      (hn' x t)
  · exact etaleMap_carrierMap_toEtaleMap X hX N G hn hr _
  · exact etaleMap_carrierMap_toEtaleMap X hX N H hn hs _

end HodgeAtoms.Stack
