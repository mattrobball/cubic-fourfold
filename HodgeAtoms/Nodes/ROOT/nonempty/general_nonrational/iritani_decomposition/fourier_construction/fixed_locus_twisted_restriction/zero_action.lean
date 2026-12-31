module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.quotient_weight
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_trans_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_dual_to_etale_of_carrier_iso

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open MonoidalCategory Scheme.Modules Opposite
open scoped TensorProduct

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
local notation "M" => Pseudofunctor.CoGrothendieck.map

/-- If a restricted line descends to the ordinary component, every
automorphism over the identity of that component acts trivially on
the original line at the image point. -/
theorem bigJFixed_zero_action {A B C : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom A B) (q : StackInGroupoids.Hom A C)
    (L : StackFiniteLocallyFreeModule C) (N : StackFiniteLocallyFreeModule B)
    (e : (stackFiniteLocallyFree_pullback q L).carrier ≅
      (stackFiniteLocallyFree_pullback p N).carrier)
    {z : A.toSchPseudofunctor.CoGrothendieck}
    (a : z ⟶ z) (ha : a.base = 𝟙 z.base) (hp : (M p).map a = 𝟙 _) :
    bigJFixed_scalar_action L ((M q).map a) ha 1 := by
  obtain ⟨b, f⟩ := a
  change b = 𝟙 _ at ha
  subst b
  let a : z ⟶ z := ⟨𝟙 _, f⟩
  have same {X : StackInGroupoids.{u}} (V : StackFiniteLocallyFreeModule X)
      {y : X.toSchPseudofunctor.CoGrothendieck} (g h : y ⟶ y) (he : g = h) :
      HEq (stackFiniteLocallyFree_trans V g) (stackFiniteLocallyFree_trans V h) := by
    subst h
    rfl
  obtain ⟨φ, hφ⟩ := stackFiniteLocallyFree_pullbackIso_of_carrier_iso e
  have h₁ := hφ a
  have h₂ := hφ (𝟙 z)
  rw [stackFiniteLocallyFree_trans_pullback, stackFiniteLocallyFree_trans_pullback] at h₁ h₂
  have hN : stackFiniteLocallyFree_trans N ((M p).map a) =
      stackFiniteLocallyFree_trans N ((M p).map (𝟙 z)) :=
    eq_of_heq (same N _ _ (hp.trans ((M p).map_id z).symm))
  have hL : stackFiniteLocallyFree_trans L ((M q).map a) =
      stackFiniteLocallyFree_trans L (𝟙 ((M q).obj z)) := by
    refine Eq.trans ?_ (eq_of_heq (same L ((M q).map (𝟙 z)) _ ((M q).map_id z)))
    apply Iso.ext
    apply (cancel_mono (φ z).hom).mp
    rw [← Iso.trans_hom, ← Iso.trans_hom, ← h₁, ← h₂, hN]
    rfl
  unfold bigJFixed_scalar_action
  rw [globalSectionsSmul_one, Category.comp_id]
  have h := bigJFixed_transition_hom L ((M q).map a) (𝟙 _) rfl
  rw [hL] at h
  exact (cancel_epi ((pullbackCongr (rfl : 𝟙 z.base = 𝟙 z.base)).hom.app
    (L.pullback ((M q).obj z)).obj)).mp
    (h.trans (bigJFixed_transition_hom L (𝟙 ((M q).obj z)) (𝟙 _) rfl).symm)

end HodgeAtoms
