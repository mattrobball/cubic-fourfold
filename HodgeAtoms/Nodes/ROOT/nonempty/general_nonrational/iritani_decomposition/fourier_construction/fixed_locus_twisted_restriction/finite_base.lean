module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_change_group
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteLocallyFreeOfRank
public import TauCeti.AlgebraicGeometry.GroupScheme.Isogeny.Basic
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.AffineEquivariantDMStack
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_affine
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.classifying_comparison
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.power_pair
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.smooth_finite
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.torsor_map_finite
import HodgeAtoms.Nodes.«def».chow.good_pair_quotient_smooth
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.rank_two_coordinates.standard
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_smooth
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison.torsor_atlas_trivialize
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.isReduced_of_smooth

import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.base_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.power_source

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry.Spaces
open MonoidalCategory CartesianMonoidalCategory
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

open HodgeAtoms.Stack
namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "BT" => quotientStackOver (Grp.X T) (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))))

/-- A compatible finite locally free map to a prescribed standard base for
the original torus, with an isomorphic base for the restricted action. -/
theorem bigJFixed_finite_base (b : T ⟶ T) (hb : TauCeti.GroupScheme.IsIsogeny b)
    (m : StackOver.Hom BT BT)
    (hm : ∀ (X : AffineEquivariantDMStack ℂ 1)
      (c : X.action.action ⟶ (trivialCoherentAction (yonedaGrp.obj T)
        (stackActionQuotientSliceStack T X.stack X.action).val).action),
      IsTorsorQuotientCoconeEvaluationId T X.stack
        (stackActionQuotientSliceStack T X.stack X.action) X.action c (𝟙 _) →
      IsTwoCartesian (stackActionQuotientChangeGroupMap T b X.stack X.action c).left
        (stackActionQuotientForget T X.stack (X.action.restrictGroup (yonedaGrp.map b))).left
        (stackActionQuotientForget T X.stack X.action).left m.left)
    (s : ℕ) (v d v' d' : ℤ) (hc : d - v < ((s + 1 : ℕ) : ℤ)) (hc' : d' - v' < ((s + 1 : ℕ) : ℤ)) :
    let a := mkStandardStablePair (k := ℂ) (r := 1) v d (s + 1) hc
    ∃ (c : EdidinGrahamStablePair (K := ℂ) 1 v' d') (g : c.pair.quotient ⟶ a.pair.quotient),
      c.codim = s + 1 ∧ c.pair.dimension = a.pair.dimension ∧
      Nonempty (c.pair.quotient ≅ a.pair.quotient) ∧
      Nonempty (@Iso ((schemeStack c.pair.quotient.left).toSchPseudofunctor ⟶
          (BT).X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
        (c.classifying.left.vcomp m.left) ((schemeStackMap g.left).vcomp a.classifying.left)) ∧
      IsFinite g.left ∧ Flat g.left ∧
        ∃ n : ℕ, 0 < n ∧ Stacks.Morphisms.IsFiniteLocallyFreeOfRank g.left n := by
  intro a
  let actU := a.pair.torsorObject.act
  obtain ⟨c, i, _, hcod, hdim, ⟨q⟩, hi, _, hif, his⟩ := bigJFixed_power_source b hb s v d v' d' hc hc'
  let actV := c.pair.torsorObject.act
  have torU : IsFppfGTorsor (G := (T).X) a.pair.torsorObject.π := a.pair.torsorObject.isTorsor
  have torV : IsFppfGTorsor (G := (T).X) c.pair.torsorObject.π := c.pair.torsorObject.isTorsor
  obtain ⟨hU1, hU2, hU3, _⟩ := stablePair_total_geometry a
  obtain ⟨hB1, _, hB3⟩ := standardPairBaseGeometry 1 s v d hc
  have hBi : IsIntegral a.pair.quotient.left := hB1
  have hBp : IsProper a.pair.quotient.hom := hB3.isProper
  have hBs : Smooth a.pair.quotient.hom :=
    (pair_quotient_smoothOfRelativeDimension 1 a).smooth
  have hCs : Smooth c.pair.quotient.hom :=
    (pair_quotient_smoothOfRelativeDimension 1 c).smooth
  have hCiso : IsIso q.hom.left := inferInstanceAs (IsIso ((Over.forget S).map q.hom))
  have hCinv : IsIso q.inv.left := inferInstanceAs (IsIso ((Over.forget S).map q.inv))
  have hCp : IsProper c.pair.quotient.hom := by rw [← Over.w q.hom]; infer_instance
  have hCi : IsIntegral c.pair.quotient.left :=
    isIntegral_of_smooth_of_surjective c.pair.quotient.hom q.inv.left
  obtain ⟨g, i', σ, τ, hi', hg, hiso⟩ := exists_classifying_comparison b m hm
    c.pair.torsorObject a.pair.torsorObject i hi c.classifying a.classifying
    c.classifies a.classifies
  have hif' : IsFinite i'.left := by rw [hi']; infer_instance
  have his' : Surjective i'.left := by rw [hi']; infer_instance
  obtain ⟨hgf, hgs⟩ := torsorMap_base_finite (r := 1) c.pair.torsorObject.π
    a.pair.torsorObject.π i' g hg
  exact ⟨c, g, hcod, hdim, ⟨q⟩, hiso, hgf, finiteLocallyFree_of_finite_surjective
    c.pair.quotient.hom a.pair.quotient.hom g.left⟩

end HodgeAtoms
