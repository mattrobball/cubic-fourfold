module
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_bundle_stack_splitting.torsor_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_inverse
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_unit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_retract

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_map
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derivedUnitAction.pullback
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.monomial_pullback
public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option quotPrecheck false
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)

open CategoryTheory.MonoidalCategory
/-- Pull a separated character summand to a test stack, expressing
the difference there in terms of the test stack's scalar. -/
theorem bigJFixed_character_pull {S : Scheme.{0}} {X Y : StackInGroupoids.{0}}
    (q : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (f : StackInGroupoids.Hom X (schemeStack (splitTorusOver S (ULift.{0} (Fin 1))).X.left))
    (g : StackInGroupoids.Hom Y (schemeStack (splitTorusOver S (ULift.{0} (Fin 1))).X.left))
    (hg : q.vcomp f = g) (χ : TauCeti.SplitTorus.characterGroup (Fin 1))
    {K N : D[X]} (P : Retract N K) (a : K ⟶ K)
    (h : bigJFixed_spectral_retract (a - derivedUnitAction (Z := X) (dmMonomialEndo f χ) K) P) :
    let L := dmStackDerivedPullback q hX hY
    bigJFixed_spectral_retract (L.map a - derivedUnitAction (Z := Y) (dmMonomialEndo g χ) (L.obj K))
      (P.map L) := by
  intro L
  subst g
  have : L.Additive := dmStackDerivedPullback_additive q hX hY
  obtain ⟨hi,hr,hu⟩ := (bigJFixed_spectral_retract_iff ..).mp h
  rw [← bigJFixed_character_map q hX hY f χ K]
  change bigJFixed_spectral_retract (L.map a - L.map _) (P.map L)
  rw [← L.map_sub]
  apply (bigJFixed_spectral_retract_iff ..).mpr
  refine ⟨?_,?_,?_⟩
  · change L.map P.i ≫ L.map _ = 0
    rw [← L.map_comp,hi,L.map_zero]
  · change L.map _ ≫ L.map P.r = 0
    rw [← L.map_comp,hr,L.map_zero]
  · change IsIso (L.map _ + L.map P.r ≫ L.map P.i)
    rw [← L.map_comp,← L.map_add]
    infer_instance
end HodgeAtoms.Stack
