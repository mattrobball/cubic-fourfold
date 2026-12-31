module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.bf_cone_flat_base_change_witness
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_open_restriction_cone_witness.open_restriction_flat_inputs
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.is_two_cartesian_with_cell_of_is_fiberwise_equiv

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- An equivalence over a fixed smooth base transports a cone witness
to one of the same ranks, with compatible theory and virtual class. -/
theorem behrendFantechiVirtualClass_equiv
    {K : Type} [Field K] {X X' B : StackOver (Spec (CommRingCat.of K))}
    {b : ℤ} {r₁ r₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hX' : IsSeparatedDMFiniteType X')
    (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B) (p' : StackOver.Hom X' B)
    (g : StackOver.Hom X' X) (hg : g.left.IsFiberwiseEquiv)
    (flat : IsFlatMorphismDMStacks g.left) (pure : IsPureRelativeDimensionDMStacks g.left 0)
    (e : (g.left ≫ p.left : X'.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅
      p'.left ≫ (𝟙 B.X : StackInGroupoids.Hom B.X B.X))
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (w : BehrendFantechiConeWitness (E := E) hX hB p r₁ r₀) :
    ∃ (F : RelativePerfectObstructionTheory p'.left hX'.1 hB.1)
      (w' : BehrendFantechiConeWitness (E := F) hX' hB p' r₁ r₀),
      E.IsBaseChangeCompatible F g.left (𝟙 B.X) e ∧
      rationalChowReindex (X := X'.X) (Int.add_zero (b + (r₀ : ℤ) - r₁))
        (rationalChowFlatPullback hX' hX g flat 0 pure _
          (behrendFantechiVirtualClass hX hB p E w)) =
        behrendFantechiVirtualClass hX' hB p' F w' := by
  let i : StackOver.Hom B B := 𝟙 B.toOver
  have hi : i.left.IsFiberwiseEquiv :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr fun _ =>
      show (𝟭 _).IsEquivalence from inferInstance
  have hsq := isTwoCartesianWithCell_of_isFiberwiseEquiv
    (i := p.left) (i' := p'.left) (c := e) hg hi
  obtain ⟨s, ha, hf, hs, hc⟩ := hsq.exists_square
  obtain ⟨a⟩ := hB.1.nonempty_smoothAtlas
  let A := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p'.left) hX'.1 hB.1 a
  have hflat : IsRepresentableWith (HoldsViaSome @Flat) i.left :=
    identity_isRepresentableWith_flat (X := B.X)
  obtain ⟨_, F, w', _, _, compat, -⟩ := bfConeFlatBaseChangeWitness hX hX' hB hB
    p p' g i e s ha hf hs hc hflat E w.geometry A
  refine ⟨F, w', compat, ?_⟩
  exact behrendFantechiVirtualClass_flatBaseChange hX hX' hB hB p p' g i e
    s ha hf hs hc hflat flat pure (by omega) E F compat w w'

end HodgeAtoms.Stack
