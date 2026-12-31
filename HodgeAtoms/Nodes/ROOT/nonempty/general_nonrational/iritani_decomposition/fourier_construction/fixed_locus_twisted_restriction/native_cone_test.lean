module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_theory

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.frame

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.f_side_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.term_inclusion
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childA_dualModules
import HodgeAtoms.Nodes.Concepts.fixed_obstruction_theory_perfect.two_term_retract
public section
namespace HodgeAtoms
open Opposite AlgebraicGeometry CategoryTheory Limits HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts
open DerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false


/-- The cone hypotheses provide a dual test whose two-term presentation is induced by a chain isomorphism. -/
theorem bigJFixed_native_cone_test {K : Type} [Field K] {X A : StackOver (Spec (CommRingCat.of K))}
    {l : ℤ} {r r₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hA : SmoothAlgebraicStackOfDimension A l)
    (i : StackOver.Hom X A) (E : RelativePerfectObstructionTheory i.left hX.1 hA.1)
    (hE : E.ConeHypotheses hX hA i r r₀) :
    ∃ (M : StackFiniteLocallyFreeModule X.X) (H : BigJFixedConeTest hX hA i E r r₀ M)
      (j : (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) H.P.differential (by decide)) ≅ E.resolution), Q.map j.hom = H.P.iso.hom := by
  obtain ⟨M,M₀,δ,e₀,e₁,he,hM,hM₀⟩ :=
    dualModulesOfEtaleRanks X hX.1 (E.resolution.d (-1) 0) hE.ranks.1 hE.ranks.2
  have : E.resolution.IsStrictlyGE (-1) := E.boundedBelow
  have : E.resolution.IsStrictlyLE 0 := E.boundedAbove
  obtain ⟨a⟩ := isoDoubleOfTwoTerm E.resolution (by
    intro j h₁ h₀
    rcases (show j < -1 ∨ 0 < j by omega) with h | h
    · exact CochainComplex.isZero_of_isStrictlyGE _ _ _ h
    · exact CochainComplex.isZero_of_isStrictlyLE _ _ _ h)
  let P : GlobalTwoTermPresentation X.X hX.1 (Q.obj E.resolution) :=
    { neg := E.resolution.X (-1)
      zero := E.resolution.X 0
      neg_locallyFree := E.finiteLocallyFreeMinusOne
      zero_locallyFree := E.finiteLocallyFreeZero
      differential := E.resolution.d (-1) 0
      iso := Q.mapIso a.symm }
  exact ⟨M,⟨M₀,δ,hM,hM₀,e₀,e₁,he,P,e₀,e₁,he⟩,a.symm,rfl⟩

end HodgeAtoms
