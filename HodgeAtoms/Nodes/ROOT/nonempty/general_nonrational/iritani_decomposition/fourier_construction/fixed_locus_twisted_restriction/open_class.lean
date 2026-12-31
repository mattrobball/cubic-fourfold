module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.piecewise_bf_gluing
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class_presentation_independence
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_open_restriction
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_open_restriction_cone_witness
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso
import HodgeAtoms.Nodes.Concepts.piecewise_bf_pullback_theory
import HodgeAtoms.Nodes.Concepts.piecewise_bf_rank_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_empty
import HodgeAtoms.Nodes.def.chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.def.chow.refined_gysin_segre.degree_transport

public import HodgeAtoms.Nodes.Concepts.piecewise_bf_overlap_theories
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans BigOperators

namespace HodgeAtoms
open HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory

/-- A compatible theory on an open piece computes the restricted class in
the common virtual degree, even after stabilization of its resolution. -/
theorem bigJFixed_open_class
    {K : Type} [Field K]
    {X U B : StackOver (Spec (CommRingCat.of K))} {b : ℤ} {r s a c : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hU : IsSeparatedDMFiniteType U)
    (hB : SmoothAlgebraicStackOfDimension B b) (j : StackOver.Hom U X)
    (hj : representableOpenImmersion X.X.toSchPseudofunctor U.X.toSchPseudofunctor j.left)
    (p : StackOver.Hom X B) (f : StackOver.Hom U B)
    (e : (j.left ≫ p.left : U.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅
      f.left ≫ (𝟙 B.X : StackInGroupoids.Hom B.X B.X))
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (F : RelativePerfectObstructionTheory f.left hU.1 hB.1)
    (W : BehrendFantechiConeWitness hX hB p E r s)
    (V : BehrendFantechiConeWitness hU hB f F a c)
    (h : E.IsBaseChangeCompatible F j.left (𝟙 B.X) e)
    (hr : (c : ℤ) - a = (s : ℤ) - r) :
    openChowRestriction hU hX j hj _ (behrendFantechiVirtualClass hX hB p E W) =
      rationalChowReindex (show b + (c : ℤ) - a = b + (s : ℤ) - r by omega)
        (behrendFantechiVirtualClass hU hB f F V) := by
  obtain ⟨G,hG,t⟩ := exists_pullbackTheory_of_openImmersion hX hU hB j hj p f e E W
  have flat := representableOpenImmersion_flat_pure_zero j.left hj
  obtain ⟨-,J,-⟩ := behrendFantechi_openRestrictionConeWitness hX hU hB j hj flat.1 flat.2
    p f e E G hG t W.geometry
  obtain ⟨i,hi⟩ := RelativePerfectObstructionTheory.IsBaseChangeCompatible.compare h hG
  rw [openChowRestriction_apply]
  exact (behrendFantechiVirtualClass_openRestriction hX hU hB j hj flat.1 flat.2
    p f e E G hG t W J).trans
    (behrendFantechiVirtualClass_presentationIndependence hU hB f F G V J i hi hr).symm

end HodgeAtoms
