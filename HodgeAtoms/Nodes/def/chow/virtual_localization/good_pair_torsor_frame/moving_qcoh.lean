module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory_public.dmTruncation
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.restriction.presentation
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.isDmSmallQcoh_shift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.grr_etale_frames
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_perfect_pullback_chart_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_total_qc_weak_serre_aux
import StacksFrontier.AlgebraicGeometry.DerivedQCoh.QuasiCoherentObjectsExactEquivalences
import StacksFrontier.Algebra.Homology.DerivedCategory.SerreSubcategoryCone

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms

universe u
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
variable {X : StackInGroupoids.{u}}

set_option quotPrecheck false in
local notation "ét(" N ")" =>
  (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj (stackFiniteLocallyFree_toEtale N)

/-- The middle term of a triangle of a vector bundle and a shifted vector bundle has
quasi-coherent cohomology. -/
theorem isDmSmallQcoh_moving (hX : IsDeligneMumford X)
    (M N : StackFiniteLocallyFreeModule X) {K : DerivedCategory (DifferentialStackModules X)}
    (i : dmDegreeZero ét(M) ⟶ K) (p : K ⟶ (dmDegreeZero ét(N))⟦(1 : ℤ)⟧)
    (d : (dmDegreeZero ét(N))⟦(1 : ℤ)⟧ ⟶ (dmDegreeZero ét(M))⟦(1 : ℤ)⟧)
    (h : Triangle.mk i p d ∈ distTriang _) : IsDmSmallQcoh hX K := by
  let P := SheafOfModules.isQuasicoherent
    (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))
  have hw : Stacks.CategoryTheory.ObjectProperty.IsWeakSerreClass P :=
    isWeakSerreClass_isQuasicoherent_smallRing_aux hX
  have one (V : StackFiniteLocallyFreeModule X) : IsDmSmallQcoh hX (dmDegreeZero ét(V)) := by
    have := etaleSite_hasPullbacks X.toSchPseudofunctor
    obtain ⟨q, hq, hf⟩ := stackFiniteLocallyFree_toEtale_finiteLocalFrames hX V
    have hv : P ét(V) := isQuasicoherent_of_isFiniteLocallyFree_dm (X := X) _
      (restrictScalarsIso_isFiniteLocallyFree (structureSheafComparison X)
        (stackFiniteLocallyFree_toEtale V) ⟨q.isLocallyFree, q.isFinitePresentation⟩)
    apply (isDmSmallQcoh_iff hX _).mpr
    exact Stacks.DerivedCategoryB.derivedCategoryB_singleFunctor_obj P
      (Stacks.WeakSerre.isWeakSerre_of_isWeakSerreClass P) 0 hv
  apply (isDmSmallQcoh_iff hX _).mpr
  have hc := Stacks.DerivedCategoryB.derivedCategoryB_isClosedUnderIsomorphisms P
    (Stacks.WeakSerre.isWeakSerre_of_isWeakSerreClass P)
  exact (Stacks.DerivedCategoryB.derivedCategoryB P).ext_of_isTriangulatedClosed₂
    (Triangle.mk i p d) h ((isDmSmallQcoh_iff hX _).mp (one M))
    ((isDmSmallQcoh_iff hX _).mp (isDmSmallQcoh_shift hX _ (one N)))

end HodgeAtoms
