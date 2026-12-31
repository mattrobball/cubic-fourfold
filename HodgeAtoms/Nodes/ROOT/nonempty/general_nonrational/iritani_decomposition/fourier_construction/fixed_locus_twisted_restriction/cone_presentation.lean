module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_kernel_sequences
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.point_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cone_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.kernel_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.local_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_qc_bounded

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- A perfect cone of amplitude in degrees minus one and zero has a global
two-term resolution when the middle term has one and the first term is
nonpositive. Retain the degree zero bundle and compare kernels étale locally. -/
theorem bigJFixed_cone_presentation {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    {E G R : DerivedCategory (DifferentialStackModules X)}
    (P : GlobalTwoTermPresentation X hX G)
    {a : E ⟶ G} {b : G ⟶ R} {c : R ⟶ E⟦1⟧}
    (cone : Triangle.mk a b c ∈ distTriang _) (hl : E.IsLE 0)
    (hr : PerfectAmplitudeComplex X hX R) :
    Nonempty (GlobalTwoTermPresentation X hX R) := by
  have hg : R.IsGE (-1) := by
    rw [DerivedCategory.isGE_iff]
    intro n hn
    exact (perfectAmplitudeComplex_qc_bounded hX R hr).2 n (by omega) (by omega)
  let h := show (ComplexShape.up ℤ).Rel (-1) 0 by decide
  let j := Stacks.CochainComplex.doubleInclQ P.differential h
  let δ := Stacks.CochainComplex.doubleProjQ P.differential h
  have model : Triangle.mk ((singleFunctor _ 0).map P.differential)
      (j ≫ P.iso.hom) (P.iso.inv ≫ δ) ∈ distTriang _ := by
    refine isomorphic_distinguished _ (Stacks.CochainComplex.doubleTriangleQ_distinguished
      P.differential h) _ (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) P.iso.symm ?_ ?_ ?_)
    all_goals simp [j,δ]
  obtain ⟨K,d,e,_,_,tri,_⟩ := bigJFixed_cone_cover model cone hl hg
  have hk : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) K := by
    obtain ⟨ι,V,v,hv,hjoint,hpres⟩ := hr
    refine bigJFixed_local_bundle hX K ι V v hv hjoint ?_
    intro i
    obtain ⟨M,A,u,p,z,seq,hm,ha⟩ :=
      bigJFixed_chart_kernel_sequences hX P.zero_locallyFree tri (v i) (hv i) (hpres i)
    exact bigJFixed_kernel_bundle (schemeStack_isDeligneMumford (V i))
      (ShortComplex.mk u p z) seq hm ha
  let iso := isoTriangleOfIso₁₂ _ _ (Stacks.CochainComplex.doubleTriangleQ_distinguished d h)
    tri (Iso.refl _) (Iso.refl _) (by simp)
  exact ⟨GlobalTwoTermPresentation.of hX d hk P.zero_locallyFree (Triangle.π₃.mapIso iso)⟩

end HodgeAtoms.Stack
