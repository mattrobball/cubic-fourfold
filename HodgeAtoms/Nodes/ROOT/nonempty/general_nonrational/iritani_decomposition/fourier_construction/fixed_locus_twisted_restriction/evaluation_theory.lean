module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.evaluation_extension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.relative_arrow
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.HasRanks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_two_term_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.chern.finite_frames
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.chern.extension_rank
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ChangeOfRingsExactness

public section

open CategoryTheory CategoryTheory.Pretriangulated TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open DerivedCategory

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory

/-- Construct a globally presented relative obstruction theory from a lifted
evaluation differential and the evaluation cotangent triangle. The new
negative term extends the old one by the pulled back cotangent bundle. -/
theorem bigJFixed_evaluation_theory
    {X B : StackInGroupoids.{0}} {f : StackInGroupoids.Hom X B}
    (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B)
    (P : RelativeDmCotangentPresentation f)
    {E L : DerivedCategory (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))} (V : GlobalTwoTermPresentation X hX E)
    (φ : E ⟶ L) (h₀ : IsIso ((homologyFunctor _ 0).map φ))
    (h₁ : Epi ((homologyFunctor _ (-1)).map φ))
    (A : SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) (ha : SheafOfModules.isFiniteLocallyFree (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) A)
    (u : (singleFunctor _ 0).obj A ⟶ E)
    (p : (singleFunctor _ 0).obj A ⟶ L)
    (q : L ⟶ P.cotangentObject hX hB)
    (r : P.cotangentObject hX hB ⟶ ((singleFunctor _ 0).obj A)⟦1⟧)
    (lower : Triangle.mk p q r ∈ distTriang _) (lift : u ≫ φ = p)
    {a b c : ℕ}
    (hn : EtaleModuleHasRank ((SheafOfModules.restrictScalars.{1}
      (structureSheafComparison X).inv).obj V.neg) a)
    (hz : EtaleModuleHasRank ((SheafOfModules.restrictScalars.{1}
      (structureSheafComparison X).inv).obj V.zero) b)
    (hc : EtaleModuleHasRank ((SheafOfModules.restrictScalars.{1}
      (structureSheafComparison X).inv).obj A) c) :
    ∃ (F : RelativePerfectObstructionTheory f hX hB) (M : SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
      (i : V.neg ⟶ M) (π : M ⟶ A) (z : i ≫ π = 0) (m : M ⟶ V.zero)
      (v : E ⟶ Q.obj F.resolution) (w : Q.obj F.resolution ⟶ ((singleFunctor _ 0).obj A)⟦1⟧)
      (ψ : Q.obj F.resolution ⟶ P.cotangentObject hX hB),
      F.HasRanks (a+c) b ∧ (ShortComplex.mk i π z).ShortExact ∧ i ≫ m = V.differential ∧
      F.resolution = HomologicalComplex.double (c := ComplexShape.up ℤ)
        (i₀ := -1) (i₁ := 0) m (by decide) ∧
      F.presentation = P ∧ HEq F.morphism ψ ∧
      Triangle.mk u v w ∈ distTriang _ ∧ v ≫ ψ = φ ≫ q ∧ ψ ≫ r = w := by
  obtain ⟨R,v,w,upper⟩ := distinguished_cocone_triangle u
  obtain ⟨ψ,hv,hw,hiso,hepi⟩ := bigJFixed_relative_arrow upper lower φ lift h₀ h₁
    (isZero_of_isLE _ 0 1 (by decide))
  let h := show (ComplexShape.up ℤ).Rel (-1) 0 by decide
  let j := Stacks.CochainComplex.doubleInclQ V.differential h
  let δ := Stacks.CochainComplex.doubleProjQ V.differential h
  have abs : Triangle.mk ((singleFunctor _ 0).map V.differential)
      (j ≫ V.iso.hom) (V.iso.inv ≫ δ) ∈ distTriang _ := by
    refine isomorphic_distinguished _ (Stacks.CochainComplex.doubleTriangleQ_distinguished
      V.differential h) _ (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) V.iso.symm ?_ ?_ ?_)
    all_goals simp [j,δ]
  obtain ⟨M,i,π,z,m,seq,im,⟨e⟩⟩ :=
    bigJFixed_evaluation_extension V.differential abs upper
  have hm := isFiniteLocallyFree_of_shortExact_site.{1,1,1} (R := structureSheafCommRing X.toSchPseudofunctor) (ShortComplex.mk i π z) seq V.neg_locallyFree ha
  have rank := etaleModuleHasRank_of_shortExact _
    (Stacks.SheafOfModules.ChangeOfRings.shortExact_map_restrictScalars
      (structureSheafComparison X).inv seq) hn hc
  let F : RelativePerfectObstructionTheory f hX hB := {
    presentation := P
    resolution := HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) m h
    boundedBelow := by
      rw [CochainComplex.isStrictlyGE_iff]
      intro k hk
      apply HomologicalComplex.isZero_double_X <;> omega
    boundedAbove := by
      rw [CochainComplex.isStrictlyLE_iff]
      intro k hk
      apply HomologicalComplex.isZero_double_X <;> omega
    finiteLocallyFreeMinusOne := by simpa [HomologicalComplex.double] using hm
    finiteLocallyFreeZero := by simpa [HomologicalComplex.double] using V.zero_locallyFree
    morphism := e.hom ≫ ψ
    isoH0 := by rw [Functor.map_comp]; infer_instance
    epiHMinus1 := by rw [Functor.map_comp]; infer_instance }
  refine ⟨F,M,i,π,z,m,v ≫ e.inv,e.hom ≫ w,e.hom ≫ ψ,?_,seq,im,rfl,rfl,HEq.rfl,?_,?_,?_⟩
  · exact ⟨by simpa [F, HomologicalComplex.double] using rank,
      by simpa [F, HomologicalComplex.double] using hz⟩
  · refine isomorphic_distinguished _ upper _ (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) e ?_ ?_ ?_)
    all_goals simp
  · rw [Category.assoc, Iso.inv_hom_id_assoc, hv]
  · rw [Category.assoc, hw]

end HodgeAtoms
