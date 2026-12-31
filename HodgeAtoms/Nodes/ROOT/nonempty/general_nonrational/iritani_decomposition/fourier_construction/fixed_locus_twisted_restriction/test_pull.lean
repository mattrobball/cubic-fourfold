module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_theory

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.frame

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.f_side_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.term_inclusion
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.f_side_presentation.api
public section
namespace HodgeAtoms
open Opposite AlgebraicGeometry CategoryTheory Limits HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts
open DerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false


/-- A comparison of obstruction arrows through the cochain pullback descends to the double complex of the pulled differential. -/
theorem bigJFixed_test_pull {K : Type} [Field K] {X A : StackOver (Spec (CommRingCat.of K))}
    {l : ℤ} {r r₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hA : SmoothAlgebraicStackOfDimension A l)
    (i : StackOver.Hom X A) (E : RelativePerfectObstructionTheory i.left hX.1 hA.1)
    {M : StackFiniteLocallyFreeModule X.X} (H : BigJFixedConeTest hX hA i E r r₀ M)
    (j : (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) H.P.differential (by decide)) ≅ E.resolution) (hj : Q.map j.hom = H.P.iso.hom)
    {P : StackInGroupoids.{0}} (hP : IsDeligneMumford P) (x : StackInGroupoids.Hom P X.X)
    {Z : DerivedCategory (DifferentialStackModules P)}
    (α : (dmStackDerivedPullback x hX.1 hP).obj (E.presentation.cotangentObject hX.1 hA.1) ⟶ Z) :
    let η := inducedEtaleRingedToposMorphism x hX.1 hP
    let U := Sheaf.modulePullback (structureSheafCommRing X.X.toSchPseudofunctor) (structureSheafCommRing P.toSchPseudofunctor) η
    letI : U.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (structureSheafCommRing X.X.toSchPseudofunctor) (structureSheafCommRing P.toSchPseudofunctor) η).choose
    ∀ {L : CochainComplex (DifferentialStackModules P) ℤ}
      (ι : (U.mapHomologicalComplex (ComplexShape.up ℤ)).obj E.resolution ≅ L)
      (ψ : Q.obj L ⟶ Z),
      (Sheaf.ringedToposPullbackCochainComparison (structureSheafCommRing X.X.toSchPseudofunctor) (structureSheafCommRing P.toSchPseudofunctor) η).app E.resolution ≫
        Q.map ι.hom ≫ ψ = (dmStackDerivedPullback x hX.1 hP).map E.morphism ≫ α →
    ∃ (p : (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) (U.map H.P.differential) (by decide)) ≅ L),
      (DerivedCategory.Q (C := DifferentialStackModules P)).map p.hom ≫ ψ = (pullbackPresentationIso x hX.1 hP H.P).hom ≫
        (dmStackDerivedPullback x hX.1 hP).map E.morphism ≫ α := by
  intro η U L ι ψ hψ
  let R := structureSheafCommRing X.X.toSchPseudofunctor
  let S := structureSheafCommRing P.toSchPseudofunctor
  have : U.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R S η).choose
  let C := U.mapHomologicalComplex (ComplexShape.up ℤ)
  let e := (cochainDoubleFunctorMapComplexIso U (-1)).app (Arrow.mk H.P.differential)
  let τ := Sheaf.ringedToposPullbackCochainComparison R S η
  let F := Sheaf.ringedToposTotalLeftPullback R S η
  obtain ⟨hτ,he⟩ := pullbackPresentationIso_hom x hX.1 hP H.P
  refine ⟨e ≪≫ C.mapIso j ≪≫ ι, ?_⟩
  have hn : F.map (Q.map j.hom) ≫ τ.app E.resolution =
      τ.app _ ≫ Q.map (C.map j.hom) := τ.naturality j.hom
  rw [← hψ, he, ← hj]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc]
  rw [reassoc_of% hn, asIso_inv, IsIso.inv_hom_id_assoc]

end HodgeAtoms
