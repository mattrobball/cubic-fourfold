module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.comm_square_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_postcomposition
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api
public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

variable {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {X' S' : StackInGroupoids.{0}} {p' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
  {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor} {i : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {e : g ≫ p ≅ p' ≫ i}

theorem coneSpecialization_pairSquare (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    {W : RelativeConeEmbeddingChart p} {W' : RelativeConeEmbeddingChart p'}
    (sq : EmbeddingChartMorphism (g := g) (i := i) e W W')
    (O₁ : AlgebraicSpaceEtaleObject (schemeStack W.U).toSchPseudofunctor)
    (O₂ : AlgebraicSpaceEtaleObject (schemeStack W'.U).toSchPseudofunctor) :
  let Z₁ := (normalSheafChartEtaleObject W).object
  let Z₂ := (normalSheafChartEtaleObject W').object
  let u : (sectionPairPresheaf g Z₁ hX hX').obj (op Z₂) :=
    ⟨AlgSpace.ofScheme.map sq.h, Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
      (eqToIso (schemeStackMap_def sq.h).symm) W.toSource ≪≫ sq.c₁.symm⟩
  let Z := Z₁
  let hU : IsDeligneMumford (schemeStack W.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.U)
  let hU₂ : IsDeligneMumford (schemeStack W'.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W'.U)
  ∀ (v : (sectionPairPresheaf (schemeStackMap sq.h) O₁ hU hU₂).obj (op O₂)),
  let f₁ := ((sliceChartFunctor hX Z).obj O₁).hom
  let f₂ := ((sliceChartFunctor hX' Z₂).obj O₂).hom
  let pt : (sectionPairPresheaf W.toSource Z hX hU).obj (op O₁) :=
    ⟨EtaleSiteHom.φ f₁, (EtaleSiteHom.iso f₁).symm⟩
  let pt₂ : (sectionPairPresheaf W'.toSource Z₂ hX' hU₂).obj (op O₂) :=
    ⟨EtaleSiteHom.φ f₂, (EtaleSiteHom.iso f₂).symm⟩
  let cL := etaleCompositeSectionPair g W'.toSource hX hX' hU₂ Z Z₂ O₂ u pt₂
  let cR := etaleCompositeSectionPair W.toSource (schemeStackMap sq.h) hX hU hU₂ Z O₁ O₂ pt v
  (⟨cL.1, cL.2 ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) O₂.v sq.c₁⟩ :
    (sectionPairPresheaf (Pseudofunctor.StrongTrans.vcomp (schemeStackMap sq.h) W.toSource) Z hX hU₂).obj (op O₂)) = cR := by
  intro Z₁ Z₂ u Z hU hU₂ v f₁ f₂ pt pt₂ cL cR
  have hf : cL.1 = cR.1 := by
    rw [etaleCompositeSectionPair_fst, etaleCompositeSectionPair_fst]
    apply ObjectProperty.hom_ext
    ext Q z
    have hv := (v.2.inv.as.app ⟨Q⟩).toNatTrans.app (ULift.up (Discrete.mk z))
    have hh : ((schemeStackMap sq.h).app ⟨Q⟩).toFunctor.obj
        ((O₂.v.app ⟨Q⟩).toFunctor.obj (ULift.up (Discrete.mk z))) =
        (O₁.v.app ⟨Q⟩).toFunctor.obj (ULift.up (Discrete.mk (v.1.hom.app Q z))) := by
      apply ULift.ext
      exact Discrete.ext (Discrete.eq_of_hom hv)
    generalize hw : v.1.hom.app Q z = w at hh
    rw [schemeStackMap_def] at hh
    subst w
    exact congrArg (fun x => HodgeAtoms.Stack.pt (yoneda.obj W.U) x) hh
  have h := EmbeddingChartMorphism.chartSquare_compositePair hX hX' sq O₁ O₂ pt v rfl
    (fun _ _ => HEq.rfl) hf
  change cL = ⟨cR.1, cR.2 ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) O₂.v sq.c₁.symm⟩ at h
  rw [h]
  let δ := Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) O₂.v sq.c₁
  have ht : (cR.2 ≪≫ δ.symm) ≪≫ δ = cR.2 := by simp
  exact congrArg (fun t => (⟨cR.1,t⟩ : (sectionPairPresheaf
    (Pseudofunctor.StrongTrans.vcomp (schemeStackMap sq.h) W.toSource) Z hX hU₂).obj (op O₂))) ht
end HodgeAtoms.Stack
