module
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.representative_neighborhood
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.restriction_pair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.comm_square_conormal_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.comm_square_representative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.comm_square_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws

public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Mod(" X ")" => SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X))

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

variable {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}

set_option cleanup.letToHave false

attribute [local irreducible] inducedEtaleRingedToposMorphism Sheaf.modulePullback

/-- On the restricted chart, the identity comparison recovers the literal
restriction along the étale arrow used for the dual pairing. -/
theorem coneSpecialization_chartRestrictionValue (hX : IsDeligneMumford X)
    (M : Mod(X.toSchPseudofunctor))
    {W : RelativeConeEmbeddingChart p} {W' : RelativeConeEmbeddingChart p}
    (sq : EmbeddingChartMorphism (g := 𝟙 X.toSchPseudofunctor) (i := 𝟙 S.toSchPseudofunctor)
      (Bicategory.leftUnitor p ≪≫ (Bicategory.rightUnitor p).symm) W W') :
  let g := 𝟙 X.toSchPseudofunctor
  let Z₁ := (normalSheafChartEtaleObject W).object
  let Z₂ := (normalSheafChartEtaleObject W').object
  let u : (sectionPairPresheaf g Z₁ hX hX).obj (op Z₂) :=
    ⟨AlgSpace.ofScheme.map sq.h, Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
      (eqToIso (schemeStackMap_def sq.h).symm) W.toSource ≪≫ sq.c₁.symm⟩
  let a₀ := Sheaf.modulePullbackTwoIso.{1} (etaleRingedToposIdentityIso X hX) ≪≫
    Sheaf.modulePullbackIdIso (structureSheafCommRing X.toSchPseudofunctor)
  let t : Z₂ ⟶ Z₁ := ⟨AlgSpace.ofScheme.map sq.h, (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (a := (schemeStack W'.U).toSchPseudofunctor) (b := X.toSchPseudofunctor) W'.toSource).symm ≪≫ sq.c₁ ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (eqToIso (schemeStackMap_def sq.h)) W.toSource⟩
  ∀ x : M.val.obj (op Z₁), (a₀.hom.app M).val.app (op Z₂)
    (etaleSectionPullbackPub g hX hX M Z₁ Z₂ u x) = M.val.map t.op x := by
  intro g Z₁ Z₂ u a₀ t x
  have h := coneSpecialization_identityRestriction hX M t x
  dsimp only at h
  have ht := coneSpecialization_restrictionPair hX t
  have he : ((sectionPairFunctor g hX hX).map t).hom.app (op Z₂) (dmEtaleDiagPair hX Z₂) = u := by
    refine ht.trans ?_
    let b := Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
      (eqToIso (schemeStackMap_def sq.h)) W.toSource
    let a := Bicategory.rightUnitor (B := SchPseudofunctor.{0})
      (a := (schemeStack W'.U).toSchPseudofunctor) (b := X.toSchPseudofunctor) W'.toSource
    have e : (a.symm ≪≫ sq.c₁ ≪≫ b).symm ≪≫ a.symm = b.symm ≪≫ sq.c₁.symm := by
      apply Iso.ext
      simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
        Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact congrArg (fun v => (⟨AlgSpace.ofScheme.map sq.h, v⟩ :
      (sectionPairPresheaf g Z₁ hX hX).obj (op Z₂))) e
  erw [he] at h
  erw [← h]
  exact sheafMod_hom_apply (a₀.inv_hom_id_app M) (op Z₂) (M.val.map t.op x)

end HodgeAtoms.Stack
