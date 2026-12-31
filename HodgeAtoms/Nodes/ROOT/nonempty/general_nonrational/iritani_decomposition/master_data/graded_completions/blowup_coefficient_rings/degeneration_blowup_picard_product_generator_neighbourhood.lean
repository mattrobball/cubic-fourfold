module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.PicardDescent
import StacksFrontier.AlgebraicGeometry.Morphisms.DescentLocus.Chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.degeneration_blowup_picard_product_local_descent

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace HodgeAtoms.BlowupCoefficientRings

/-- For an invertible Stacks module on `projectiveSpaceOver 1 X` whose pullback to the generic
fibre of `X` is trivial, every point `x` has an open neighbourhood `W` over whose preimage the
module admits a generating section. -/
@[blueprint "degeneration_blowup_picard_product_generator_neighbourhood"]
theorem degenerationBlowupPicardProductGeneratorNeighbourhood
    {K : Type u} [Field K] {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
    (q : X ⟶ Spec (CommRingCat.of K)) [Smooth q]
    (L : (Stacks.AlgebraicGeometry.projectiveSpaceOver 1 X).Modules)
    (hL : Stacks.SheafOfModules.IsInvertible (Stacks.AlgebraicGeometry.projectiveSpaceOver 1 X).presheaf
      (Stacks.AlgebraicGeometry.Scheme.ringCatIsSheaf (Stacks.AlgebraicGeometry.projectiveSpaceOver 1 X)) L)
    (hgen : Stacks.SheafOfModules.pullbackPicardHom
      (Stacks.AlgebraicGeometry.projectiveSpaceOverMap 1 (X.fromSpecStalk (genericPoint ↥X)))
      ((Stacks.AlgebraicGeometry.Scheme.picardClass (Stacks.AlgebraicGeometry.projectiveSpaceOver 1 X)) L hL) = 0)
    (x : X) :
    ∃ W : X.Opens, x ∈ W ∧
      Nonempty (Stacks.SheafOfModules.GeneratorSections
        (Stacks.AlgebraicGeometry.projectiveSpaceOver 1 X).toRingedSpace L
        (((Stacks.AlgebraicGeometry.projectiveSpaceOver 1 X) ↘ X) ⁻¹ᵁ W)) := by
  have hstalk : Stacks.SheafOfModules.pullbackPicardHom
        (Stacks.PicardUFD.projectiveSpaceStalkMap 1 x)
        ((Stacks.AlgebraicGeometry.Scheme.picardClass (Stacks.AlgebraicGeometry.projectiveSpaceOver 1 X)) L hL) = 0 :=
    (degenerationBlowupPicardProductLocalDescent q L hL hgen x).1
  obtain ⟨_, ⟨U, hU0, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ (⊤ : X.Opens) from trivial)
      (⊤ : X.Opens).is_open'
  haveI hU : IsAffineOpen U := hU0
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  haveI : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU0⟩
  set p0 := hU.primeIdealOf ⟨x, hxU⟩ with hp0
  set p : Ideal Γ(X, U) := p0.asIdeal with hp
  haveI : p.IsPrime := p0.isPrime
  -- The pullback of `L` to the fibre over `p` is trivial.
  have hpt : (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) p.ResidueField)) ≫ hU.fromSpec)
      (IsLocalRing.closedPoint (CommRingCat.of p.ResidueField)) = x := by
    show hU.fromSpec (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) p.ResidueField))
      (IsLocalRing.closedPoint (CommRingCat.of p.ResidueField))) = x
    have h2 : Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) p.ResidueField))
        (IsLocalRing.closedPoint (CommRingCat.of p.ResidueField)) = p0 := by
      apply PrimeSpectrum.ext
      rw [Stacks.AlgebraicGeometry.DescentLocus.specMap_closedPoint_asIdeal,
        Ideal.ker_algebraMap_residueField]
    rw [h2]
    exact hU.fromSpec_primeIdealOf ⟨x, hxU⟩
  obtain ⟨φ, hφ, hφo, hpb⟩ : ∃ φ : Stacks.AlgebraicGeometry.projectiveSpaceOver 1 (Spec Γ(X, U)) ⟶
        Stacks.AlgebraicGeometry.projectiveSpaceOver 1 X,
      φ = Stacks.AlgebraicGeometry.projectiveSpaceOverMap 1 hU.fromSpec ∧ IsOpenImmersion φ ∧
      IsPullback φ (Stacks.AlgebraicGeometry.projectiveSpaceOver 1 (Spec Γ(X, U)) ↘ Spec Γ(X, U))
        (Stacks.AlgebraicGeometry.projectiveSpaceOver 1 X ↘ X) hU.fromSpec :=
    ⟨Stacks.AlgebraicGeometry.projectiveSpaceOverMap 1 hU.fromSpec, rfl,
      MorphismProperty.of_isPullback (P := @IsOpenImmersion)
        (Stacks.AlgebraicGeometry.isPullback_projectiveSpaceOverMap 1 hU.fromSpec).flip inferInstance,
      Stacks.AlgebraicGeometry.isPullback_projectiveSpaceOverMap 1 hU.fromSpec⟩
  haveI : IsOpenImmersion φ := hφo
  have h1 : Stacks.SheafOfModules.pullbackPicardClass
      (Stacks.AlgebraicGeometry.projectiveSpaceOverMap 1 (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) p.ResidueField))) ≫
        φ) L hL = 0 := by
    rw [hφ, Stacks.AlgebraicGeometry.projectiveSpaceOverMap_comp]
    refine (Stacks.SheafOfModules.pullbackPicardHom_picardClass _ L hL).symm.trans ?_
    have hinner : Stacks.SheafOfModules.pullbackPicardHom
          (Stacks.PicardUFD.projectiveSpaceStalkMap 1
            ((Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) p.ResidueField)) ≫ hU.fromSpec)
              (IsLocalRing.closedPoint (CommRingCat.of p.ResidueField))))
          ((Stacks.AlgebraicGeometry.Scheme.picardClass (Stacks.AlgebraicGeometry.projectiveSpaceOver 1 X)) L hL) = 0 := by
      rw [hpt]
      exact hstalk
    rw [Stacks.PicardUFD.pullbackPicardHom_projectiveSpaceOverMap_eq_comp_stalk 1
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) p.ResidueField)) ≫ hU.fromSpec)
      ((Stacks.AlgebraicGeometry.Scheme.picardClass (Stacks.AlgebraicGeometry.projectiveSpaceOver 1 X)) L hL), hinner, map_zero]
  have hLchart := Stacks.RingedSpace.modulePullback_isInvertible
    φ.toLRSHom.toShHom L
  have htriv : Nonempty ((Scheme.Modules.pullback
        (Stacks.AlgebraicGeometry.projectiveSpaceOverMap 1 (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) p.ResidueField))))).obj
        ((Stacks.RingedSpaceModuleAdjunction.modulePullback φ.toLRSHom.toShHom).obj L) ≅
      SheafOfModules.unit (Stacks.AlgebraicGeometry.projectiveSpaceOver 1 (Spec (CommRingCat.of p.ResidueField))).ringCatSheaf) :=
    (Stacks.SheafOfModules.pullbackPicardClass_eq_zero_iff _ _ hLchart).mp
      ((Stacks.SheafOfModules.pullbackPicardClass_comp _ φ L hL hLchart).symm.trans h1)
  obtain ⟨g, hg, ⟨gen⟩⟩ := Stacks.ProjectiveBundle.exists_generatorSections_preimage_basicOpen
    (A := Γ(X, U))
    (Xp := Stacks.AlgebraicGeometry.projectiveSpaceOver 1 (Spec (CommRingCat.of p.ResidueField)))
    (fp := Stacks.AlgebraicGeometry.projectiveSpaceOver 1 (Spec (CommRingCat.of p.ResidueField)) ↘
      Spec (CommRingCat.of p.ResidueField))
    (gp := Stacks.AlgebraicGeometry.projectiveSpaceOverMap 1
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) p.ResidueField))))
    (Stacks.AlgebraicGeometry.projectiveSpaceOver 1 (Spec Γ(X, U)) ↘ Spec Γ(X, U))
    ((Stacks.RingedSpaceModuleAdjunction.modulePullback φ.toLRSHom.toShHom).obj L)
    (Stacks.RingedSpace.modulePullback_isInvertible _ L)
    p
    (Stacks.AlgebraicGeometry.isPullback_projectiveSpaceOverMap 1
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) p.ResidueField))))
    htriv
    (fun i hi => Stacks.ProjectiveBundle.subsingleton_rightDerived_unit_projectiveSpaceOver
      1 _ i hi)
    (Stacks.ProjectiveBundle.isField_globalSections_projectiveSpaceOver p.ResidueField 1)
  refine ⟨hU.fromSpec ''ᵁ PrimeSpectrum.basicOpen g, ?_, ⟨?_⟩⟩
  · exact ⟨p0, (PrimeSpectrum.mem_basicOpen _ _).mpr hg, hU.fromSpec_primeIdealOf ⟨x, hxU⟩⟩
  · exact Stacks.ProjectiveBundle.generatorSectionsPreimageImage
      hpb L (PrimeSpectrum.basicOpen g) gen

end HodgeAtoms.BlowupCoefficientRings
