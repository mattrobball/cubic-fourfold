module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.families_cover.geometrically_integral_fiber_locus_dvr
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.ReducedFibre.OpenLocus
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.Reduced
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.IrreducibleBaseChange
import StacksFrontier.AlgebraicGeometry.Properties.DiscreteValuation
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.IrreducibleSeparableClosure
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.ReducedFibre.ProperOverDvr
import StacksFrontier.AlgebraicGeometry.Morphisms.EtaleNeighbourhood.AffineApproximationFibre
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.Fibres.GeometricallyReducedOpenLocus
import StacksFrontier.AlgebraicGeometry.Artin.ContractionSituationOfSchemeCompletion

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- The locus of geometrically integral fibres commutes with arbitrary base change. -/
theorem geometricallyIntegral_fiber_set_eq_preimage_of_isPullback
    {X Y X' Y' : Scheme.{u}} (f : X ⟶ Y) (f' : X' ⟶ Y') (i : X' ⟶ X) (g : Y' ⟶ Y)
    (h : IsPullback i f' f g) :
    {y' : Y' | GeometricallyIntegral (f'.fiberToSpecResidueField y')} =
      g ⁻¹' {y : Y | GeometricallyIntegral (f.fiberToSpecResidueField y)} := by
  ext y'
  change GeometricallyIntegral (f'.fiberToSpecResidueField y') ↔
    GeometricallyIntegral (f.fiberToSpecResidueField (g y'))
  let : Algebra (Y.residueField (g y')) (Y'.residueField y') :=
    (g.residueFieldMap y').hom.toAlgebra
  let hp := isPullback_fiberToSpecResidueField_of_isPullback h y'
  have he : IsPullback hp.isoPullback.inv
      (pullback.snd (f.fiberToSpecResidueField (g y')) (Spec.map (g.residueFieldMap y')))
      (f'.fiberToSpecResidueField y') (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨hp.isoPullback_inv_snd.trans (Category.comp_id _).symm⟩
  constructor
  · intro hf
    haveI : GeometricallyIntegral (pullback.snd (f.fiberToSpecResidueField (g y'))
        (Spec.map (g.residueFieldMap y'))) := MorphismProperty.of_isPullback he hf
    haveI : GeometricallyReduced (f.fiberToSpecResidueField (g y')) :=
      (Stacks.AlgebraicGeometry.geometricallyReduced_iff_baseChange_fieldExtension
        (Y.residueField (g y')) (Y'.residueField y')
        (f.fiberToSpecResidueField (g y'))).mpr inferInstance
    haveI : GeometricallyIrreducible (f.fiberToSpecResidueField (g y')) :=
      (Stacks.AlgebraicGeometry.geometricallyIrreducible_iff_baseChange_fieldExtension
        (Y.residueField (g y')) (Y'.residueField y')
        (f.fiberToSpecResidueField (g y'))).mpr inferInstance
    exact GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible _
  · intro hf
    exact MorphismProperty.of_isPullback hp hf

/-- The geometrically integral fibre locus is invariant under an isomorphism of schemes over
the base. -/
theorem fiber_geometricallyIntegral_iff_of_over_iso {Y X X' : Scheme.{u}}
    {f : X ⟶ Y} {f' : X' ⟶ Y} (e : Over.mk f ≅ Over.mk f') (y : Y) :
    GeometricallyIntegral (f.fiberToSpecResidueField y) ↔
      GeometricallyIntegral (f'.fiberToSpecResidueField y) := by
  let e₁ := (Over.pullback (Y.fromSpecResidueField y)).mapIso e
  have eArrow : Arrow.mk (f.fiberToSpecResidueField y) ≅
      Arrow.mk (f'.fiberToSpecResidueField y) := by
    refine Arrow.isoMk ((Over.forget _).mapIso e₁) (Iso.refl _) ?_
    change e₁.hom.left ≫ _ = _
    exact e₁.hom.w
  have : MorphismProperty.RespectsIso (@GeometricallyIntegral : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  exact MorphismProperty.arrow_mk_iso_iff (P := @GeometricallyIntegral) eArrow

/-- The generic fibre of a flat proper family over a discrete valuation ring with integral
total space is integral: the generic point of the total space maps to the generic point of
the base by flatness, and the generic fibre is an open subscheme. -/
theorem isIntegral_fiber_bot_of_isIntegral
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsProper f] [Flat f] [IsIntegral X] :
    IsIntegral (f.fiber (⟨⊥, inferInstance⟩ : Spec (.of R))) := by
  haveI : IrreducibleSpace X := inferInstance
  have hξ : f (genericPoint X) = (⟨⊥, inferInstance⟩ : Spec (.of R)) := by
    rcases base_point_bot_or_top (f (genericPoint X)) with h1 | h2
    · exact h1
    · exfalso
      have hspec : (⟨⊥, inferInstance⟩ : Spec (.of R)) ⤳ f (genericPoint X) := by
        rw [h2]
        change (⊥ : PrimeSpectrum R) ⤳ _
        exact (PrimeSpectrum.le_iff_specializes _ _).mp bot_le
      obtain ⟨z, hz, hfz⟩ := Flat.generalizingMap f hspec
      have hξz : genericPoint X ⤳ z := (genericPoint_spec X).specializes (Set.mem_univ z)
      have hEqz : z = genericPoint X := (hz.antisymm hξz).eq
      have hηne : (⟨⊥, inferInstance⟩ : Spec (.of R)) ≠
          IsLocalRing.closedPoint (CommRingCat.of R) := by
        obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
        intro heq
        have hIdealEq : (⊥ : Ideal R) = IsLocalRing.maximalIdeal R :=
          congrArg (fun z : Spec (.of R) => z.asIdeal) heq
        have hϖmax : ϖ ∈ IsLocalRing.maximalIdeal R := by
          rw [hϖ.maximalIdeal_eq]
          exact Ideal.subset_span (by simp)
        exact hϖ.ne_zero (Ideal.mem_bot.mp (hIdealEq ▸ hϖmax))
      apply hηne
      rw [← hfz, hEqz]
      exact h2
  haveI : Nonempty (f.fiber (⟨⊥, inferInstance⟩ : Spec (.of R))) := by
    have hmem : genericPoint X ∈ Set.range (f.fiberι (⟨⊥, inferInstance⟩ : Spec (.of R))) := by
      rw [Scheme.Hom.range_fiberι f (⟨⊥, inferInstance⟩ : Spec (.of R))]
      exact hξ
    obtain ⟨w, _⟩ := hmem
    exact ⟨w⟩
  haveI : IsOpenImmersion ((Spec (.of R)).fromSpecResidueField
      (⟨⊥, inferInstance⟩ : Spec (.of R))) :=
    Stacks.AlgebraicGeometry.isOpenImmersion_fromSpecResidueField_genericPoint R
  haveI : IsOpenImmersion (f.fiberι (⟨⊥, inferInstance⟩ : Spec (.of R))) :=
    MorphismProperty.pullback_fst f
      ((Spec (.of R)).fromSpecResidueField (⟨⊥, inferInstance⟩ : Spec (.of R))) inferInstance
  exact isIntegral_of_isOpenImmersion (f.fiberι (⟨⊥, inferInstance⟩ : Spec (.of R)))

/-- **The geometrically integral fibre locus of a flat proper morphism of finite presentation
over a locally Noetherian base is stable under generalization.** Reducedness propagates by
openness of the geometrically reduced locus. For irreducibility, test after every finite
separable extension of the residue field at the generic point by Stacks Tag 038I; each test
is realized over a discrete valuation ring, where an integral special fibre forces an
integral generic fibre by `isIntegral_of_isProper_over_dvr_of_isIntegral_specialFiber`. -/
theorem stableUnderGeneralization_geometricallyIntegral_fiber
    {S X : Scheme.{u}} [IsLocallyNoetherian S] (f : X ⟶ S)
    [Flat f] [IsProper f] [LocallyOfFinitePresentation f] [QuasiCompact f] :
    StableUnderGeneralization {s : S | GeometricallyIntegral (f.fiberToSpecResidueField s)} := by
  intro x y hxy hy
  by_cases hEq : x = y
  · simpa [hEq] using hy
  · haveI : GeometricallyIntegral (f.fiberToSpecResidueField x) := hy
    have hred : GeometricallyReduced (f.fiberToSpecResidueField y) := by
      have hfp : Stacks.AlgebraicGeometry.FinitePresentation f :=
        ⟨inferInstance, inferInstance, inferInstance⟩
      have hopen := Stacks.AlgebraicGeometry.isOpen_geometricallyReduced_fiber f hfp
      exact hopen.stableUnderGeneralization hxy
        (show x ∈ {s : S | GeometricallyReduced (f.fiberToSpecResidueField s)} from inferInstance)
    have hirr : GeometricallyIrreducible (f.fiberToSpecResidueField y) := by
      let k := S.residueField y
      let F := f.fiberToSpecResidueField y
      have htfae := Stacks.AlgebraicGeometry.geometricallyIrreducible_tfae_of_isSepClosure
        k (f.fiber y) F (SeparableClosure k)
      have hall : ∀ (L : Type u) [Field L] [Algebra k L] [FiniteDimensional k L]
          [Algebra.IsSeparable k L],
          IrreducibleSpace ↥(pullback F (Spec.map (CommRingCat.ofHom (algebraMap k L)))) := by
        intro L _ _ _ _
        have : Algebra.EssFiniteType k L := inferInstance
        obtain ⟨A, hCA, hDomA, hDvrA, q, hη, hclosed, e, he⟩ :=
          Stacks.AlgebraicGeometry.exists_dvr_morphism_of_specializes_with_residueField_equiv
            S hxy hEq L
        subst y
        let : CommRing A := hCA
        let : IsDomain A := hDomA
        let : IsDiscreteValuationRing A := hDvrA
        let fR := pullback.snd f q
        have hpull : IsPullback (pullback.fst f q) fR f q := .of_hasPullback f q
        have hlocus := geometricallyIntegral_fiber_set_eq_preimage_of_isPullback
          f fR (pullback.fst f q) q hpull
        have hclosedGeom : GeometricallyIntegral
            (fR.fiberToSpecResidueField (IsLocalRing.closedPoint (CommRingCat.of A))) := by
          have hmem : IsLocalRing.closedPoint (CommRingCat.of A) ∈
              {y' | GeometricallyIntegral (fR.fiberToSpecResidueField y')} := by
            rw [hlocus]
            change GeometricallyIntegral
              (f.fiberToSpecResidueField (q (IsLocalRing.closedPoint (CommRingCat.of A))))
            rw [hclosed]
            infer_instance
          exact hmem
        haveI : GeometricallyIntegral
            (fR.fiberToSpecResidueField (IsLocalRing.closedPoint (CommRingCat.of A))) :=
          hclosedGeom
        haveI : ∀ x : ↥(Spec (.of A)), IsLocalRing ((Spec (.of A)).presheaf.stalk x) :=
          fun x => inferInstance
        let x₀ : ↥(Spec (.of A)) := IsLocalRing.closedPoint (CommRingCat.of A)
        letI : Field ↥((Spec (.of A)).residueField x₀) := inferInstance
        haveI : Subsingleton ↥(Spec ((Spec (.of A)).residueField
            x₀)) := by
          refine ⟨fun p₁ p₂ => ?_⟩
          apply PrimeSpectrum.ext
          have hf : ∀ p : ↥(Spec ((Spec (.of A)).residueField
              x₀)), p.asIdeal = ⊥ := by
            intro p
            by_contra hne
            obtain ⟨x, hxI, hx0⟩ : ∃ x ∈ p.asIdeal, x ≠ 0 := by
              by_contra hcon
              apply hne
              ext y
              simp only [Ideal.mem_bot]
              constructor
              · intro hy
                by_contra hy0
                exact hcon ⟨y, hy, hy0⟩
              · intro hy0
                rw [hy0]
                exact Ideal.zero_mem _
            have hunit : IsUnit x := ⟨⟨x, x⁻¹, mul_inv_cancel₀ hx0, inv_mul_cancel₀ hx0⟩, rfl⟩
            exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hxI hunit)
          rw [hf p₁, hf p₂]
        haveI : IsIntegral (Spec ((Spec (.of A)).residueField
            x₀)) := by
          have hbot : (⊥ : Ideal ↥((Spec (.of A)).residueField
              x₀)).IsPrime := by
            refine ⟨fun h => ?_, fun {x y} hxy => ?_⟩
            · have h1 : (1 : ↥((Spec (.of A)).residueField
                  x₀)) ∈
                  (⊥ : Ideal ↥((Spec (.of A)).residueField
                    x₀)) := by
                rw [h]
                trivial
              rw [Ideal.mem_bot] at h1
              exact one_ne_zero h1
            · rw [Ideal.mem_bot] at hxy
              simp only [Ideal.mem_bot]
              exact mul_eq_zero.mp hxy
          haveI : Nonempty ↥(Spec ((Spec (.of A)).residueField
              x₀)) := ⟨⟨⊥, hbot⟩⟩
          have hpre : IsPreirreducible (Set.univ : Set ↥(Spec ((Spec (.of A)).residueField
              x₀))) := by
            intro U V _ _ hU hV
            obtain ⟨a, -, haU⟩ := hU
            obtain ⟨b, -, hbV⟩ := hV
            exact ⟨a, Set.mem_univ a, haU, Subsingleton.elim a b ▸ hbV⟩
          haveI : IrreducibleSpace ↥(Spec ((Spec (.of A)).residueField
              x₀)) :=
            (irreducibleSpace_def _).2 ⟨Set.univ_nonempty, hpre⟩
          haveI : IsReduced (Spec ((Spec (.of A)).residueField
              x₀)) :=
            Stacks.AlgebraicGeometry.FormalSpace.isReduced_spec_residueField
              (Spec (.of A)) x₀
          exact isIntegral_of_irreducibleSpace_of_isReduced _
        haveI : IsIntegral (fR.fiber (IsLocalRing.closedPoint (CommRingCat.of A))) :=
          GeometricallyIntegral.isIntegral_of_subsingleton
            (fR.fiberToSpecResidueField (IsLocalRing.closedPoint (CommRingCat.of A)))
        haveI : IsIntegral (Limits.pullback f q) :=
          isIntegral_of_isProper_over_dvr_of_isIntegral_specialFiber fR
        haveI : IsIntegral (fR.fiber (genericPoint (Spec (.of A)))) := by
          rw [AlgebraicGeometry.genericPoint_eq_bot_of_affine]
          exact isIntegral_fiber_bot_of_isIntegral fR
        let κ := (Spec (.of A)).residueField (genericPoint (Spec (.of A)))
        let ρ : k ⟶ κ := q.residueFieldMap (genericPoint (Spec (.of A)))
        let gρ : Spec (.of κ) ⟶ Spec (.of k) := Spec.map ρ
        let gL : Spec (.of L) ⟶ Spec (.of k) :=
          Spec.map (CommRingCat.ofHom (algebraMap k L))
        let ie : Spec (.of L) ⟶ Spec (.of κ) :=
          Spec.map e.toCommRingCatIso.hom
        have : IsIso ie := by dsimp [ie]; infer_instance
        have hfield : (CommRingCat.ofHom (algebraMap k L)) = ρ ≫ e.toCommRingCatIso.hom := by
          apply CommRingCat.hom_ext
          ext a
          simpa [k, ρ] using (he a).symm
        have hbase : gL = ie ≫ gρ := by
          change Spec.map (CommRingCat.ofHom (algebraMap k L)) =
            Spec.map e.toCommRingCatIso.hom ≫ Spec.map ρ
          rw [← Spec.map_comp]
          simpa [k, ρ] using congrArg Spec.map hfield
        have hpullGeneric := isPullback_fiberToSpecResidueField_of_isPullback hpull
          (genericPoint (Spec (.of A)))
        have hgenericIso : fR.fiber (genericPoint (Spec (.of A))) ≅ Limits.pullback F gρ :=
          hpullGeneric.isoPullback
        haveI : IsIntegral (Limits.pullback F gρ) := isIntegral_of_iso hgenericIso
        let m : Limits.pullback F gL ⟶ Limits.pullback F gρ :=
          pullback.map F gL F gρ (𝟙 _) ie (𝟙 _) (by simp) (by
            simpa [gL, gρ] using hbase)
        have : IsIso m := by dsimp [m]; infer_instance
        haveI : IsIntegral (Limits.pullback F gL) := isIntegral_of_iso (asIso m).symm
        haveI : IrreducibleSpace ↥(Limits.pullback F gL) := inferInstance
        exact inferInstanceAs (IrreducibleSpace ↥(Limits.pullback F gL))
      exact (htfae.out 1 2).mpr hall
    haveI : GeometricallyReduced (f.fiberToSpecResidueField y) := hred
    haveI : GeometricallyIrreducible (f.fiberToSpecResidueField y) := hirr
    exact GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible _

/-- **The geometrically integral fibres of a flat proper morphism of finite presentation over
a locally Noetherian base form an open locus.** The locus is locally constructible, both
geometrically reduced and geometrically irreducible fibres being locally constructible, and
it is stable under generalization. -/
theorem isOpen_geometricallyIntegral_fiber_of_isLocallyNoetherian
    {S X : Scheme.{u}} [IsLocallyNoetherian S] (f : X ⟶ S)
    [Flat f] [IsProper f] [LocallyOfFinitePresentation f] [QuasiCompact f] :
    IsOpen {s : S | GeometricallyIntegral (f.fiberToSpecResidueField s)} := by
  have hfp : Stacks.AlgebraicGeometry.FinitePresentation f :=
    ⟨inferInstance, inferInstance, inferInstance⟩
  have heq : {s : S | GeometricallyIntegral (f.fiberToSpecResidueField s)} =
      {s : S | GeometricallyReduced (f.fiberToSpecResidueField s)} ∩
        {s : S | GeometricallyIrreducible (f.fiberToSpecResidueField s)} := by
    ext s
    constructor
    · intro h
      haveI : GeometricallyIntegral (f.fiberToSpecResidueField s) := h
      exact ⟨inferInstance, inferInstance⟩
    · rintro ⟨hred, hirr⟩
      haveI : GeometricallyReduced (f.fiberToSpecResidueField s) := hred
      haveI : GeometricallyIrreducible (f.fiberToSpecResidueField s) := hirr
      exact GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible _
  refine Stacks.AlgebraicGeometry.isOpen_of_isLocallyConstructible_of_stableUnderGeneralization
    ?_ (stableUnderGeneralization_geometricallyIntegral_fiber f)
  rw [heq]
  exact Topology.IsLocallyConstructible.inter
    (Stacks.AlgebraicGeometry.isLocallyConstructible_geometricallyReduced_fiber f)
    (Stacks.AlgebraicGeometry.isLocallyConstructible_geometricallyIrreducible_fiber f hfp)

end HodgeAtoms
