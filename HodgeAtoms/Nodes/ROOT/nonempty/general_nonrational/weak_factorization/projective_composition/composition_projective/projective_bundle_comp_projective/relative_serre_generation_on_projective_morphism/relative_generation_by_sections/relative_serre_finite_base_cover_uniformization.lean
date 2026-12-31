module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.ample_section_basis_criterion
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.Topology.Sheaves.Cohomology.Instances
import TauCeti.AlgebraicGeometry.Modules.Restriction.Tensor
import TauCeti.Algebra.Category.ModuleCat.Sheaf.GeneratingSections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.relative_serre_generation_on_projective_morphism.relative_generation_by_sections.relative_serre_affine_bound

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms

/-- A single finite affine cover and one bound work simultaneously for relative
Serre generation on all members of the cover. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.relative_serre_generation_on_projective_morphism.relative_generation_by_sections.relative_serre_finite_base_cover_uniformization"]
theorem relativeSerreFiniteBaseCoverUniformization
    (S Y : Scheme.{u}) (g : Y ⟶ S) [IsNoetherian S]
    [AlgebraicGeometry.IsGrothendieckProjective g]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y)
    (hL : ∀ U : S.Opens, AlgebraicGeometry.IsAffineOpen U →
      HodgeAtoms.HasAffineSectionBasis (g ⁻¹ᵁ U).toScheme
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
          (Scheme.Opens.ι (g ⁻¹ᵁ U))).obj L))
    (E : Y.Modules) [E.IsQuasicoherent] [E.IsFiniteType] :
    ∃ (r : ℕ) (U : Fin r → S.Opens),
      TopologicalSpace.IsOpenCover U ∧
      (∀ i : Fin r, AlgebraicGeometry.IsAffineOpen (U i)) ∧
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ K : TauCeti.AlgebraicGeometry.InvertibleSheaf Y,
          TauCeti.AlgebraicGeometry.LineBundleClass.mk K =
            (TauCeti.AlgebraicGeometry.LineBundleClass.mk L) ^ n →
          ∀ i : Fin r,
            ∃ G : ((Scheme.Modules.restrictFunctor
                (Scheme.Opens.ι (g ⁻¹ᵁ U i))).obj
              (show Y.Modules from
                TauCeti.SheafOfModules.tensorProduct Y.sheaf E K.obj)).GeneratingSections,
              G.IsFiniteType := by
  classical
  have hCover :
      ∃ (r : ℕ) (U : Fin r → S.Opens),
        TopologicalSpace.IsOpenCover U ∧
        ∀ i : Fin r, AlgebraicGeometry.IsAffineOpen (U i) := by
    letI : CompactSpace S := AlgebraicGeometry.IsNoetherian.toCompactSpace
    let C := S.affineCover.finiteSubcover
    letI : Fintype C.I₀ := inferInstance
    let e := (Fintype.equivFin C.I₀).symm
    refine ⟨Fintype.card C.I₀, fun i => (C.f (e i)).opensRange, ?_, ?_⟩
    · apply TopologicalSpace.IsOpenCover.mk
      calc
        (⨆ i : Fin (Fintype.card C.I₀), (C.f (e i)).opensRange) =
            ⨆ i : C.I₀, (C.f i).opensRange :=
          Equiv.iSup_congr e (fun _ => rfl)
        _ = ⊤ := C.iSup_opensRange
    · intro i
      exact AlgebraicGeometry.isAffineOpen_opensRange (C.f (e i))
  obtain ⟨r, U, hU, hAffine⟩ := hCover
  have hUniform :
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ K : TauCeti.AlgebraicGeometry.InvertibleSheaf Y,
          TauCeti.AlgebraicGeometry.LineBundleClass.mk K =
            (TauCeti.AlgebraicGeometry.LineBundleClass.mk L) ^ n →
          ∀ i : Fin r,
            ∃ G : ((Scheme.Modules.restrictFunctor
                (Scheme.Opens.ι (g ⁻¹ᵁ U i))).obj
              (show Y.Modules from
                TauCeti.SheafOfModules.tensorProduct Y.sheaf E K.obj)).GeneratingSections,
              G.IsFiniteType := by
    let b : Fin r → ℕ := fun i => Classical.choose
      (HodgeAtoms.relativeSerreAffineBound S Y g L hL E (U i) (hAffine i))
    have hb (i : Fin r) := Classical.choose_spec
      (HodgeAtoms.relativeSerreAffineBound S Y g L hL E (U i) (hAffine i))
    refine ⟨Finset.univ.sup b, ?_⟩
    intro n hn K hK i
    have hbi : b i ≤ Finset.univ.sup b := Finset.le_sup (Finset.mem_univ i)
    let j : (g ⁻¹ᵁ U i).toScheme ⟶ Y := Scheme.Opens.ι (g ⁻¹ᵁ U i)
    let Ki : TauCeti.AlgebraicGeometry.InvertibleSheaf (g ⁻¹ᵁ U i).toScheme :=
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback j).obj K
    have hKi :
        TauCeti.AlgebraicGeometry.LineBundleClass.mk Ki =
          (TauCeti.AlgebraicGeometry.LineBundleClass.mk
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback j).obj L)) ^ n := by
      simpa only [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
        TauCeti.AlgebraicGeometry.LineBundleClass.pullback_pow] using
        congrArg (TauCeti.AlgebraicGeometry.LineBundleClass.pullback j) hK
    obtain ⟨G, hG⟩ := hb i n (le_trans hbi hn) Ki hKi
    let eK : (Scheme.Modules.restrictFunctor j).obj K.obj ≅
        (Scheme.Modules.pullback j).obj K.obj :=
      (Scheme.Modules.restrictFunctorIsoPullback j).app K.obj
    let eLocal : TauCeti.SheafOfModules.tensorProduct (g ⁻¹ᵁ U i).toScheme.sheaf
          ((Scheme.Modules.restrictFunctor j).obj E) Ki.obj ≅
        CategoryTheory.MonoidalCategoryStruct.tensorObj
          ((Scheme.Modules.restrictFunctor j).obj E) Ki.obj :=
      (TauCeti.SheafOfModules.tensorProductIso (g ⁻¹ᵁ U i).toScheme.sheaf
        ((Scheme.Modules.restrictFunctor j).obj E) Ki.obj) ≪≫
        (((Scheme.Modules.restrictFunctor j).obj E).tensorUnderlyingIso Ki.obj).symm
    let eGlobal : CategoryTheory.MonoidalCategoryStruct.tensorObj E K.obj ≅
        TauCeti.SheafOfModules.tensorProduct Y.sheaf E K.obj :=
      (E.tensorUnderlyingIso K.obj) ≪≫
        (TauCeti.SheafOfModules.tensorProductIso Y.sheaf E K.obj).symm
    have hμ : IsIso (Functor.LaxMonoidal.μ (Scheme.Modules.restrictFunctor j) E K.obj) := by
      letI : AlgebraicGeometry.IsOpenImmersion j := by
        dsimp [j]
        infer_instance
      exact Scheme.Modules.isIso_restrictFunctor_μ j E K.obj
    letI : IsIso (Functor.LaxMonoidal.μ (Scheme.Modules.restrictFunctor j) E K.obj) := hμ
    let e : TauCeti.SheafOfModules.tensorProduct (g ⁻¹ᵁ U i).toScheme.sheaf
          ((Scheme.Modules.restrictFunctor j).obj E) Ki.obj ≅
        (Scheme.Modules.restrictFunctor j).obj
          (TauCeti.SheafOfModules.tensorProduct Y.sheaf E K.obj) :=
      eLocal ≪≫ CategoryTheory.MonoidalCategory.tensorIso (Iso.refl _) eK.symm ≪≫
        @CategoryTheory.asIso _ _ _ _
          (Functor.LaxMonoidal.μ (Scheme.Modules.restrictFunctor j) E K.obj) hμ ≪≫
        (Scheme.Modules.restrictFunctor j).mapIso eGlobal
    let G' := SheafOfModules.GeneratingSections.equivOfIso e G
    have hG' : G'.IsFiniteType := by
      letI : G.IsFiniteType := hG
      exact SheafOfModules.GeneratingSections.isFiniteType_equivOfIso e G
    exact ⟨G', hG'⟩
  exact ⟨r, U, hU, hAffine, hUniform⟩

end HodgeAtoms
