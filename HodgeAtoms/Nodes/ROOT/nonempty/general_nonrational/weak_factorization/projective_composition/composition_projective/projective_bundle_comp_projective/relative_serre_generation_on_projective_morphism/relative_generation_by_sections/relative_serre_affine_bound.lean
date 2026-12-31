module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.ample_section_basis_criterion
public import TauCeti.Topology.Sheaves.Cohomology.Instances
import TauCeti.AlgebraicGeometry.LineBundle.Power
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.GeneratingSections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.relative_serre_generation_on_projective_morphism.relative_generation_by_sections.relative_serre_affine_preimage_compact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.relative_serre_generation_on_projective_morphism.relative_generation_by_sections.relative_serre_affine_canonical_bound

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory

universe u

namespace HodgeAtoms

/-- Affine-relative Serre generation on a projective morphism (Stacks Tag 01Q3).
For every affine open `U` of a Noetherian base, all sufficiently high powers of the
restriction of `L` admit finite-type global generating sections after tensoring `E`
with every invertible sheaf in the corresponding line-bundle class. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.relative_serre_generation_on_projective_morphism.relative_generation_by_sections.relative_serre_affine_bound"]
theorem relativeSerreAffineBound
    (S Y : Scheme.{u}) (g : Y ⟶ S) [IsNoetherian S]
    [AlgebraicGeometry.IsGrothendieckProjective g]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y)
    (hL : ∀ U : S.Opens, AlgebraicGeometry.IsAffineOpen U →
      HodgeAtoms.HasAffineSectionBasis (g ⁻¹ᵁ U).toScheme
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
          (Scheme.Opens.ι (g ⁻¹ᵁ U))).obj L))
    (E : Y.Modules) [E.IsQuasicoherent] [E.IsFiniteType] :
    ∀ U : S.Opens, AlgebraicGeometry.IsAffineOpen U →
      ∃ n_U : ℕ, ∀ n : ℕ, n_U ≤ n →
        ∀ K_U : TauCeti.AlgebraicGeometry.InvertibleSheaf (g ⁻¹ᵁ U).toScheme,
          TauCeti.AlgebraicGeometry.LineBundleClass.mk K_U =
            (TauCeti.AlgebraicGeometry.LineBundleClass.mk
              ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
                (Scheme.Opens.ι (g ⁻¹ᵁ U))).obj L)) ^ n →
          ∃ G : ((TauCeti.SheafOfModules.tensorProduct
              (g ⁻¹ᵁ U).toScheme.sheaf
              ((Scheme.Modules.restrictFunctor
                (Scheme.Opens.ι (g ⁻¹ᵁ U))).obj E) K_U.obj).GeneratingSections),
          G.IsFiniteType := by
  classical
  intro U hU
  let X := (g ⁻¹ᵁ U).toScheme
  let j := Scheme.Opens.ι (g ⁻¹ᵁ U)
  let L_U := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
    j).obj L
  let E_U := (Scheme.Modules.pullback j).obj E
  have hL_U := hL U hU
  letI : CompactSpace X :=
    HodgeAtoms.relativeSerreAffinePreimageCompact S Y g U hU
  obtain ⟨n_U, hGeneration⟩ :=
    HodgeAtoms.relativeSerreAffineCanonicalBound X L_U hL_U E_U
  refine ⟨n_U, fun n hn K_U hK => ?_⟩
  obtain ⟨G, hG⟩ := hGeneration n hn
  have hClass :
      TauCeti.AlgebraicGeometry.LineBundleClass.mk K_U =
        TauCeti.AlgebraicGeometry.LineBundleClass.mk (TauCeti.tensorPow L_U n) := by
    calc
      TauCeti.AlgebraicGeometry.LineBundleClass.mk K_U =
          (TauCeti.AlgebraicGeometry.LineBundleClass.mk L_U) ^ n := hK
      _ = TauCeti.AlgebraicGeometry.LineBundleClass.mk (TauCeti.tensorPow L_U n) := by
        rw [TauCeti.AlgebraicGeometry.LineBundleClass.mk_tensorPow]
  obtain ⟨eK⟩ :=
    TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff.mp hClass
  let eE : (Scheme.Modules.restrictFunctor j).obj E ≅ E_U :=
    (Scheme.Modules.restrictFunctorIsoPullback j).app E
  let eCanonical :
      TauCeti.SheafOfModules.tensorProduct X.sheaf E_U (TauCeti.tensorPow L_U n).obj ≅
        CategoryTheory.MonoidalCategoryStruct.tensorObj E_U (TauCeti.tensorPow L_U n).obj :=
    (TauCeti.SheafOfModules.tensorProductIso X.sheaf E_U (TauCeti.tensorPow L_U n).obj) ≪≫
      (E_U.tensorUnderlyingIso (TauCeti.tensorPow L_U n).obj).symm
  let eRepresentative :
      TauCeti.SheafOfModules.tensorProduct X.sheaf
        ((Scheme.Modules.restrictFunctor j).obj E) K_U.obj ≅
        CategoryTheory.MonoidalCategoryStruct.tensorObj
          ((Scheme.Modules.restrictFunctor j).obj E) K_U.obj :=
    (TauCeti.SheafOfModules.tensorProductIso X.sheaf
      ((Scheme.Modules.restrictFunctor j).obj E) K_U.obj) ≪≫
      (((Scheme.Modules.restrictFunctor j).obj E).tensorUnderlyingIso K_U.obj).symm
  let e :
      TauCeti.SheafOfModules.tensorProduct X.sheaf E_U (TauCeti.tensorPow L_U n).obj ≅
        TauCeti.SheafOfModules.tensorProduct X.sheaf
          ((Scheme.Modules.restrictFunctor j).obj E) K_U.obj :=
    eCanonical ≪≫
      CategoryTheory.MonoidalCategory.tensorIso eE.symm eK.symm ≪≫
      eRepresentative.symm
  let G' := SheafOfModules.GeneratingSections.equivOfIso e G
  have hG' : G'.IsFiniteType := by
    letI : G.IsFiniteType := hG
    exact SheafOfModules.GeneratingSections.isFiniteType_equivOfIso e G
  exact ⟨G', hG'⟩

end HodgeAtoms
