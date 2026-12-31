module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
import Oka.Algebra.Category.ModuleCat.Sheaf.Generators
import TauCeti.AlgebraicGeometry.Modules.FiniteType
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.relative_serre_generation_on_projective_morphism.relative_generation_by_sections.relative_serre_finite_base_cover_uniformization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.relative_serre_generation_on_projective_morphism.relative_generation_by_sections.relative_serre_evaluation_epi_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.ample_section_basis_criterion
import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.Topology.Sheaves.Flasque
import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import TauCeti.Topology.Sheaves.Cohomology.Instances

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms

/-- Relative Serre generation by sections on a projective morphism (Stacks Tag 01Q3):
let `S` be Noetherian, `g : Y ⟶ S` projective, `L` a `g`-ample invertible sheaf
(expressed, as in the project ampleness predicate, by `HasAffineSectionBasis` on the
restriction of `L` to the preimage of every affine open of `S`), and `E` a finite-type
quasi-coherent `𝒪_Y`-module. Then some tensor power `E ⊗ L^n` is relatively globally
generated: the counit (evaluation) morphism `g^* g_* (E ⊗ K) ⟶ E ⊗ K` is an
epimorphism for every invertible `K` whose line-bundle class is `[L]^n`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.relative_serre_generation_on_projective_morphism.relative_generation_by_sections"]
theorem relative_generation_by_sections
    (S Y : Scheme.{u}) (g : Y ⟶ S) [IsNoetherian S]
    [AlgebraicGeometry.IsGrothendieckProjective g]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y)
    (hL : ∀ U : S.Opens, AlgebraicGeometry.IsAffineOpen U →
      HodgeAtoms.HasAffineSectionBasis (g ⁻¹ᵁ U).toScheme
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
          (Scheme.Opens.ι (g ⁻¹ᵁ U))).obj L))
    (E : Y.Modules) [E.IsQuasicoherent] [E.IsFiniteType] :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ K : TauCeti.AlgebraicGeometry.InvertibleSheaf Y,
        TauCeti.AlgebraicGeometry.LineBundleClass.mk K =
          (TauCeti.AlgebraicGeometry.LineBundleClass.mk L) ^ n →
        Epi ((Scheme.Modules.pullbackPushforwardAdjunction g).counit.app
          (show Y.Modules from
            TauCeti.SheafOfModules.tensorProduct Y.sheaf E K.obj)) := by
  obtain ⟨r, U, hU, hAffine, N, hN⟩ :=
    relativeSerreFiniteBaseCoverUniformization S Y g L hL E
  refine ⟨N, ?_⟩
  intro n hn K hK
  let F : Y.Modules := TauCeti.SheafOfModules.tensorProduct Y.sheaf E K.obj
  letI : K.obj.IsQuasicoherent :=
    TauCeti.AlgebraicGeometry.InvertibleSheaf.isQuasicoherent_obj K
  letI : K.obj.IsFiniteType :=
    TauCeti.AlgebraicGeometry.InvertibleSheaf.isFiniteType_obj K
  have hTensorQc : (CategoryTheory.MonoidalCategoryStruct.tensorObj E K.obj).IsQuasicoherent := by
    infer_instance
  have hTensorFt : (CategoryTheory.MonoidalCategoryStruct.tensorObj E K.obj).IsFiniteType := by
    infer_instance
  let e : F ≅ CategoryTheory.MonoidalCategoryStruct.tensorObj E K.obj :=
    TauCeti.SheafOfModules.tensorProductIso Y.sheaf E K.obj ≪≫
      (E.tensorUnderlyingIso K.obj).symm
  have hFqc : F.IsQuasicoherent := by
    apply (SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso
      e.symm
    exact hTensorQc
  have hFft : F.IsFiniteType := by
    exact (SheafOfModules.isFiniteType Y.ringCatSheaf).prop_of_iso e.symm hTensorFt
  letI := hFqc
  letI := hFft
  apply relativeSerreEvaluationEpiDescent S Y g
    F r U hU hAffine
  intro i
  exact hN n hn K hK i

end HodgeAtoms
