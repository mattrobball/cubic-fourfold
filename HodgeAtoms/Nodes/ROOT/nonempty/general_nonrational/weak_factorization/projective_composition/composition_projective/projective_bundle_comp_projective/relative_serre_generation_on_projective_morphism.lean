module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.relative_serre_generation_on_projective_morphism.relative_generation_by_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.relative_serre_generation_on_projective_morphism.projective_direct_image_finite_type
import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Presentation
public import Oka.Geometry.RingedSpace.LocallyRingedSpace.Modules
import TauCeti.AlgebraicGeometry.Modules.FiniteType
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.ample_section_basis_criterion
public import Hironaka.Scheme.ProjectiveBundle.Defs
import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.Topology.Sheaves.Flasque
import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Localization
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms

/-- Relative Serre generation for a projective morphism (Stacks Project, Tag 087S). -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.relative_serre_generation_on_projective_morphism"]
theorem relative_serre_generation_on_projective_morphism
    (S Y : Scheme.{u}) (g : Y ⟶ S) [AlgebraicGeometry.IsNoetherian S]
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
        ∃ F : S.Modules, F.IsQuasicoherent ∧ F.IsFiniteType ∧
          ∃ φ : (Scheme.Modules.pullback g).obj F ⟶
            TauCeti.SheafOfModules.tensorProduct Y.sheaf E K.obj, Epi φ := by
  obtain ⟨n₀, hgen⟩ := relative_generation_by_sections S Y g L hL E
  refine ⟨n₀, fun n hn K hK => ?_⟩
  let M : Y.Modules := TauCeti.SheafOfModules.tensorProduct Y.sheaf E K.obj
  let T : Y.Modules := CategoryTheory.MonoidalCategoryStruct.tensorObj E K.obj
  let e : T ≅ M :=
    SheafOfModules.tensorUnderlyingIso E K.obj ≪≫
      (TauCeti.SheafOfModules.tensorProductIso Y.sheaf E K.obj).symm
  haveI : T.IsQuasicoherent := inferInstance
  haveI : T.IsFiniteType := inferInstance
  haveI : M.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso e inferInstance
  haveI : M.IsFiniteType :=
    (SheafOfModules.isFiniteType Y.ringCatSheaf).prop_of_iso e inferInstance
  let F : S.Modules := (Scheme.Modules.pushforward g).obj M
  haveI hFcoh : SheafOfModules.IsCoherent F := projective_direct_image_finite_type S Y g M
  refine ⟨F, SheafOfModules.IsCoherent.isQuasicoherent F,
    SheafOfModules.IsCoherent.isFiniteType F, ?_⟩
  · refine ⟨(Scheme.Modules.pullbackPushforwardAdjunction g).counit.app M, ?_⟩
    simpa [M, F] using hgen n hn K hK

end HodgeAtoms
