module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_slice_abelian_quotient_algebraic.sections_package
public import HodgeAtoms.Nodes.«def».stack_layer.pseudofunctor_shrink_homs
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.vector_bundle_translation_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.big_flat_quotient_total_equivalence_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.site_instances
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childT_translationQuotient.section_comparison

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- For a morphism of finite locally free sheaves on a scheme, the abelian quotient stack of
its map of section sheaves, with shrunk morphism sets, is compared with the quotient stack of
the total spaces by translation, by an equivalence over each scheme. -/
theorem csa_shrink_quotientSlice (W : Scheme.{0}) (G₀ G₁ : QuasicoherentSheaf W)
    (hG₀ : Scheme.Modules.isFiniteLocallyFree W G₀.obj)
    (hG₁ : Scheme.Modules.isFiniteLocallyFree W G₁.obj) (d : G₀ ⟶ G₁)
    [∀ U : LocallyDiscrete (Over W)ᵒᵖ, LocallySmall.{0}
      ((abelianQuotientStack (Scheme.fppfTopology.over W) (csaSec W G₀) (csaSec W G₁)
        (csaSecMap W d)).obj U)] :
    let δ : (⟨G₀.obj, hG₀⟩ : FiniteLocallyFreeSheaf W) ⟶ ⟨G₁.obj, hG₁⟩ :=
      ObjectProperty.homMk d.hom
    letI : GrpObj (vectorBundleTranslationAction δ).1.X := (vectorBundleTranslationAction δ).1.grp
    letI : ModObj (vectorBundleTranslationAction δ).1.X (vectorBundleTranslationAction δ).2.X :=
      (vectorBundleTranslationAction δ).2.mod
    ∃ β : Pseudofunctor.shrinkHoms.{0} (abelianQuotientStack (Scheme.fppfTopology.over W)
          (csaSec W G₀) (csaSec W G₁) (csaSecMap W d)) ⟶
        (𝟭 (Over W)).op.toPseudofunctor.comp
          (quotientSlice (vectorBundleTranslationAction δ).1.X
            (vectorBundleTranslationAction δ).2.X),
      ∀ t : Over W, (β.app ⟨op t⟩).toFunctor.IsEquivalence := by
  intro δ
  obtain ⟨e₀, he₀⟩ :=
    exists_bigPresheaf_iso_pullbackSectionsPresheaf (⟨G₀.obj, hG₀⟩ : FiniteLocallyFreeSheaf W)
  obtain ⟨e₁, he₁⟩ :=
    exists_bigPresheaf_iso_pullbackSectionsPresheaf (⟨G₁.obj, hG₁⟩ : FiniteLocallyFreeSheaf W)
  obtain ⟨β, hβ, -⟩ := bigFlat_exists_torsorPackage _ _ δ e₀ he₀ e₁ he₁
  exact ⟨β, hβ⟩

end HodgeAtoms.Stack
