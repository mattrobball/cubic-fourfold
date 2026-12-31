module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.etale_chart_identity_pair
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.section_pair_functor.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality.api
public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u
attribute [local instance] CategoryTheory.uliftCategory
attribute [local instance] CategoryTheory.Pseudofunctor.StrongTrans.instBicategory
set_option backward.isDefEq.respectTransparency true

/-- Over the identity tests, a map of spaces has a section pair whose
space component is the map and whose cell acts by identities. -/
theorem bigJFixed_pair_map (A B : AlgSpace.{0}) (k : B ⟶ A)
    (hA : IsRepresentableWith (HoldsViaSome @Etale) (𝟙 (ofAlgSpace A).toSchPseudofunctor))
    (hB : IsRepresentableWith (HoldsViaSome @Etale) (𝟙 (ofAlgSpace B).toSchPseudofunctor)) :
    let U : AlgebraicSpaceEtaleObject (ofAlgSpace A).toSchPseudofunctor := ⟨A,𝟙 (ofAlgSpace A).toSchPseudofunctor,hA⟩
    let W : AlgebraicSpaceEtaleObject (ofAlgSpace B).toSchPseudofunctor := ⟨B,𝟙 (ofAlgSpace B).toSchPseudofunctor,hB⟩
    let g := ofPresheafHom k.hom
    ∃ q : (sectionPairPresheaf g U (algebraicSpace_isDeligneMumford A)
      (algebraicSpace_isDeligneMumford B)).obj (op W), q.1 = k := by
  intro U W g
  let e : g ≫ 𝟙 _ ≅ 𝟙 _ ≫ g := (ρ_ g) ≪≫ (λ_ g).symm
  exact ⟨⟨k,e⟩,rfl⟩
end HodgeAtoms.Stack
