module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.total_pullback_two_morphism_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.total_pullback_two_morphism_tensor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5_public.totalPullbackTwoMorphismComparison

@[expose] public noncomputable section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

attribute [local instance]
  derived_monoidal_structure
  derived_symmetric_monoidal_tensor
  flatCochainLocalization
  flatKFlatCochainPullbackMonoidal
  totalLeftPullbackFlatKFlatLifting

/-- For a ring-compatible invertible 2-morphism between morphisms of small ringed topoi, the selected comparison of total derived pullbacks is a monoidal natural isomorphism for their given strong symmetric monoidal structures. -/
@[blueprint "total_pullback_two_morphism_monoidal"]
theorem totalPullbackTwoMorphismComparison_monoidal_naturality :
    ∀ {C D : Type w} [Category.{w} C] [Category.{w} D]
        {J : GrothendieckTopology C} {K : GrothendieckTopology D}
        [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
        [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
        {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
        {f f' : RingedToposMorphism R S}
        [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
        [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
        [(modulePullback R S f).Additive]
        [Functor.HasLeftDerivedFunctor
          ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
          (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
        [(modulePullback R S f').Additive]
        [Functor.HasLeftDerivedFunctor
          ((modulePullback R S f').mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
          (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
        (a : RingedToposMorphism.Iso f f'),
        @NatTrans.IsMonoidal
          (DerivedCategory (SheafOfModules.{w} (ringCatSheaf R))) inferInstance inferInstance
          (DerivedCategory (SheafOfModules.{w} (ringCatSheaf S))) inferInstance inferInstance
          (ringedToposTotalLeftPullback R S f) (ringedToposTotalLeftPullback R S f')
          (totalPullbackTwoMorphismComparison a).hom
          (pullback_symmetric_monoidal R S f).toLaxMonoidal
          (pullback_symmetric_monoidal R S f').toLaxMonoidal := by
  intro C D hC hD J K hJComp hKComp hJWeak hJBij hKWeak hKBij R S f f' hDR hDS hfAdd hfLD hf'Add hf'LD a
  let : (ringedToposTotalLeftPullback R S f).LaxMonoidal :=
    (pullback_symmetric_monoidal R S f).toLaxMonoidal
  let : (ringedToposTotalLeftPullback R S f').LaxMonoidal :=
    (pullback_symmetric_monoidal R S f').toLaxMonoidal
  constructor
  · exact totalPullbackTwoMorphismComparison_unit a
  · intro X Y
    exact totalPullbackTwoMorphismComparison_tensor a X Y

end CategoryTheory.Sheaf
