module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child2.unit_law
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child2.tensor_law
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child1_public.totalPullbackIdentityComparison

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

/-- The identity comparison selected from `ringedToposTotalLeftPullback_coherence` is a monoidal natural isomorphism for the structure supplied by `pullback_symmetric_monoidal`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child2"]
theorem totalPullbackIdentityComparison_monoidal_naturality :
    ∀ {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
        [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
        (R : Sheaf J CommRingCat.{w})
        [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
        [(modulePullback R R (RingedToposMorphism.id R)).Additive]
        [Functor.HasLeftDerivedFunctor
          ((modulePullback R R (RingedToposMorphism.id R)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))],
        @NatTrans.IsMonoidal
          (DerivedCategory (SheafOfModules.{w} (ringCatSheaf R))) inferInstance inferInstance
          (DerivedCategory (SheafOfModules.{w} (ringCatSheaf R))) inferInstance inferInstance
          (ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)) (𝟭 _)
          (totalPullbackIdentityComparison R).hom
          (pullback_symmetric_monoidal R R (RingedToposMorphism.id R)).toLaxMonoidal
          inferInstance := by
  intro C _ J _ _ _ R _ _ _
  letI : (ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)).LaxMonoidal :=
    (pullback_symmetric_monoidal R R (RingedToposMorphism.id R)).toLaxMonoidal
  letI : (𝟭 (DerivedCategory (SheafOfModules.{w} (ringCatSheaf R)))).LaxMonoidal := inferInstance
  refine ⟨?_, ?_⟩
  · exact totalPullbackIdentityComparison_unit_law R
  · intro X Y
    exact totalPullbackIdentityComparison_tensor_law R X Y

end CategoryTheory.Sheaf
