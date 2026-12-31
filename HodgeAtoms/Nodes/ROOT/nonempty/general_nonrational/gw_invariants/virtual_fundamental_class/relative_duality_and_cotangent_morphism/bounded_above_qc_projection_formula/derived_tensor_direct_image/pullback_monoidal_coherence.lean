module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.total_pullback_composition_monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.total_pullback_two_morphism_monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child1_public.totalPullbackIdentityComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child3_public.totalPullbackCompositionComparison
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

/-- For all small ringed topoi and their morphisms, the identity, composition, and ring-compatible invertible-2-morphism comparison isomorphisms of the total derived pullback of `ringedToposTotalLeftPullback` are monoidal natural isomorphisms for the strong symmetric monoidal structures of `pullback_symmetric_monoidal`. Thus the already specified pseudofunctor coherence identities hold in symmetric monoidal categories as well as after forgetting their monoidal structures. The comparison isomorphisms are the existing ones selected from `ringedToposTotalLeftPullback_coherence`, not newly chosen replacements. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence"]
theorem pullback_monoidal_coherence :
    (∀ {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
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
          inferInstance) ∧
    (∀ {C D B : Type w} [Category.{w} C] [Category.{w} D] [Category.{w} B]
        {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
        [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
        [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
        [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
        {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
        (f : RingedToposMorphism R S) (g : RingedToposMorphism S T)
        [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
        [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
        [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
        [(modulePullback R S f).Additive]
        [Functor.HasLeftDerivedFunctor
          ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
          (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
        [(modulePullback S T g).Additive]
        [Functor.HasLeftDerivedFunctor
          ((modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
          (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
        [(modulePullback R T (RingedToposMorphism.comp f g)).Additive]
        [Functor.HasLeftDerivedFunctor
          ((modulePullback R T (RingedToposMorphism.comp f g)).mapHomotopyCategory
            (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
          (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))],
        letI : (ringedToposTotalLeftPullback R S f).LaxMonoidal :=
          (pullback_symmetric_monoidal R S f).toLaxMonoidal;
        letI : (ringedToposTotalLeftPullback S T g).LaxMonoidal :=
          (pullback_symmetric_monoidal S T g).toLaxMonoidal;
        @NatTrans.IsMonoidal
          (DerivedCategory (SheafOfModules.{w} (ringCatSheaf R))) inferInstance inferInstance
          (DerivedCategory (SheafOfModules.{w} (ringCatSheaf T))) inferInstance inferInstance
          (ringedToposTotalLeftPullback R T (RingedToposMorphism.comp f g))
          ((ringedToposTotalLeftPullback R S f) ⋙ (ringedToposTotalLeftPullback S T g))
          (totalPullbackCompositionComparison f g).hom
          (pullback_symmetric_monoidal R T (RingedToposMorphism.comp f g)).toLaxMonoidal
          inferInstance) ∧
    (∀ {C D : Type w} [Category.{w} C] [Category.{w} D]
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
          (pullback_symmetric_monoidal R S f').toLaxMonoidal) := by
  exact ⟨totalPullbackIdentityComparison_monoidal_naturality,
    totalPullbackCompositionComparison_monoidal_naturality,
    totalPullbackTwoMorphismComparison_monoidal_naturality⟩

end CategoryTheory.Sheaf
