module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackIdIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.kflat_flat_terms_left_derivability
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_preserves_quasi_iso
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.associator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.left_unitor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.right_unitor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_preserves_kflat_public.modulePullback_preserves_kflat

@[expose] public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe u v w

namespace CategoryTheory.Sheaf




/-- Pseudofunctoriality of the total left derived module pullback `Lφ^*` along ringed-topos
morphisms, where `Lφ^*` is Mathlib's total left derived functor (`Functor.totalLeftDerived`)
of the degreewise module pullback `modulePullback` along `DerivedCategory.Qh`, with respect
to the quasi-isomorphisms of the homotopy category. The additivity and left-derived-functor
class hypotheses below are the hypotheses required by this primitive total-left-derived
construction. The conclusion asserts, for every such ringed-topos morphism, both the
existence of the additive and left-derived-functor class proofs and that the actual
sheaf-module pushforward along its structure-sheaf map followed by the canonical identity
pushforward is a right adjoint; callers do not supply these as extra instances. There are
canonical natural isomorphisms from the pullback of
`RingedToposMorphism.comp f g` to `Lf^* ⋙ Lg^*` (`compIso`), meaning that the `f` pullback
is applied first and then the `g` pullback, `L(id)^* ≅ 𝟭` (`idIso`) and
`Lf^* ≅ Lf'^*` for each invertible ring-compatible 2-morphism `f ≅ f'` (`twoIso`). They are
compatible with the ordinary module-pullback comparisons of `modulePullback_coherence`:
precomposed with the localization `Qh` of a complex `X` and composed with the counits of
the total left derived functors, each derived comparison is the image under `Qh` of the
degreewise ordinary comparison. They satisfy associativity (against the ringed associator)
and the left and right unit coherences (against the ringed unitors). No second
pullback model is introduced. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_coherence"]
theorem ringedToposTotalLeftPullback_coherence :
    (∀ {C D : Type w} [Category.{w} C] [Category.{w} D]
        {J : GrothendieckTopology C} {K : GrothendieckTopology D}
        [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [HasWeakSheafify K AddCommGrpCat.{w}]
        [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
        {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
        (f : RingedToposMorphism R S),
        (SheafOfModules.pushforward.{w}
          ((sheafCompose K (forget₂ CommRingCat RingCat.{w})).map f.structureMap ≫
            (Functor.sheafPushforwardContinuousId RingCat.{w} K).inv.app
              (ringCatSheaf S))).IsRightAdjoint) ∧
    (∀ {C D : Type w} [Category.{w} C] [Category.{w} D]
        {J : GrothendieckTopology C} {K : GrothendieckTopology D}
        [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [HasWeakSheafify J AddCommGrpCat.{w}]
        [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
        [HasWeakSheafify K AddCommGrpCat.{w}]
        [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
        {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
        [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
        [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
        (f : RingedToposMorphism R S),
        ∃ (hAdd : (modulePullback R S f).Additive),
          Functor.HasLeftDerivedFunctor
            ((@Functor.mapHomotopyCategory _ _ _ _ _ _ _ (modulePullback R S f) hAdd
                (ComplexShape.up ℤ)) ⋙ DerivedCategory.Qh)
            (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
              (ComplexShape.up ℤ))) ∧
    ∃ (idIso : ∀ {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
        [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
        (R : Sheaf J CommRingCat.{w}) [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
        [(modulePullback R R (RingedToposMorphism.id R)).Additive]
        [Functor.HasLeftDerivedFunctor
          ((modulePullback R R (RingedToposMorphism.id R)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))],
        (Functor.totalLeftDerived
            ((modulePullback R R (RingedToposMorphism.id R)).mapHomotopyCategory
                (ComplexShape.up ℤ) ⋙
              DerivedCategory.Qh)
            DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))) ≅ 𝟭 _)
      (compIso : ∀ {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
        [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
        {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
        [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
        {B : Type w} [Category.{w} B] {H : GrothendieckTopology B}
        [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
        {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
        {T : Sheaf H CommRingCat.{w}}
        (f : RingedToposMorphism R S) (g : RingedToposMorphism S T)
        [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
        [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
        [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
        [(modulePullback R S f).Additive]
        [Functor.HasLeftDerivedFunctor
          ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
        [(modulePullback S T g).Additive]
        [Functor.HasLeftDerivedFunctor
          ((modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
        [(modulePullback R T (RingedToposMorphism.comp f g)).Additive]
        [Functor.HasLeftDerivedFunctor
          ((modulePullback R T (RingedToposMorphism.comp f g)).mapHomotopyCategory
              (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))],
        (Functor.totalLeftDerived
            ((modulePullback R T (RingedToposMorphism.comp f g)).mapHomotopyCategory
                (ComplexShape.up ℤ) ⋙
              DerivedCategory.Qh)
            DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))) ≅
          (Functor.totalLeftDerived
              ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
                DerivedCategory.Qh)
              DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))) ⋙
          (Functor.totalLeftDerived
              ((modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
                DerivedCategory.Qh)
              DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))))
      (twoIso : ∀ {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
        [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
        {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
        [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
        {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
        {f f' : RingedToposMorphism R S}
        [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
        [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
        [(modulePullback R S f).Additive]
        [Functor.HasLeftDerivedFunctor
          ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
        [(modulePullback R S f').Additive]
        [Functor.HasLeftDerivedFunctor
          ((modulePullback R S f').mapHomotopyCategory (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
        (_ : RingedToposMorphism.Iso f f'),
        (Functor.totalLeftDerived
            ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
              DerivedCategory.Qh)
            DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))) ≅
          (Functor.totalLeftDerived
              ((modulePullback R S f').mapHomotopyCategory (ComplexShape.up ℤ) ⋙
                DerivedCategory.Qh)
              DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)))),
      -- compatibility of the identity isomorphism with the ordinary one, through the counit
      (∀ {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
        [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
        (R : Sheaf J CommRingCat.{w}) [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
        [(modulePullback R R (RingedToposMorphism.id R)).Additive]
        [Functor.HasLeftDerivedFunctor
          ((modulePullback R R (RingedToposMorphism.id R)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
        (X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ),
        (Functor.totalLeftDerivedCounit
            ((modulePullback R R (RingedToposMorphism.id R)).mapHomotopyCategory
                (ComplexShape.up ℤ) ⋙
              DerivedCategory.Qh)
            DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).app
            ((HomotopyCategory.quotient _ _).obj X) ≫
          DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map
            ((NatIso.mapHomologicalComplex (modulePullbackIdIso R)
              (ComplexShape.up ℤ)).hom.app X ≫
              (Functor.mapHomologicalComplexIdIso _ (ComplexShape.up ℤ)).hom.app X)) =
          (idIso R).hom.app (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj X))) ∧
      -- compatibility of the composition isomorphism with the ordinary one
      (∀ {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
        [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
        {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
        [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
        {B : Type w} [Category.{w} B] {H : GrothendieckTopology B}
        [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
        {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
        {T : Sheaf H CommRingCat.{w}}
        (f : RingedToposMorphism R S) (g : RingedToposMorphism S T)
        [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
        [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
        [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
        [(modulePullback R S f).Additive]
        [Functor.HasLeftDerivedFunctor
          ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
        [(modulePullback S T g).Additive]
        [Functor.HasLeftDerivedFunctor
          ((modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
        [(modulePullback R T (RingedToposMorphism.comp f g)).Additive]
        [Functor.HasLeftDerivedFunctor
          ((modulePullback R T (RingedToposMorphism.comp f g)).mapHomotopyCategory
              (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
        (X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ),
        (compIso f g).hom.app (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj X)) ≫
          (Functor.totalLeftDerived
              ((modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
                DerivedCategory.Qh)
              DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).map
            ((Functor.totalLeftDerivedCounit
                ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
                  DerivedCategory.Qh)
                DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).app
              ((HomotopyCategory.quotient _ _).obj X)) ≫
          (Functor.totalLeftDerivedCounit
            ((modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
              DerivedCategory.Qh)
            DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).app
            ((HomotopyCategory.quotient _ _).obj
              (((modulePullback R S f).mapHomologicalComplex (ComplexShape.up ℤ)).obj X)) =
        (Functor.totalLeftDerivedCounit
            ((modulePullback R T (RingedToposMorphism.comp f g)).mapHomotopyCategory
                (ComplexShape.up ℤ) ⋙
              DerivedCategory.Qh)
            DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).app
            ((HomotopyCategory.quotient _ _).obj X) ≫
          DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map
            ((Functor.mapHomologicalComplexCompIso
              (modulePullbackCompIso f g).symm
              (ComplexShape.up ℤ)).inv.app X))) ∧
      -- compatibility of the 2-morphism isomorphism with the ordinary one
      (∀ {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
        [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
        {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
        [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
        {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
        {f f' : RingedToposMorphism R S}
        [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
        [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
        [(modulePullback R S f).Additive]
        [Functor.HasLeftDerivedFunctor
          ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
        [(modulePullback R S f').Additive]
        [Functor.HasLeftDerivedFunctor
          ((modulePullback R S f').mapHomotopyCategory (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
        (a : RingedToposMorphism.Iso f f')
        (X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ),
        (twoIso a).hom.app (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj X)) ≫
          (Functor.totalLeftDerivedCounit
            ((modulePullback R S f').mapHomotopyCategory (ComplexShape.up ℤ) ⋙
              DerivedCategory.Qh)
            DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).app
            ((HomotopyCategory.quotient _ _).obj X) =
        (Functor.totalLeftDerivedCounit
            ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
              DerivedCategory.Qh)
            DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).app
            ((HomotopyCategory.quotient _ _).obj X) ≫
          DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map
            ((NatIso.mapHomologicalComplex
              (modulePullbackTwoIso a)
              (ComplexShape.up ℤ)).hom.app X))) ∧
      -- associativity against the ringed associator
      (∀ {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
        [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
        {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
        [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
        {B : Type w} [Category.{w} B] {H : GrothendieckTopology B}
        [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
        {E : Type w} [Category.{w} E] {I : GrothendieckTopology E}
        [I.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [HasWeakSheafify I AddCommGrpCat.{w}] [I.WEqualsLocallyBijective AddCommGrpCat.{w}]
        {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
        {T : Sheaf H CommRingCat.{w}} {U : Sheaf I CommRingCat.{w}}
        (f : RingedToposMorphism R S) (g : RingedToposMorphism S T)
        (h : RingedToposMorphism T U)
        [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
        [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
        [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
        [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf U))]
        [(modulePullback R S f).Additive]
        [Functor.HasLeftDerivedFunctor
          ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
        [(modulePullback S T g).Additive]
        [Functor.HasLeftDerivedFunctor
          ((modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
        [(modulePullback T U h).Additive]
        [Functor.HasLeftDerivedFunctor
          ((modulePullback T U h).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
        [(modulePullback R T (RingedToposMorphism.comp f g)).Additive]
        [Functor.HasLeftDerivedFunctor
          ((modulePullback R T (RingedToposMorphism.comp f g)).mapHomotopyCategory
              (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
        [(modulePullback S U (RingedToposMorphism.comp g h)).Additive]
        [Functor.HasLeftDerivedFunctor
          ((modulePullback S U (RingedToposMorphism.comp g h)).mapHomotopyCategory
              (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
        [(modulePullback R U (RingedToposMorphism.comp (RingedToposMorphism.comp f g) h)).Additive]
        [Functor.HasLeftDerivedFunctor
          ((modulePullback R U
              (RingedToposMorphism.comp (RingedToposMorphism.comp f g) h)).mapHomotopyCategory
              (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
        [(modulePullback R U (RingedToposMorphism.comp f (RingedToposMorphism.comp g h))).Additive]
        [Functor.HasLeftDerivedFunctor
          ((modulePullback R U
              (RingedToposMorphism.comp f (RingedToposMorphism.comp g h))).mapHomotopyCategory
              (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))],
        twoIso (RingedToposMorphism.associator f g h) ≪≫
            compIso f (RingedToposMorphism.comp g h) ≪≫
            Functor.isoWhiskerLeft _ (compIso g h) =
          compIso (RingedToposMorphism.comp f g) h ≪≫
            Functor.isoWhiskerRight (compIso f g) _ ≪≫
            Functor.associator _ _ _) ∧
      -- left and right unit coherence against the ringed unitors
      (∀ {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
        [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
        {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
        [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
        {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
        (f : RingedToposMorphism R S)
        [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
        [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
        [(modulePullback R S f).Additive]
        [Functor.HasLeftDerivedFunctor
          ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
        [(modulePullback R R (RingedToposMorphism.id R)).Additive]
        [Functor.HasLeftDerivedFunctor
          ((modulePullback R R (RingedToposMorphism.id R)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
        [(modulePullback S S (RingedToposMorphism.id S)).Additive]
        [Functor.HasLeftDerivedFunctor
          ((modulePullback S S (RingedToposMorphism.id S)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
        [(modulePullback R S (RingedToposMorphism.comp (RingedToposMorphism.id R) f)).Additive]
        [Functor.HasLeftDerivedFunctor
          ((modulePullback R S
              (RingedToposMorphism.comp (RingedToposMorphism.id R) f)).mapHomotopyCategory
              (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
        [(modulePullback R S (RingedToposMorphism.comp f (RingedToposMorphism.id S))).Additive]
        [Functor.HasLeftDerivedFunctor
          ((modulePullback R S
              (RingedToposMorphism.comp f (RingedToposMorphism.id S))).mapHomotopyCategory
              (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))],
        compIso (RingedToposMorphism.id R) f ≪≫
            Functor.isoWhiskerRight (idIso R) _ ≪≫
            Functor.leftUnitor _ =
          twoIso (RingedToposMorphism.leftUnitor f) ∧
        compIso f (RingedToposMorphism.id S) ≪≫
            Functor.isoWhiskerLeft _ (idIso S) ≪≫
            Functor.rightUnitor _ =
          twoIso (RingedToposMorphism.rightUnitor f)) := by
  -- Right adjoint of the structure-sheaf pushforward; additive structure and the
  -- total left derived functor; then the pseudofunctorial comparisons.
  have hRight :
      ∀ {C D : Type w} [Category.{w} C] [Category.{w} D]
        {J : GrothendieckTopology C} {K : GrothendieckTopology D}
        [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [HasWeakSheafify K AddCommGrpCat.{w}]
        [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
        {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
        (f : RingedToposMorphism R S),
        (SheafOfModules.pushforward.{w}
          ((sheafCompose K (forget₂ CommRingCat RingCat.{w})).map f.structureMap ≫
            (Functor.sheafPushforwardContinuousId RingCat.{w} K).inv.app
              (ringCatSheaf S))).IsRightAdjoint := by
    intro C D _ _ J K _ _ _ _ R S f
    let α :=
      (sheafCompose K (forget₂ CommRingCat RingCat.{w})).map f.structureMap ≫
        (Functor.sheafPushforwardContinuousId RingCat.{w} K).inv.app (ringCatSheaf S)
    have : (PresheafOfModules.pushforward.{w} (F := 𝟭 D) α.hom).IsRightAdjoint :=
      Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
        (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 D) α.hom)
    exact (SheafOfModules.PullbackConstruction.adjunction.{w}
      (F := 𝟭 D) (J := K) (K := K) α).isRightAdjoint
  have hDerived :
      ∀ {C D : Type w} [Category.{w} C] [Category.{w} D]
        {J : GrothendieckTopology C} {K : GrothendieckTopology D}
        [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [HasWeakSheafify J AddCommGrpCat.{w}]
        [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
        [HasWeakSheafify K AddCommGrpCat.{w}]
        [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
        {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
        [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
        [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
        (f : RingedToposMorphism R S),
        ∃ (hAdd : (modulePullback R S f).Additive),
          Functor.HasLeftDerivedFunctor
            ((@Functor.mapHomotopyCategory _ _ _ _ _ _ _ (modulePullback R S f) hAdd
                (ComplexShape.up ℤ)) ⋙ DerivedCategory.Qh)
            (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
              (ComplexShape.up ℤ)) := by
    intro C D _ _ J K _ _ _ _ _ _ R S _ _ f
    have := hRight f
    let h := modulePullback_preserves_kflat_and_quasi_iso R S f
    exact ⟨h.choose, h.choose_spec.2⟩
  -- Every module pullback derives along the K-flat flat-term localizer morphism.
  have hDer :
      ∀ {C D : Type w} [Category.{w} C] [Category.{w} D]
        {J : GrothendieckTopology C} {K : GrothendieckTopology D}
        [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [HasWeakSheafify J AddCommGrpCat.{w}]
        [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
        [HasWeakSheafify K AddCommGrpCat.{w}]
        [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
        {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
        [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
        [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
        (f : RingedToposMorphism R S)
        [(modulePullback R S f).Additive],
        (LocalizerMorphism.ofEq
          (W₁ := (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
              (ComplexShape.up ℤ)).inverseImage
            (ObjectProperty.ι (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R))
              (ComplexShape.up ℤ) => CochainComplex.IsKFlat X.as ∧ ∀ k, Flat R (X.as.X k))))
          (W₂ := HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
            (ComplexShape.up ℤ))
          (F := ObjectProperty.ι (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R))
            (ComplexShape.up ℤ) => CochainComplex.IsKFlat X.as ∧ ∀ k, Flat R (X.as.X k)))
          rfl).Derives
          ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh) := by
    intro C D _ _ J K _ _ _ _ _ _ R S _ _ f _ X Y u hu
    have hQ : QuasiIso u.hom.out :=
      (HomotopyCategory.quotient_map_mem_quasiIso_iff _).1 <| by
        rw [HomotopyCategory.quotient_map_out]
        exact hu
    have hPull : QuasiIso (((modulePullback R S f).mapHomologicalComplex
        (ComplexShape.up ℤ)).map u.hom.out) :=
      modulePullback_preserves_quasiIso R S f _ _ X.property.2 Y.property.2
        X.property.1 Y.property.1 _ hQ
    have hIso : IsIso (DerivedCategory.Qh.map
        ((HomotopyCategory.quotient _ _).map
          (((modulePullback R S f).mapHomologicalComplex (ComplexShape.up ℤ)).map
            u.hom.out))) :=
      Localization.inverts DerivedCategory.Qh
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ)) _
        ((HomotopyCategory.quotient_map_mem_quasiIso_iff _).2 hPull)
    rw [LocalizerMorphism.ofEq_functor, Functor.comp_map, Functor.comp_map,
      ObjectProperty.ι_map, ← HomotopyCategory.quotient_map_out u.hom]
    exact hIso
  -- Composite counit for `Lf ⋙ Lg` transported along the ordinary comparison `modulePullback_coherence`.
  let compBeta :=
    fun {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
      [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
      [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
      {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
      [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
      [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
      {B : Type w} [Category.{w} B] {H : GrothendieckTopology B}
      [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
      [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
      {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
      {T : Sheaf H CommRingCat.{w}}
      (f : RingedToposMorphism R S) (g : RingedToposMorphism S T)
      [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
      [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
      [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
      [(modulePullback R S f).Additive]
      [Functor.HasLeftDerivedFunctor
        ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh)
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
      [(modulePullback S T g).Additive]
      [Functor.HasLeftDerivedFunctor
        ((modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh)
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
      [(modulePullback R T (RingedToposMorphism.comp f g)).Additive] =>
    let c := ComplexShape.up ℤ
    let Ff := (modulePullback R S f).mapHomotopyCategory c ⋙ DerivedCategory.Qh
    let Fg := (modulePullback S T g).mapHomotopyCategory c ⋙ DerivedCategory.Qh
    let Fcomp :=
      (modulePullback R T (RingedToposMorphism.comp f g)).mapHomotopyCategory c ⋙
        DerivedCategory.Qh
    let WR := HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) c
    let WS := HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) c
    let Lf := Functor.totalLeftDerived Ff DerivedCategory.Qh WR
    let Lg := Functor.totalLeftDerived Fg DerivedCategory.Qh WS
    let εf := Functor.totalLeftDerivedCounit Ff DerivedCategory.Qh WR
    let εg := Functor.totalLeftDerivedCounit Fg DerivedCategory.Qh WS
    let γH := Functor.mapHomotopyCategoryCompIso
      (modulePullbackCompIso f g).symm c
    (show DerivedCategory.Qh ⋙ (Lf ⋙ Lg) ⟶ Fcomp from
      (Functor.associator DerivedCategory.Qh Lf Lg).inv ≫
        Functor.whiskerRight εf Lg ≫
        (Functor.associator ((modulePullback R S f).mapHomotopyCategory c)
          DerivedCategory.Qh Lg).hom ≫
        Functor.whiskerLeft ((modulePullback R S f).mapHomotopyCategory c) εg ≫
        (Functor.associator ((modulePullback R S f).mapHomotopyCategory c)
          ((modulePullback S T g).mapHomotopyCategory c) DerivedCategory.Qh).inv ≫
        Functor.whiskerRight γH.hom DerivedCategory.Qh)
  have hCompDerived :
      ∀ {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
        [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
        {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
        [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
        {B : Type w} [Category.{w} B] {H : GrothendieckTopology B}
        [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
        {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
        {T : Sheaf H CommRingCat.{w}}
        (f : RingedToposMorphism R S) (g : RingedToposMorphism S T)
        [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
        [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
        [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
        [(modulePullback R S f).Additive]
        [Functor.HasLeftDerivedFunctor
          ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
        [(modulePullback S T g).Additive]
        [Functor.HasLeftDerivedFunctor
          ((modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
        [(modulePullback R T (RingedToposMorphism.comp f g)).Additive],
        (Functor.totalLeftDerived
            ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
              DerivedCategory.Qh)
            DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) ⋙
          Functor.totalLeftDerived
            ((modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
              DerivedCategory.Qh)
            DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).IsLeftDerivedFunctor
          (compBeta f g)
          (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) := by
    intro C _ J _ _ _ D _ K _ _ _ B _ H _ _ _ R S T f g _ _ _ _ _ _ _ _
    have := kflatFlatTerms_isLeftDerivabilityStructure R
    have := kflatFlatTerms_isLeftDerivabilityStructure S
    have hDerF := hDer f
    have hDerG := hDer g
    have hDerC := hDer (RingedToposMorphism.comp f g)
    refine hDerC.isLeftDerivedFunctor_of_isIso (compBeta f g) (fun X₁ => ?_)
    have hεf : IsIso ((Functor.totalLeftDerivedCounit
        ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
        DerivedCategory.Qh
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ))).app
        X₁.obj) := hDerF.isIso' _ X₁
    have hPullFlat : ∀ k, Flat S
        ((((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ)).obj X₁.obj).as.X k) := by
      intro k
      have := hRight f
      exact (modulePullback_preserves_flat R S f).1 _ (X₁.property.2 k)
    have hPullKFlat : CochainComplex.IsKFlat
        (((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ)).obj X₁.obj).as :=
      modulePullback_preserves_kflat R S f X₁.obj.as X₁.property.2 X₁.property.1
    have hεg : IsIso ((Functor.totalLeftDerivedCounit
        ((modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
        DerivedCategory.Qh
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ))).app
        (((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ)).obj X₁.obj)) :=
      hDerG.isIso' _ ⟨((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ)).obj X₁.obj,
        ⟨hPullKFlat, hPullFlat⟩⟩
    dsimp only [compBeta]
    rw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app,
      NatTrans.comp_app, NatTrans.comp_app]
    rw (config := { transparency := .default }) [
      LocalizerMorphism.ofEq_functor, ObjectProperty.ι_obj,
      Functor.associator_inv_app, Category.id_comp,
      Functor.whiskerRight_app, Functor.associator_hom_app, Category.id_comp,
      Functor.whiskerLeft_app, Functor.associator_inv_app, Category.id_comp,
      Functor.whiskerRight_app]
    infer_instance
  let idIso :
      ∀ {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
        [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
        (R : Sheaf J CommRingCat.{w}) [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
        [(modulePullback R R (RingedToposMorphism.id R)).Additive]
        [Functor.HasLeftDerivedFunctor
          ((modulePullback R R (RingedToposMorphism.id R)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))],
        (Functor.totalLeftDerived
            ((modulePullback R R (RingedToposMorphism.id R)).mapHomotopyCategory
                (ComplexShape.up ℤ) ⋙
              DerivedCategory.Qh)
            DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))) ≅ 𝟭 _ := by
    intro C _ J _ _ _ R _ _ _
    let M := SheafOfModules.{w} (ringCatSheaf R)
    let c := ComplexShape.up ℤ
    let q := HomotopyCategory.quotient M c
    let W := HomotopyCategory.quasiIso M c
    let Fid :=
      (modulePullback R R (RingedToposMorphism.id R)).mapHomotopyCategory c ⋙
        DerivedCategory.Qh
    let eId : (𝟭 M).mapHomotopyCategory c ≅ 𝟭 (HomotopyCategory M c) :=
      Quotient.natIsoLift (homotopic M c)
        (Functor.mapHomotopyCategoryFactors (𝟭 M) c ≪≫
          Functor.isoWhiskerRight (Functor.mapHomologicalComplexIdIso M c) q ≪≫
          Functor.leftUnitor q ≪≫ (Functor.rightUnitor q).symm)
    let τ : Fid ≅ DerivedCategory.Qh :=
      Functor.isoWhiskerRight
          (NatIso.mapHomotopyCategory (modulePullbackIdIso R) c)
          DerivedCategory.Qh ≪≫
        Functor.isoWhiskerRight eId DerivedCategory.Qh ≪≫
        Functor.leftUnitor DerivedCategory.Qh
    haveI : (𝟭 (DerivedCategory M)).IsLeftDerivedFunctor
        (Functor.rightUnitor (DerivedCategory.Qh (C := M))).hom W :=
      Functor.isLeftDerivedFunctor_of_inverts W (𝟭 (DerivedCategory M))
        (Functor.rightUnitor (DerivedCategory.Qh (C := M)))
    exact Functor.leftDerivedNatIso
      (LF' := Functor.totalLeftDerived Fid DerivedCategory.Qh W)
      (LF := 𝟭 (DerivedCategory M))
      (α' := Functor.totalLeftDerivedCounit Fid DerivedCategory.Qh W)
      (α := (Functor.rightUnitor (DerivedCategory.Qh (C := M))).hom)
      (W := W)
      τ
  let compIso :
      ∀ {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
        [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
        {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
        [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
        {B : Type w} [Category.{w} B] {H : GrothendieckTopology B}
        [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
        {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
        {T : Sheaf H CommRingCat.{w}}
        (f : RingedToposMorphism R S) (g : RingedToposMorphism S T)
        [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
        [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
        [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
        [(modulePullback R S f).Additive]
        [Functor.HasLeftDerivedFunctor
          ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
        [(modulePullback S T g).Additive]
        [Functor.HasLeftDerivedFunctor
          ((modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
        [(modulePullback R T (RingedToposMorphism.comp f g)).Additive]
        [Functor.HasLeftDerivedFunctor
          ((modulePullback R T (RingedToposMorphism.comp f g)).mapHomotopyCategory
              (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))],
        (Functor.totalLeftDerived
            ((modulePullback R T (RingedToposMorphism.comp f g)).mapHomotopyCategory
                (ComplexShape.up ℤ) ⋙
              DerivedCategory.Qh)
            DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))) ≅
          (Functor.totalLeftDerived
              ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
                DerivedCategory.Qh)
              DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))) ⋙
          (Functor.totalLeftDerived
              ((modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
                DerivedCategory.Qh)
              DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))) := by
    intro C _ J _ _ _ D _ K _ _ _ B _ H _ _ _ R S T f g _ _ _ _ _ _ _ _ _
    let c := ComplexShape.up ℤ
    let WR := HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) c
    let WS := HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) c
    let Ff := (modulePullback R S f).mapHomotopyCategory c ⋙ DerivedCategory.Qh
    let Fg := (modulePullback S T g).mapHomotopyCategory c ⋙ DerivedCategory.Qh
    let Fcomp :=
      (modulePullback R T (RingedToposMorphism.comp f g)).mapHomotopyCategory c ⋙
        DerivedCategory.Qh
    let Lf := Functor.totalLeftDerived Ff DerivedCategory.Qh WR
    let Lg := Functor.totalLeftDerived Fg DerivedCategory.Qh WS
    let Lcomp := Functor.totalLeftDerived Fcomp DerivedCategory.Qh WR
    let εc := Functor.totalLeftDerivedCounit Fcomp DerivedCategory.Qh WR
    haveI := hCompDerived f g
    exact Functor.leftDerivedNatIso
      (LF' := Lcomp) (LF := Lf ⋙ Lg) (α' := εc) (α := compBeta f g) (W := WR)
      (Iso.refl Fcomp)
  let twoIso :
      ∀ {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
        [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
        {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
        [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
        {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
        {f f' : RingedToposMorphism R S}
        [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
        [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
        [(modulePullback R S f).Additive]
        [Functor.HasLeftDerivedFunctor
          ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
        [(modulePullback R S f').Additive]
        [Functor.HasLeftDerivedFunctor
          ((modulePullback R S f').mapHomotopyCategory (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
        (_ : RingedToposMorphism.Iso f f'),
        (Functor.totalLeftDerived
            ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
              DerivedCategory.Qh)
            DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))) ≅
          (Functor.totalLeftDerived
              ((modulePullback R S f').mapHomotopyCategory (ComplexShape.up ℤ) ⋙
                DerivedCategory.Qh)
              DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))) := by
    intro C _ J _ _ _ D _ K _ _ _ R S f f' _ _ _ _ _ _ a
    let Ff :=
      (modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh
    let Ff' :=
      (modulePullback R S f').mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh
    let W :=
      HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)
    exact Functor.leftDerivedNatIso
      (LF' := Functor.totalLeftDerived Ff DerivedCategory.Qh W)
      (LF := Functor.totalLeftDerived Ff' DerivedCategory.Qh W)
      (α' := Functor.totalLeftDerivedCounit Ff DerivedCategory.Qh W)
      (α := Functor.totalLeftDerivedCounit Ff' DerivedCategory.Qh W)
      (W := W)
      (Functor.isoWhiskerRight
        (NatIso.mapHomotopyCategory
          (modulePullbackTwoIso a)
          (ComplexShape.up ℤ))
        DerivedCategory.Qh)
  have idCompat :
      ∀ {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
        [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
        (R : Sheaf J CommRingCat.{w}) [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
        [(modulePullback R R (RingedToposMorphism.id R)).Additive]
        [Functor.HasLeftDerivedFunctor
          ((modulePullback R R (RingedToposMorphism.id R)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
        (X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ),
        (Functor.totalLeftDerivedCounit
            ((modulePullback R R (RingedToposMorphism.id R)).mapHomotopyCategory
                (ComplexShape.up ℤ) ⋙
              DerivedCategory.Qh)
            DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).app
            ((HomotopyCategory.quotient _ _).obj X) ≫
          DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map
            ((NatIso.mapHomologicalComplex (modulePullbackIdIso R)
              (ComplexShape.up ℤ)).hom.app X ≫
              (Functor.mapHomologicalComplexIdIso _ (ComplexShape.up ℤ)).hom.app X)) =
          (idIso R).hom.app (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj X)) := by
    intro C _ J _ _ _ R _ _ _ X
    let M := SheafOfModules.{w} (ringCatSheaf R)
    let c := ComplexShape.up ℤ
    let q := HomotopyCategory.quotient M c
    let W := HomotopyCategory.quasiIso M c
    let Fid :=
      (modulePullback R R (RingedToposMorphism.id R)).mapHomotopyCategory c ⋙
        DerivedCategory.Qh
    let eId : (𝟭 M).mapHomotopyCategory c ≅ 𝟭 (HomotopyCategory M c) :=
      Quotient.natIsoLift (homotopic M c)
        (Functor.mapHomotopyCategoryFactors (𝟭 M) c ≪≫
          Functor.isoWhiskerRight (Functor.mapHomologicalComplexIdIso M c) q ≪≫
          Functor.leftUnitor q ≪≫ (Functor.rightUnitor q).symm)
    let τ : Fid ≅ DerivedCategory.Qh :=
      Functor.isoWhiskerRight
          (NatIso.mapHomotopyCategory (modulePullbackIdIso R) c)
          DerivedCategory.Qh ≪≫
        Functor.isoWhiskerRight eId DerivedCategory.Qh ≪≫
        Functor.leftUnitor DerivedCategory.Qh
    have : (𝟭 (DerivedCategory M)).IsLeftDerivedFunctor
        (Functor.rightUnitor (DerivedCategory.Qh (C := M))).hom W :=
      Functor.isLeftDerivedFunctor_of_inverts W (𝟭 (DerivedCategory M))
        (Functor.rightUnitor (DerivedCategory.Qh (C := M)))
    have hτ :
        τ.hom.app (q.obj X) =
          DerivedCategory.Qh.map (q.map
            ((NatIso.mapHomologicalComplex (modulePullbackIdIso R) c).hom.app X ≫
              (Functor.mapHomologicalComplexIdIso M c).hom.app X)) := by
      dsimp only [τ, eId]
      rw [Iso.trans_hom, Iso.trans_hom, NatTrans.comp_app, NatTrans.comp_app]
      rw (config := { transparency := .default }) [
        Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
        Functor.leftUnitor_hom_app, Category.comp_id,
        NatIso.mapHomotopyCategory_hom_app,
        Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
        Quotient.natIsoLift_hom, Quotient.natTransLift_app,
        Iso.trans_hom, NatTrans.comp_app,
        Functor.mapHomotopyCategoryFactors_hom_app]
      change DerivedCategory.Qh.map
          (q.map ((NatIso.mapHomologicalComplex (modulePullbackIdIso R) c).hom.app X)) ≫
        DerivedCategory.Qh.map (𝟙 _ ≫ 𝟙 _) = _
      rw (config := { transparency := .default }) [Category.id_comp, Functor.map_id,
        Category.comp_id]
      rw (config := { transparency := .default }) [Category.comp_id]
    have hfac :=
      Functor.leftDerivedNatTrans_app
        (LF' := Functor.totalLeftDerived Fid DerivedCategory.Qh W)
        (LF := 𝟭 (DerivedCategory M))
        (α' := Functor.totalLeftDerivedCounit Fid DerivedCategory.Qh W)
        (α := (Functor.rightUnitor (DerivedCategory.Qh (C := M))).hom)
        (W := W) τ.hom (q.obj X)
    dsimp only [idIso]
    rw (config := { transparency := .default }) [← hτ]
    symm
    rw (config := { transparency := .default }) [Functor.leftDerivedNatIso_hom, ← hfac,
      Functor.rightUnitor_hom_app, Category.comp_id]
  have compCompat :
      ∀ {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
        [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
        {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
        [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
        {B : Type w} [Category.{w} B] {H : GrothendieckTopology B}
        [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
        {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
        {T : Sheaf H CommRingCat.{w}}
        (f : RingedToposMorphism R S) (g : RingedToposMorphism S T)
        [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
        [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
        [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
        [(modulePullback R S f).Additive]
        [Functor.HasLeftDerivedFunctor
          ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
        [(modulePullback S T g).Additive]
        [Functor.HasLeftDerivedFunctor
          ((modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
        [(modulePullback R T (RingedToposMorphism.comp f g)).Additive]
        [Functor.HasLeftDerivedFunctor
          ((modulePullback R T (RingedToposMorphism.comp f g)).mapHomotopyCategory
              (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
        (X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ),
        (compIso f g).hom.app (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj X)) ≫
          (Functor.totalLeftDerived
              ((modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
                DerivedCategory.Qh)
              DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).map
            ((Functor.totalLeftDerivedCounit
                ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
                  DerivedCategory.Qh)
                DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).app
              ((HomotopyCategory.quotient _ _).obj X)) ≫
          (Functor.totalLeftDerivedCounit
            ((modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
              DerivedCategory.Qh)
            DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).app
            ((HomotopyCategory.quotient _ _).obj
              (((modulePullback R S f).mapHomologicalComplex (ComplexShape.up ℤ)).obj X)) =
        (Functor.totalLeftDerivedCounit
            ((modulePullback R T (RingedToposMorphism.comp f g)).mapHomotopyCategory
                (ComplexShape.up ℤ) ⋙
              DerivedCategory.Qh)
            DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).app
            ((HomotopyCategory.quotient _ _).obj X) ≫
          DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map
            ((Functor.mapHomologicalComplexCompIso
              (modulePullbackCompIso f g).symm
              (ComplexShape.up ℤ)).inv.app X)) := by
    intro C _ J _ _ _ D _ K _ _ _ B _ H _ _ _ R S T f g _ _ _ _ _ _ _ _ _ X
    let c := ComplexShape.up ℤ
    let qR := HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf R)) c
    let qT := HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf T)) c
    let WR := HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) c
    let WS := HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) c
    let Ff := (modulePullback R S f).mapHomotopyCategory c ⋙ DerivedCategory.Qh
    let Fg := (modulePullback S T g).mapHomotopyCategory c ⋙ DerivedCategory.Qh
    let Fcomp :=
      (modulePullback R T (RingedToposMorphism.comp f g)).mapHomotopyCategory c ⋙
        DerivedCategory.Qh
    let Lf := Functor.totalLeftDerived Ff DerivedCategory.Qh WR
    let Lg := Functor.totalLeftDerived Fg DerivedCategory.Qh WS
    let Lcomp := Functor.totalLeftDerived Fcomp DerivedCategory.Qh WR
    let εc := Functor.totalLeftDerivedCounit Fcomp DerivedCategory.Qh WR
    let γC := Functor.mapHomologicalComplexCompIso
      (modulePullbackCompIso f g).symm c
    have := hCompDerived f g
    have hfac :=
      Functor.leftDerivedNatTrans_app
        (LF' := Lcomp) (LF := Lf ⋙ Lg) (α' := εc) (α := compBeta f g) (W := WR)
        (Iso.refl Fcomp).hom (qR.obj X)
    have hβ : (compBeta f g).app (qR.obj X) =
        Lg.map ((Functor.totalLeftDerivedCounit Ff DerivedCategory.Qh WR).app (qR.obj X)) ≫
          (Functor.totalLeftDerivedCounit Fg DerivedCategory.Qh WS).app
            ((HomotopyCategory.quotient _ _).obj
              (((modulePullback R S f).mapHomologicalComplex c).obj X)) ≫
          DerivedCategory.Qh.map (qT.map (γC.hom.app X)) := by
      dsimp only [compBeta]
      rw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app,
        NatTrans.comp_app, NatTrans.comp_app]
      rw (config := { transparency := .default }) [
        Functor.associator_inv_app, Category.id_comp,
        Functor.whiskerRight_app, Functor.associator_hom_app, Category.id_comp,
        Functor.whiskerLeft_app, Functor.associator_inv_app, Category.id_comp,
        Functor.whiskerRight_app,
        Functor.mapHomotopyCategoryCompIso, Quotient.natIsoLift_hom,
        Quotient.natTransLift_app, Functor.whiskerRight_app]
      rfl
    have h1 : (compIso f g).hom.app (DerivedCategory.Qh.obj (qR.obj X)) ≫
        (compBeta f g).app (qR.obj X) = εc.app (qR.obj X) := by
      dsimp only [compIso]
      rw (config := { transparency := .default }) [Functor.leftDerivedNatIso_hom, hfac,
        Iso.refl_hom, NatTrans.id_app, Category.comp_id]
    have h2 := congrArg (· ≫ DerivedCategory.Qh.map (qT.map (γC.inv.app X))) h1
    rw [hβ] at h2
    have hcancel : DerivedCategory.Qh.map (qT.map (γC.hom.app X)) ≫
        DerivedCategory.Qh.map (qT.map (γC.inv.app X)) = 𝟙 _ := by
      rw [← Functor.map_comp, ← Functor.map_comp, Iso.hom_inv_id_app,
        Functor.map_id, Functor.map_id]
    rw (config := { transparency := .default }) [Category.assoc, Category.assoc, Category.assoc,
      hcancel, Category.comp_id] at h2
    exact h2
  have twoCompat :
      ∀ {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
        [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
        {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
        [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
        {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
        {f f' : RingedToposMorphism R S}
        [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
        [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
        [(modulePullback R S f).Additive]
        [Functor.HasLeftDerivedFunctor
          ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
        [(modulePullback R S f').Additive]
        [Functor.HasLeftDerivedFunctor
          ((modulePullback R S f').mapHomotopyCategory (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
        (a : RingedToposMorphism.Iso f f')
        (X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ),
        (twoIso a).hom.app (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj X)) ≫
          (Functor.totalLeftDerivedCounit
            ((modulePullback R S f').mapHomotopyCategory (ComplexShape.up ℤ) ⋙
              DerivedCategory.Qh)
            DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).app
            ((HomotopyCategory.quotient _ _).obj X) =
        (Functor.totalLeftDerivedCounit
            ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
              DerivedCategory.Qh)
            DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).app
            ((HomotopyCategory.quotient _ _).obj X) ≫
          DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map
            ((NatIso.mapHomologicalComplex
              (modulePullbackTwoIso a)
              (ComplexShape.up ℤ)).hom.app X)) := by
    intro C _ J _ _ _ D _ K _ _ _ R S f f' _ _ _ _ _ _ a X
    dsimp only [twoIso]
    rw (config := { transparency := .default }) [
      Functor.leftDerivedNatIso_hom, Functor.leftDerivedNatTrans_app,
      Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
      NatIso.mapHomotopyCategory_hom_app]
    rfl
  exact ⟨hRight, hDerived, idIso, compIso, twoIso, idCompat, compCompat, twoCompat,
    fun f g h => derivedPullback_assoc_of_compat compIso twoIso compCompat twoCompat f g h,
    fun f => derivedPullback_units_of_compat idIso compIso twoIso idCompat compCompat twoCompat f⟩

end CategoryTheory.Sheaf
