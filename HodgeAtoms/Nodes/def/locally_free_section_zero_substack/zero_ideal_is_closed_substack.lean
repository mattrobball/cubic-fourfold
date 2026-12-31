module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.zero_ideal_is_closed_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.zero_ideal_is_closed_stack
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.zero_ideal_is_closed_immersion
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_test_point_arrow_public.projectiveBundlePoint
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import Mathlib.CategoryTheory.ObjectProperty.Kernels

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For a finite locally free `O_X`-module `F` on the small étale site of a Deligne–Mumford
stack `X` and a section `s : O_X ⟶ F`, the object property on `X` requiring that the pullback
of the image ideal inclusion `im(s^∨) ↪ O_X` vanishes along a test-scheme morphism defines a
closed substack of `X`: it is closed under isomorphisms and restriction, its full
sub-pseudofunctor is an fppf stack, and its inclusion into `X` is a closed immersion of stacks. -/
@[blueprint "locally_free_section_zero_is_closed_substack"]
theorem locallyFreeSectionZero_isClosedSubstack
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (F : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (hF : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) F)
    (s : 𝟙_ (SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) ⟶ F) :
    let R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)
    let sDual : SheafOfModules.dual.{u + 1} F ⟶ SheafOfModules.unit.{u + 1} R :=
      (MonoidalClosed.pre s).app (𝟙_ (SheafOfModules.{u + 1} R)) ≫
        (MonoidalClosed.unitIsoSelf (X := SheafOfModules.unit.{u + 1} R)).hom
    let P : X.toSchPseudofunctor.ObjectProperty :=
      ⟨fun T x =>
        (Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
          (structureSheafCommRing (schemeStack T.as.unop).toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism
            (projectiveBundlePoint (⟨T.as.unop, x⟩ : X.toSchPseudofunctor.CoGrothendieck))
            hX (schemeStack_isDeligneMumford T.as.unop))).map
          (Abelian.image.ι sDual) = 0⟩
    ∃ (_iso : P.IsClosedUnderIsomorphisms) (_res : P.IsClosedUnderMapObj)
      (hstack : P.fullsubcategory.IsStack Scheme.fppfTopology),
      IsClosedImmersion (X := ⟨P.fullsubcategory,
        objectProperty_fullsubcategory_isGroupoid X P, hstack⟩) (Y := X) P.ι :=
  ⟨locallyFreeSectionZero_isClosedUnderIsomorphisms hX F hF s,
    modulePullback_zero_isClosedUnderMapObj hX _ _
      (Abelian.image.ι ((MonoidalClosed.pre s).app (𝟙_ (SheafOfModules.{u + 1}
        (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))) ≫
        (MonoidalClosed.unitIsoSelf (X := SheafOfModules.unit.{u + 1}
          (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))).hom)),
    locallyFreeSectionZero_fullsubcategory_isStack hX F hF s,
    locallyFreeSectionZero_inclusion_isClosedImmersion hX F hF s _⟩

end HodgeAtoms.Stack
