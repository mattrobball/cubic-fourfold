module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.zero_ideal_is_closed_res
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import Mathlib.CategoryTheory.ObjectProperty.Kernels
import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion.api
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.zero_ideal_is_closed_immersion_fiber
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.zero_ideal_is_closed_immersion_repdata
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.zero_ideal_is_closed_iso

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The inclusion into the Deligne–Mumford stack `X` of the full sub-pseudofunctor cut out by the
zero-locus object property `P` of `locallyFreeSectionZero_isClosedSubstack` is a closed immersion of
stacks. -/
@[blueprint "locally_free_section_zero_inclusion_isClosedImmersion"]
theorem locallyFreeSectionZero_inclusion_isClosedImmersion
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
    letI := (modulePullback_zero_isClosedUnderMapObj hX _ _ (Abelian.image.ι sDual) :
      P.IsClosedUnderMapObj)
    ∀ (hstack : P.fullsubcategory.IsStack Scheme.fppfTopology),
      IsClosedImmersion (X := ⟨P.fullsubcategory,
        objectProperty_fullsubcategory_isGroupoid X P, hstack⟩) (Y := X) P.ι := by
  dsimp only
  intro hstack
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
  letI := modulePullback_zero_isClosedUnderMapObj hX _ _ (Abelian.image.ι sDual)
  apply (isClosedImmersion_iff_isRepresentableWith
    (X := ⟨P.fullsubcategory, objectProperty_fullsubcategory_isGroupoid X P, hstack⟩)
    (Y := X) P.ι).2
  apply (isRepresentableWith_iff P.ι).2
  refine ⟨fun T => objectProperty_fullsubcategory_isGroupoid X P T, fun T => X.isGroupoid T, ?_⟩
  intro T t
  obtain ⟨J, hJ⟩ := locallyFreeSectionZero_fiberRepresentation hX F hF s T t
  have hIso : P.IsClosedUnderIsomorphisms :=
    locallyFreeSectionZero_isClosedUnderIsomorphisms hX F hF s
  exact locallyFreeSectionZero_repData hX F hF s T t J hIso hJ

end HodgeAtoms.Stack
