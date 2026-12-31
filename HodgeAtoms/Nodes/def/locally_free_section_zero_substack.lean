module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.zero_ideal_is_closed_substack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets_public.ClosedSubstack

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The zero substack `Z_X(s)` of a section `s : O_X ⟶ F` of a finite locally free `O_X`-module
`F` on the small étale site of a Deligne–Mumford stack `X`: the closed substack cut out by the
image ideal `im(s^∨ : F^∨ ⟶ O_X)` of the dual evaluation map, whose objects over a test scheme
`T` are those `x : T ⟶ X` along which the pulled-back image ideal inclusion `im(s^∨) ↪ O_X`
vanishes (equivalently, `x^* s = 0`). -/
@[blueprint "def.locally_free_section_zero_substack"]
def locallyFreeSectionZeroSubstack
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (F : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (hF : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) F)
    (s : 𝟙_ (SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) ⟶ F) :
    ClosedSubstack X :=
  let P : X.toSchPseudofunctor.ObjectProperty := ⟨fun T x =>
    let R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)
    let sDual : SheafOfModules.dual.{u + 1} F ⟶ SheafOfModules.unit.{u + 1} R :=
      (MonoidalClosed.pre s).app (𝟙_ (SheafOfModules.{u + 1} R)) ≫
        (MonoidalClosed.unitIsoSelf (X := SheafOfModules.unit.{u + 1} R)).hom
    (Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing (schemeStack T.as.unop).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism
        (projectiveBundlePoint (⟨T.as.unop, x⟩ : X.toSchPseudofunctor.CoGrothendieck))
        hX (schemeStack_isDeligneMumford T.as.unop))).map
      (Abelian.image.ι sDual) = 0⟩
  have h := locallyFreeSectionZero_isClosedSubstack hX F hF s
  ClosedSubstack.mk P h.choose h.choose_spec.choose h.choose_spec.choose_spec.choose
    h.choose_spec.choose_spec.choose_spec

/-- Membership in the zero substack `Z_X(s)`: an object over a test scheme `T` lies in
`Z_X(s)` if and only if the module pullback of the image ideal inclusion of the dual
evaluation morphism of `s` along the induced small étale ringed-topos morphism vanishes. -/
theorem locallyFreeSectionZeroSubstack_objects_prop
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (F : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (hF : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) F)
    (s : 𝟙_ (SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) ⟶ F)
    (T : Scheme.{u}) (x : X.toSchPseudofunctor.obj (.mk (Opposite.op T))) :
    (locallyFreeSectionZeroSubstack hX F hF s).objects.prop (.mk (Opposite.op T)) x ↔
      (Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism
          (projectiveBundlePoint (⟨T, x⟩ : X.toSchPseudofunctor.CoGrothendieck))
          hX (schemeStack_isDeligneMumford T))).map
        (Abelian.image.ι ((MonoidalClosed.pre s).app
            (𝟙_ (SheafOfModules.{u + 1}
              (TauCeti.SheafOfModules.ringCatSheaf
                (structureSheafCommRing X.toSchPseudofunctor)))) ≫
          (MonoidalClosed.unitIsoSelf
            (X := SheafOfModules.unit.{u + 1}
              (TauCeti.SheafOfModules.ringCatSheaf
                (structureSheafCommRing X.toSchPseudofunctor)))).hom)) = 0 :=
  Iff.rfl

end HodgeAtoms.Stack
