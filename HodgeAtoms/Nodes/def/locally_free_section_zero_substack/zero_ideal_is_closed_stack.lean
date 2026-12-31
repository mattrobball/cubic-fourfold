module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.zero_ideal_is_closed_res
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.local_saturated_predicates
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.zero_ideal_is_closed_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.module_pullback_zero_isLocalObjectProperty
public import Mathlib.CategoryTheory.ObjectProperty.Kernels

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The full sub-pseudofunctor of the Deligne–Mumford stack `X` cut out by the zero-locus object
property `P` of `locallyFreeSectionZero_isClosedSubstack` is a stack for the fppf topology. -/
@[blueprint "locally_free_section_zero_fullsubcategory_isStack"]
theorem locallyFreeSectionZero_fullsubcategory_isStack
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
    P.fullsubcategory.IsStack Scheme.fppfTopology := by
  have hXstack : X.toSchPseudofunctor.IsStack Scheme.fppfTopology := X.isStack
  intro R sDual P
  haveI hMap : P.IsClosedUnderMapObj :=
    modulePullback_zero_isClosedUnderMapObj hX _ _ (Abelian.image.ι sDual)
  have hGrp : ∀ S : Scheme.{u}ᵒᵖ, IsGroupoid (X.toSchPseudofunctor.obj ⟨S⟩) := fun S =>
    X.isGroupoid S.unop
  haveI hIso : P.IsClosedUnderIsomorphisms :=
    locallyFreeSectionZero_isClosedUnderIsomorphisms hX F hF s
  rw [SmoothArtin.fullsubcategory_isStack_iff Scheme.fppfTopology hGrp P]
  exact modulePullback_zero_isLocalObjectProperty hX _ _ (Abelian.image.ι sDual)

end HodgeAtoms.Stack
