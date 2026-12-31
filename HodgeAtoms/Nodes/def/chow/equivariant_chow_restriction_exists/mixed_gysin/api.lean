module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_refined_gysin_public.equivariantChowRefinedGysin
import all HodgeAtoms.Nodes.«def».chow.equivariant_chow_refined_gysin_public.equivariantChowRefinedGysin
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.equivariantChow_mixedFunctoriality

import HodgeAtoms.Nodes.«def».chow.equivariant_chow_refined_gysin_public.equivariantChowRefinedGysin.api

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- The mixed Gysin transport may be chosen to be a fibrewise equivalence
over the test, for the explicit mixed maps. -/
theorem equivariantChowMixedRefinedGysin_equiv (Y' Y Z W : AffineEquivariantDMStack k r)
    (j : Y'.action.action ⟶ Y.action.action) (g : Z.action.action ⟶ Y.action.action) (d : ℕ)
    (hj : IsStackRegularClosedImmersionOfCodimension d
      (coherentActionUnderlyingMap Tgrp Y'.stack Y'.action Y.stack Y.action j).left)
    (α : W.action.action ⟶ coherentActionTwoFibreProduct.{_, _, u, u + 1} (yonedaGrp.obj Tgrp) g j)
    (hFib : ∀ x, (α.app x).toFunctor.IsEquivalence) (i : ℤ)
    (aZ : EdidinGrahamStablePair (K := k) r i Z.toStackOver.chowDimension) :
    let J := stackActionMixedQuotientMapAlong Tgrp Y'.stack Y'.action aZ.classifying Y.stack Y.action j
    let G := stackActionMixedQuotientMapAlong Tgrp Z.stack Z.action aZ.classifying Y.stack Y.action g
    let P := stackActionMixedQuotientMapAlong Tgrp W.stack W.action aZ.classifying Z.stack Z.action
      (coherentActionFibreProjection (yonedaGrp.obj Tgrp) g j α)
    ∃ (hY' : IsSeparatedDMFiniteType
          (aZ.mixed (stackActionQuotientForget Tgrp Y'.stack Y'.action)))
      (hY : IsSeparatedDMFiniteType (aZ.mixed (stackActionQuotientForget Tgrp Y.stack Y.action)))
      (hZ : IsSeparatedDMFiniteType (aZ.mixed (stackActionQuotientForget Tgrp Z.stack Z.action)))
      (hReg : IsStackRegularClosedImmersionOfCodimension d J.left)
      (hP : IsSeparatedDMFiniteType (StackOver.twoFibreProduct G J))
      (hW : IsSeparatedDMFiniteType (aZ.mixed (stackActionQuotientForget Tgrp W.stack W.action)))
      (e : StackOver.Hom (StackOver.twoFibreProduct G J)
        (aZ.mixed (stackActionQuotientForget Tgrp W.stack W.action)))
      (he : IsProperMorphismDMStacks hP hW e),
      e.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso
        ((StackOver.twoFibreProduct G J).X.toSchPseudofunctor ⟶
          (aZ.mixed (stackActionQuotientForget Tgrp Z.stack Z.action)).X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (e.left.vcomp P.left)
        (StackOver.twoFibreProductFst G J).left) ∧
      ∀ degree : ℤ, equivariantChowMixedRefinedGysin Y' Y Z W j g d hj α hFib i aZ degree =
        (chowProperPushforward k (degree - (d : ℤ)) hP hW e he).comp
          (refinedGysin hY' hY hZ J G d hReg degree) := by
  intro J G P
  have hMixed := equivariantChowMixedGysinMaps_properties Y' Y Z W j g d hj α hFib i aZ
  obtain ⟨-, -, -, -, -, -, hFibre, -⟩ :=
    equivariantChow_mixedFunctoriality aZ.pair aZ.classifying aZ.classifies
      Y'.stack Y.stack Y'.action Y.action Y'.isDM Y.isDM j
  obtain ⟨-, hClause⟩ := hFibre Z.stack W.stack Z.action W.action g α hFib d hj
  obtain ⟨he, -, comm, hcomm⟩ := hClause hMixed.projectionEquiv
  refine ⟨hMixed.immersionSourceDM, hMixed.immersionTargetDM, hMixed.testDM, hMixed.regular,
    hMixed.productDM, hMixed.transportedDM,
    StackOver.twoFibreProductTransport
      (StackOver.twoFibreProductFst G J) P hMixed.projectionEquiv,
    hMixed.proper, he, ?_, fun degree =>
      equivariantChowMixedRefinedGysin_eq_degree_of_facts Y' Y Z W j g d hj α hFib i aZ
        hMixed degree⟩
  exact nonempty_iso_of_modification_isIso comm hcomm

end HodgeAtoms.Stack
