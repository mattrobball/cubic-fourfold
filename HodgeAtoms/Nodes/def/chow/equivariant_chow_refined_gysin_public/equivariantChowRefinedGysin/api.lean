module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_refined_gysin_public.equivariantChowRefinedGysin
import all HodgeAtoms.Nodes.«def».chow.equivariant_chow_refined_gysin_public.equivariantChowRefinedGysin
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.equivariantChow_mixedFunctoriality

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- Evaluation of the equivariant refined Gysin map at a stable pair is, up to
reindexing, the mixed refined Gysin map of the evaluation at the source pair. -/
theorem equivariantChowRefinedGysinAtStablePair_eval (Y' Y Z W : AffineEquivariantDMStack k r)
    (j : Y'.action.action ⟶ Y.action.action) (g : Z.action.action ⟶ Y.action.action) (d : ℕ)
    (hj : IsStackRegularClosedImmersionOfCodimension d
      (coherentActionUnderlyingMap Tgrp Y'.stack Y'.action Y.stack Y.action j).left)
    (α : W.action.action ⟶ coherentActionTwoFibreProduct.{_, _, u, u + 1} (yonedaGrp.obj Tgrp) g j)
    (hFib : ∀ x, (α.app x).toFunctor.IsEquivalence) (i : ℤ)
    (hZ : Nonempty (GeometricPoint Z.toStackOver.X))
    (hW : Nonempty (GeometricPoint W.toStackOver.X))
    (aZ : EdidinGrahamStablePair (K := k) r i Z.toStackOver.chowDimension)
    (stable : W.toStackOver.chowDimension - (i - (d : ℤ)) < (aZ.codim : ℤ))
    (z : EquivariantChowGroup Z i) :
    equivariantChowEval W (i - (d : ℤ)) hW ⟨aZ.codim, stable, aZ.pair, aZ.classifying, aZ.classifies⟩
        (equivariantChowRefinedGysinAtStablePair Y' Y Z W j g d hj α hFib i hZ hW aZ stable z) =
      rationalChowReindex
        (show i + (aZ.pair.dimension : ℤ) - (r : ℤ) - (d : ℤ) =
          i - (d : ℤ) + (aZ.pair.dimension : ℤ) - (r : ℤ) by ring)
        (equivariantChowMixedRefinedGysin Y' Y Z W j g d hj α hFib i aZ
          (i + aZ.pair.dimension - r) (equivariantChowEval Z i hZ aZ z)) := by
  unfold equivariantChowRefinedGysinAtStablePair
  exact LinearEquiv.apply_symm_apply _ _

/-- A modification whose components are isomorphisms is an isomorphism. -/
theorem nonempty_iso_of_modification_isIso {B C : Type*} [CategoryTheory.Bicategory B]
    [CategoryTheory.Bicategory C] {F G : CategoryTheory.Pseudofunctor B C} {eta theta : F ⟶ G}
    (comm : CategoryTheory.Pseudofunctor.StrongTrans.Modification eta theta)
    (hcomm : ∀ a, CategoryTheory.IsIso (comm.app a)) : Nonempty (eta ≅ theta) :=
  ⟨CategoryTheory.Pseudofunctor.StrongTrans.isoMk
    (fun a => @asIso _ _ _ _ (comm.app a) (hcomm a)) (fun {a b} f => comm.naturality f)⟩

/-- The degree formula for the mixed equivariant refined Gysin map, for any choice of the
transport facts for the canonical mixed square. -/
theorem equivariantChowMixedRefinedGysin_eq_degree_of_facts (Y' Y Z W : AffineEquivariantDMStack k r)
    (j : Y'.action.action ⟶ Y.action.action) (g : Z.action.action ⟶ Y.action.action) (d : ℕ)
    (hj : IsStackRegularClosedImmersionOfCodimension d
      (coherentActionUnderlyingMap Tgrp Y'.stack Y'.action Y.stack Y.action j).left)
    (α : W.action.action ⟶ coherentActionTwoFibreProduct.{_, _, u, u + 1} (yonedaGrp.obj Tgrp) g j)
    (hFib : ∀ x, (α.app x).toFunctor.IsEquivalence) (i : ℤ)
    (aZ : EdidinGrahamStablePair (K := k) r i Z.toStackOver.chowDimension)
    (hMixed : RefinedGysinTransportFacts
      (equivariantChowMixedGysinMaps Y' Y Z W j g α aZ).1
      (equivariantChowMixedGysinMaps Y' Y Z W j g α aZ).2.1
      (equivariantChowMixedGysinMaps Y' Y Z W j g α aZ).2.2 d)
    (degree : ℤ) :
    equivariantChowMixedRefinedGysin Y' Y Z W j g d hj α hFib i aZ degree =
      (chowProperPushforward k (degree - (d : ℤ)) hMixed.productDM hMixed.transportedDM
        (StackOver.twoFibreProductTransport
          (StackOver.twoFibreProductFst
            (equivariantChowMixedGysinMaps Y' Y Z W j g α aZ).2.1
            (equivariantChowMixedGysinMaps Y' Y Z W j g α aZ).1)
          (equivariantChowMixedGysinMaps Y' Y Z W j g α aZ).2.2
          hMixed.projectionEquiv) hMixed.proper).comp
        (refinedGysin hMixed.immersionSourceDM hMixed.immersionTargetDM hMixed.testDM
          (equivariantChowMixedGysinMaps Y' Y Z W j g α aZ).1
          (equivariantChowMixedGysinMaps Y' Y Z W j g α aZ).2.1 d hMixed.regular degree) := by
  unfold equivariantChowMixedRefinedGysin refinedGysinProperTransport
  rfl

/-- The third component of the canonical mixed Gysin maps is the mixed map of the fibre
projection of the specified equivariant fibre product. -/
theorem equivariantChowMixedGysinMaps_snd_snd (Y' Y Z W : AffineEquivariantDMStack k r)
    (j : Y'.action.action ⟶ Y.action.action) (g : Z.action.action ⟶ Y.action.action)
    (α : W.action.action ⟶ coherentActionTwoFibreProduct.{_, _, u, u + 1} (yonedaGrp.obj Tgrp) g j)
    {i : ℤ} (aZ : EdidinGrahamStablePair (K := k) r i Z.toStackOver.chowDimension) :
    (equivariantChowMixedGysinMaps Y' Y Z W j g α aZ).2.2 =
      stackActionMixedQuotientMapAlong Tgrp W.stack W.action aZ.classifying Z.stack Z.action
        (coherentActionFibreProjection (yonedaGrp.obj Tgrp) g j α) := by
  unfold equivariantChowMixedGysinMaps
  rfl

/-- The mixed equivariant refined Gysin map depends on the source stable pair only through its
approximation and classifying map. -/
theorem equivariantChowMixedRefinedGysin_congr (Y' Y Z W : AffineEquivariantDMStack k r)
    (j : Y'.action.action ⟶ Y.action.action) (g : Z.action.action ⟶ Y.action.action) (d : ℕ)
    (hj : IsStackRegularClosedImmersionOfCodimension d
      (coherentActionUnderlyingMap Tgrp Y'.stack Y'.action Y.stack Y.action j).left)
    (α : W.action.action ⟶ coherentActionTwoFibreProduct.{_, _, u, u + 1} (yonedaGrp.obj Tgrp) g j)
    (hFib : ∀ x, (α.app x).toFunctor.IsEquivalence) (i i' : ℤ)
    (aZ : EdidinGrahamStablePair (K := k) r i Z.toStackOver.chowDimension)
    (stable : Z.toStackOver.chowDimension - i' < (aZ.codim : ℤ))
    (degree : ℤ) :
    equivariantChowMixedRefinedGysin Y' Y Z W j g d hj α hFib i'
        ⟨aZ.codim, stable, aZ.pair, aZ.classifying, aZ.classifies⟩ degree =
      equivariantChowMixedRefinedGysin Y' Y Z W j g d hj α hFib i aZ degree := by
  rfl

/-- The mixed equivariant refined Gysin map is ordinary refined Gysin for the mixed square
followed by proper pushforward along a map from the fibre product to the mixed space of the
equivariant fibre product, compatible with the projections. -/
theorem equivariantChowMixedRefinedGysin_eq (Y' Y Z W : AffineEquivariantDMStack k r)
    (j : Y'.action.action ⟶ Y.action.action) (g : Z.action.action ⟶ Y.action.action) (d : ℕ)
    (hj : IsStackRegularClosedImmersionOfCodimension d
      (coherentActionUnderlyingMap Tgrp Y'.stack Y'.action Y.stack Y.action j).left)
    (α : W.action.action ⟶ coherentActionTwoFibreProduct.{_, _, u, u + 1} (yonedaGrp.obj Tgrp) g j)
    (hFib : ∀ x, (α.app x).toFunctor.IsEquivalence) (i : ℤ)
    (aZ : EdidinGrahamStablePair (K := k) r i Z.toStackOver.chowDimension) :
    let maps := equivariantChowMixedGysinMaps Y' Y Z W j g α aZ
    ∃ (hY' : IsSeparatedDMFiniteType
          (aZ.mixed (stackActionQuotientForget Tgrp Y'.stack Y'.action)))
      (hY : IsSeparatedDMFiniteType (aZ.mixed (stackActionQuotientForget Tgrp Y.stack Y.action)))
      (hZ : IsSeparatedDMFiniteType (aZ.mixed (stackActionQuotientForget Tgrp Z.stack Z.action)))
      (hReg : IsStackRegularClosedImmersionOfCodimension d maps.1.left)
      (hP : IsSeparatedDMFiniteType (StackOver.twoFibreProduct maps.2.1 maps.1))
      (hW : IsSeparatedDMFiniteType (aZ.mixed (stackActionQuotientForget Tgrp W.stack W.action)))
      (e : StackOver.Hom (StackOver.twoFibreProduct maps.2.1 maps.1)
        (aZ.mixed (stackActionQuotientForget Tgrp W.stack W.action)))
      (he : IsProperMorphismDMStacks hP hW e),
      Nonempty (@Iso
        ((StackOver.twoFibreProduct maps.2.1 maps.1).X.toSchPseudofunctor ⟶
          (aZ.mixed (stackActionQuotientForget Tgrp Z.stack Z.action)).X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (e.left.vcomp maps.2.2.left)
        (StackOver.twoFibreProductFst maps.2.1 maps.1).left) ∧
      ∀ degree : ℤ, equivariantChowMixedRefinedGysin Y' Y Z W j g d hj α hFib i aZ degree =
        (chowProperPushforward k (degree - (d : ℤ)) hP hW e he).comp
          (refinedGysin hY' hY hZ maps.1 maps.2.1 d hReg degree) := by
  intro maps
  have hMixed := equivariantChowMixedGysinMaps_properties Y' Y Z W j g d hj α hFib i aZ
  obtain ⟨-, -, -, -, -, -, hFibre, -⟩ :=
    equivariantChow_mixedFunctoriality aZ.pair aZ.classifying aZ.classifies
      Y'.stack Y.stack Y'.action Y.action Y'.isDM Y.isDM j
  obtain ⟨-, hClause⟩ := hFibre Z.stack W.stack Z.action W.action g α hFib d hj
  obtain ⟨-, -, comm, hcomm⟩ := hClause hMixed.projectionEquiv
  refine ⟨hMixed.immersionSourceDM, hMixed.immersionTargetDM, hMixed.testDM, hMixed.regular,
    hMixed.productDM, hMixed.transportedDM,
    StackOver.twoFibreProductTransport
      (StackOver.twoFibreProductFst maps.2.1 maps.1) maps.2.2 hMixed.projectionEquiv,
    hMixed.proper, ?_, fun degree =>
      equivariantChowMixedRefinedGysin_eq_degree_of_facts Y' Y Z W j g d hj α hFib i aZ
        hMixed degree⟩
  exact nonempty_iso_of_modification_isIso comm hcomm

theorem equivariantChowRefinedGysin_exists_stablePair (Y' Y Z W : AffineEquivariantDMStack k r)
    (j : Y'.action.action ⟶ Y.action.action)
    (g : Z.action.action ⟶ Y.action.action)
    (d : ℕ)
    (hj : IsStackRegularClosedImmersionOfCodimension d
      (coherentActionUnderlyingMap Tgrp Y'.stack Y'.action Y.stack Y.action j).left)
    (α : W.action.action ⟶ coherentActionTwoFibreProduct.{_, _, u, u + 1} (yonedaGrp.obj Tgrp) g j)
    (hFib : ∀ x, (α.app x).toFunctor.IsEquivalence)
    (i : ℤ)
    (hZ : Nonempty (GeometricPoint Z.toStackOver.X))
    (hW : Nonempty (GeometricPoint W.toStackOver.X))
    : ∃ (aZ : EdidinGrahamStablePair (K := k) r i Z.toStackOver.chowDimension)
    (stable : W.toStackOver.chowDimension - (i - (d : ℤ)) < (aZ.codim : ℤ)),
    equivariantChowRefinedGysin Y' Y Z W j g d hj α hFib i =
      equivariantChowRefinedGysinAtStablePair Y' Y Z W j g d hj α hFib i hZ hW aZ stable := by
  classical
  unfold equivariantChowRefinedGysin
  rw [dite_eq_left hZ, dite_eq_left hW]
  exact ⟨_, _, rfl⟩

end HodgeAtoms.Stack
