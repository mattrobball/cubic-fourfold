module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
public import TauCeti.CategoryTheory.Monoidal.Closed.Functor
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.Topology.Sheaves.Abelian
public import TauCeti.AlgebraicGeometry.Modules.InternalHom.Quasicoherent
public import TauCeti.AlgebraicGeometry.Modules.Localization
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Sites.CommRingCat

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open MonoidalCategory MonoidalClosed
open Scheme.Modules (derivedStructureSheaf derivedPullbackStructureSheafIso)

namespace HodgeAtoms

set_option cleanup.letToHave false

universe u

attribute [local instance] HasDerivedCategory.standard









/-- Pullback of an internal-Hom dual, for a quasicoherent source, followed by the
structure-sheaf unit of pullback. -/
noncomputable def schemePullbackDualComparison
    {C C' : Scheme.{0}} (g' : C' ⟶ C) (V : C.Modules) [V.IsQuasicoherent] :
    (Scheme.Modules.pullback g').obj (SheafOfModules.dual V) ⟶
      SheafOfModules.dual ((Scheme.Modules.pullback g').obj V) :=
  ((AlgebraicGeometry.Scheme.Modules.pullback g').ihomComparison V).app (𝟙_ C.Modules) ≫
    (ihom ((Scheme.Modules.pullback g').obj V)).map
      (Scheme.Modules.pullbackObjUnitIso g').hom

/-- Underived pullback of `V^∨ ⊗ ω`, identified with `(g')^*V ^∨ ⊗ ω'` via the oplax
tensor comparison, the dual comparison, and a given isomorphism on `ω`. -/
noncomputable def schemeCoefficientPullback
    {C C' : Scheme.{0}} (g' : C' ⟶ C) (V : C.Modules) [V.IsQuasicoherent]
    (ω : C.Modules) (ω' : C'.Modules) (bω : (Scheme.Modules.pullback g').obj ω ⟶ ω') :
    (Scheme.Modules.pullback g').obj ((SheafOfModules.dual V) ⊗ ω) ⟶
      SheafOfModules.dual ((Scheme.Modules.pullback g').obj V) ⊗ ω' :=
  Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g') (SheafOfModules.dual V) ω ≫
    (schemePullbackDualComparison g' V ⊗ₘ bω)




















/- The tensor and unit comparisons are separate localization steps. -/












end HodgeAtoms
