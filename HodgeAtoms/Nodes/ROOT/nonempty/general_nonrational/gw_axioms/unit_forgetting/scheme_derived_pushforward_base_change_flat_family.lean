module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit
public import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.scheme_derived_base_change_is_iso_of_stacks
import Mathlib.Data.Fintype.Order
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import StacksFrontier.AlgebraicGeometry.BaseChange.TorIndependence.TorIndependentBaseChange
import StacksFrontier.AlgebraicGeometry.Intersection.ProductTorIndependence
import StacksFrontier.AlgebraicGeometry.Perfect.ProperFlatUntensoredBaseChange

public section

open CategoryTheory Opposite AlgebraicGeometry Limits

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

/-- For arbitrary `ρt` satisfying the two compatibilities, the square
`h' , ρt , ρ , h` is cartesian: it is the top square in the vertical pasting of
the pullback square of `p` and `t` with the pullback square of `ρ ≫ p` and `t`. -/
private theorem flatFamilyPullbackSquareIsPullback
    {S C C' T : AlgebraicGeometry.Scheme.{u}}
    (p : C ⟶ S) (ρ : C' ⟶ C) (t : T ⟶ S)
    (ρt : pullback (ρ ≫ p) t ⟶ pullback p t)
    (comm : CommSq (pullback.fst (ρ ≫ p) t) ρt ρ (pullback.fst p t))
    (hsnd : ρt ≫ pullback.snd p t = pullback.snd (ρ ≫ p) t) :
    IsPullback (pullback.fst (ρ ≫ p) t) ρt ρ (pullback.fst p t) := by
  have hlower : IsPullback (pullback.fst p t) (pullback.snd p t) p t :=
    IsPullback.of_hasPullback p t
  have hcomp : IsPullback (pullback.fst (ρ ≫ p) t) (ρt ≫ pullback.snd p t) (ρ ≫ p) t := by
    rw [hsnd]
    exact IsPullback.of_hasPullback (ρ ≫ p) t
  exact (IsPullback.paste_vert_iff hlower comm.w).mp hcomp

/-- The Stacks derived base-change comparison for the cartesian square above is
invertible at the structure sheaf: `ρ` is Tor-independent from the projection
`C ×_S T → C` because `p` and `ρ ≫ p` are flat, properness of `ρ` gives quasi-compact
and quasi-separated direct image, and the structure sheaf has quasi-coherent homology. -/
private theorem flatFamilyStacksDerivedBaseChangeIsIso
    {S C C' T : AlgebraicGeometry.Scheme.{u}}
    (p : C ⟶ S) (ρ : C' ⟶ C)
    [AlgebraicGeometry.Flat p]
    [AlgebraicGeometry.Flat (ρ ≫ p)]
    [AlgebraicGeometry.IsProper ρ]
    (t : T ⟶ S) (ρt : pullback (ρ ≫ p) t ⟶ pullback p t)
    (comm : CommSq (pullback.fst (ρ ≫ p) t) ρt ρ (pullback.fst p t))
    (hsnd : ρt ≫ pullback.snd p t = pullback.snd (ρ ≫ p) t) :
    IsIso (Stacks.Cohomology.DerivedBaseChange.derivedBaseChangeMap
      (pullback.fst (ρ ≫ p) t).toLRSHom.toShHom ρt.toLRSHom.toShHom
      ρ.toLRSHom.toShHom (pullback.fst p t).toLRSHom.toShHom
      (Stacks.AlgebraicGeometry.comp_toShHom_of_comm comm.w)
      (AlgebraicGeometry.Scheme.Modules.derivedStructureSheaf C')) := by
  have hcart := flatFamilyPullbackSquareIsPullback p ρ t ρt comm hsnd
  have htor : Stacks.AlgebraicGeometry.TorIndependent ρ (pullback.fst p t) :=
    (Stacks.AlgebraicGeometry.torIndependent_pullback_fst_of_flat t p ρ).symm
  have hE : ∀ n : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules (Stacks.structureSheafRing C'.toRingedSpace)) n).obj
        (AlgebraicGeometry.Scheme.Modules.derivedStructureSheaf C')).IsQuasicoherent := by
    intro n
    exact Stacks.AlgebraicGeometry.ProperFlatFibreEulerCharacteristic.isQuasicoherent_homology_singleFunctor
      (SheafOfModules.unit C'.ringCatSheaf) inferInstance n
  exact Stacks.AlgebraicGeometry.isIso_derivedBaseChangeMap_of_torIndependent hcart htor
    (AlgebraicGeometry.Scheme.Modules.derivedStructureSheaf C') hE

/-- The derived direct-image comparison at the structure sheaf is invertible in the
base-change square of a proper map `ρ : C' ⟶ C` between flat families over a base
scheme `S`, along an arbitrary `t : T ⟶ S`. The induced map `ρt` between the pulled-back
families is any map compatible with `ρ` and with the two projections to `T`. -/
@[blueprint "scheme_derived_pushforward_base_change_flat_family"]
theorem schemeDerivedPushforwardBaseChange_flatFamily
    {S C C' T : AlgebraicGeometry.Scheme.{u}}
    (p : C ⟶ S) (ρ : C' ⟶ C)
    [AlgebraicGeometry.Flat p]
    [AlgebraicGeometry.Flat (ρ ≫ p)]
    [AlgebraicGeometry.IsProper ρ]
    (t : T ⟶ S) (ρt : pullback (ρ ≫ p) t ⟶ pullback p t)
    (comm : CommSq (pullback.fst (ρ ≫ p) t) ρt ρ (pullback.fst p t))
    (hsnd : ρt ≫ pullback.snd p t = pullback.snd (ρ ≫ p) t) :
    IsIso ((AlgebraicGeometry.Scheme.Modules.derivedPushforwardBaseChange
      ρ ρt (pullback.fst p t) (pullback.fst (ρ ≫ p) t) comm).app
        (AlgebraicGeometry.Scheme.Modules.derivedStructureSheaf C')) := by
  obtain ⟨w⟩ := comm
  exact @schemeDerivedPushforwardBaseChange_isIso_of_stacks
    C C' (pullback p t) (pullback (ρ ≫ p) t)
    ρ (pullback.fst p t) (pullback.fst (ρ ≫ p) t) ρt w
    (AlgebraicGeometry.Scheme.Modules.derivedStructureSheaf C')
    (flatFamilyStacksDerivedBaseChangeIsIso p ρ t ρt ⟨w⟩ hsnd)

end HodgeAtoms
