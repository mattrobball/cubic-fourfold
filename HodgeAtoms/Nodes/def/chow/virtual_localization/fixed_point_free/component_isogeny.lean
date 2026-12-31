module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.IdentitySubgroup
public import TauCeti.AlgebraicGeometry.GroupScheme.Isogeny.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.Kernel
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.Topology.KrullDimension
import TauCeti.AlgebraicGeometry.GroupScheme.FaithfullyFlat
import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteOverFieldStalks
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.commutative
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.finite_kernel
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.infinite_identity_component
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.surjective

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open Stacks.AlgebraicGeometry (identityComponent)

namespace HodgeAtoms.Stack

universe u

/-- A finite étale kernel remains finite étale on the identity component.
The restricted map from an infinite group to a commutative integral curve
is therefore an isogeny with commutative source. -/
theorem isogeny_identityComponent_of_infinite {k : Type u} [Field k] [IsAlgClosed k]
    {G T : Grp (Over (Spec (.of k)))} [LocallyOfFiniteType G.X.hom] [CompactSpace G.X.left]
    [Infinite G.X.left] [IsCommMonObj T.X] [LocallyOfFiniteType T.X.hom]
    [CompactSpace T.X.left] [IrreducibleSpace T.X.left] [IsReduced T.X.left]
    (p : G ⟶ T) [IsFinite (kernel p).X.hom] [Etale (kernel p).X.hom]
    (hdim : topologicalKrullDim T.X.left ≤ 1) :
    IsCommMonObj (identityComponent k G).carrier.X ∧
      TauCeti.GroupScheme.IsIsogeny ((identityComponent k G).ι ≫ p) := by
  let C := (identityComponent k G).carrier
  let i : C ⟶ G := (identityComponent k G).ι
  let q : C ⟶ T := i ≫ p
  have hi : IsClosedImmersion i.hom.hom.left := (identityComponent k G).isClosedImmersion
  have hG : IsLocallyNoetherian G.X.left := LocallyOfFiniteType.isLocallyNoetherian G.X.hom
  have hflat : Flat i.hom.hom.left := Stacks.AlgebraicGeometry.identityComponent_flat k G
  have het : Etale i.hom.hom.left := Etale.of_formallyUnramified_of_flat _
  have hker : IsFinite (kernel q).X.hom ∧ Etale (kernel q).X.hom := by
    have h := TauCeti.GroupScheme.isPullback_kernel_left p
    have hq : IsPullback (kernel.ι q).hom.hom.left (kernel q).X.hom
        (i.hom.hom.left ≫ p.hom.hom.left) _ := TauCeti.GroupScheme.isPullback_kernel_left q
    have a := hq.of_bot' h
    have e := a.isoPullback_hom_snd
    have b := congrArg (fun f => f ≫ (kernel p).X.hom) e
    rw [IsPullback.lift_snd] at b
    rw [← b]
    constructor <;> infer_instance
  have hfin := hker.1
  have he := hker.2
  have hct : LocallyOfFiniteType C.X.hom := by rw [← Over.w i.hom.hom]; infer_instance
  have hc : CompactSpace C.X.left := QuasiCompact.compactSpace_of_compactSpace i.hom.hom.left
  have hg : GeometricallyIrreducible C.X.hom :=
    Stacks.AlgebraicGeometry.identityComponent_geometricallyIrreducible k G
  have hir : IrreducibleSpace C.X.left :=
    GeometricallyIrreducible.irreducibleSpace_of_subsingleton C.X.hom
  have hinf : Infinite C.X.left := infinite_identityComponent_of_infinite G
  have hprod : PreconnectedSpace (C.X ⊗ C.X).left := by
    rw [Over.tensorObj_left]
    infer_instance
  refine ⟨isCommMonObj_of_etale_kernel q, ?_⟩
  have hk : Finite (kernel q).X.left :=
    Stacks.AlgebraicGeometry.finite_of_isFinite_over_field k (kernel q).X.hom
  have hs := surjective_of_infinite_of_finite_kernel q hdim
  have ht : IsLocallyNoetherian T.X.left := LocallyOfFiniteType.isLocallyNoetherian T.X.hom
  have hf : LocallyOfFiniteType q.hom.hom.left := by
    have : LocallyOfFiniteType (q.hom.hom.left ≫ T.X.hom) := by rw [Over.w]; exact hct
    exact locallyOfFiniteType_of_comp _ T.X.hom
  have hfl := TauCeti.GroupScheme.flat_of_surjective_of_isAlgClosed q.hom.hom
  exact (TauCeti.GroupScheme.isIsogeny_iff q).mpr
    ⟨isFinite_of_fppf_of_isFinite_kernel q, hfl, hs⟩

end HodgeAtoms.Stack
