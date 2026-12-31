module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.coherent_action_fibre_projection
public import HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_transport
public import HodgeAtoms.Nodes.def.chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.def.chow.stack_regular_closed_immersion_codimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient_public.edidinGrahamMixedQuotient
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient_public.torsorObject
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.Topology.AlexandrovDiscrete
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import TauCeti.RingTheory.Nagata
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square

import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.mixed_flat_regular
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.comparison
import HodgeAtoms.Nodes.«def».chow.coherent_action_fibre_projection.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.mixed_proper
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong.api
import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open HodgeAtoms.Nodes.def.stack_layer.slice_extension

universe u

variable {K : Type u} [Field K]

local notation "S" => Spec (CommRingCat.of K)
local notation "Point" => Over.mk (𝟙 S)
local notation "Tgrp" t => TauCeti.SplitTorus.groupScheme K (ULift (Fin t))
local notation "T" t => Grp.X (Tgrp t)
local notation "BT" t => quotientStackOver (T t) Point
local notation "hB" q => StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map q))


/-- Induced mixed-space morphism for a `T`-equivariant morphism between separated finite-type
Deligne–Mumford stacks, preserving properness, flat pure relative dimension, and representable
regular closed immersions together with 2-fibre product comparison. -/
@[blueprint "equivariant_chow_mixed_functoriality"]
theorem equivariantChow_mixedFunctoriality {t c : ℕ}
    (a : EdidinGrahamGoodPair (T t) c)
    (classifying : StackOver.Hom (hB a.quotient.hom) (BT t))
    (classifies : Nonempty
      ((classifying.left.app ⟨op a.quotient.left⟩).toFunctor.obj ⟨⟨𝟙 a.quotient.left⟩⟩ ≅
        (show (BT t).X.toSchPseudofunctor.obj ⟨op a.quotient.left⟩ from
          SliceExtension.mk a.quotient.hom a.torsorObject)))
    (X Y : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj (Tgrp t)) X.val)
    (D : CoherentGroupPresheafAction (yonedaGrp.obj (Tgrp t)) Y.val)
    (hX : IsSeparatedDMFiniteType (StackOver.ofSlice X.val X.property.1 X.property.2))
    (hY : IsSeparatedDMFiniteType (StackOver.ofSlice Y.val Y.property.1 Y.property.2))
    (f : A.action ⟶ D.action) :
    let qX := stackActionQuotientForget (Tgrp t) X A
    let qY := stackActionQuotientForget (Tgrp t) Y D
    let MX := edidinGrahamMixedQuotient (G := T t) (B := a.quotient) qX a.torsorObject
      classifying classifies
    let MY := edidinGrahamMixedQuotient (G := T t) (B := a.quotient) qY a.torsorObject
      classifying classifies
    let j := coherentActionUnderlyingMap (Tgrp t) X A Y D f
    let m : StackOver.Hom MX MY :=
      stackActionMixedQuotientMapAlong (Tgrp t) X A classifying Y D f
    IsSeparatedDMFiniteType MX ∧ IsSeparatedDMFiniteType MY ∧
      IsTwoCartesian m.left
        (StackOver.twoFibreProductFst qX classifying).left
        (StackOver.twoFibreProductFst qY classifying).left
        (stackActionQuotientMap (Tgrp t) X Y A D f).left ∧
      (∀ (hMX : IsSeparatedDMFiniteType MX) (hMY : IsSeparatedDMFiniteType MY),
        IsProperMorphismDMStacks hX hY j → IsProperMorphismDMStacks hMX hMY m) ∧
      (∀ d : ℕ, IsFlatMorphismDMStacks j.left → IsPureRelativeDimensionDMStacks j.left d →
        IsFlatMorphismDMStacks m.left ∧ IsPureRelativeDimensionDMStacks m.left d) ∧
      (∀ d : ℕ, IsStackRegularClosedImmersionOfCodimension d j.left →
        IsStackRegularClosedImmersionOfCodimension d m.left) ∧
      (∀ (Z W : FppfSliceStack S)
        (AZ : CoherentGroupPresheafAction (yonedaGrp.obj (Tgrp t)) Z.val)
        (AW : CoherentGroupPresheafAction (yonedaGrp.obj (Tgrp t)) W.val)
        (g : AZ.action ⟶ D.action)
        (α : AW.action ⟶ coherentActionTwoFibreProduct.{_, _, u, u + 1} (yonedaGrp.obj (Tgrp t)) g f)
        (_hFib : ∀ x, (α.app x).toFunctor.IsEquivalence)
        (d : ℕ) (_hReg : IsStackRegularClosedImmersionOfCodimension d j.left),
        let g_a := stackActionMixedQuotientMapAlong (Tgrp t) Z AZ classifying Y D g
        let p := stackActionMixedQuotientMapAlong (Tgrp t) W AW classifying Z AZ
          (coherentActionFibreProjection (yonedaGrp.obj (Tgrp t)) g f α)
        let π := StackOver.twoFibreProductFst g_a m
        (∀ U, ((StackOver.twoFibreProductFst π p).left.app U).toFunctor.IsEquivalence) ∧
        (∀ hπ : ∀ U, ((StackOver.twoFibreProductFst π p).left.app U).toFunctor.IsEquivalence,
          let e := StackOver.twoFibreProductTransport π p hπ
          e.left.IsFiberwiseEquiv ∧ IsProperStack e.left ∧
          (∃ comm : Pseudofunctor.StrongTrans.Modification (e.left.vcomp p.left) π.left,
            ∀ U, IsIso (comm.app U)))) ∧
      (∃ comm : Pseudofunctor.StrongTrans.Modification
        (m.left.vcomp (StackOver.twoFibreProductSnd qY classifying).left)
        (StackOver.twoFibreProductSnd qX classifying).left,
        ∀ x, IsIso (comm.app x)) := by
  intro qX qY MX MY j m
  obtain ⟨hMX, hMY, hflat, hreg⟩ :=
    equivariantChow_mixed_flat_regular a classifying classifies X Y A D hX hY f
  have hsq := stackActionMixedQuotientMapAlong_isTwoCartesian (Tgrp t) X A classifying Y D f
  refine ⟨hMX, hMY, hsq, ?_, hflat, hreg, ?_,
    stackActionMixedQuotientMapAlong_snd (Tgrp t) X A classifying Y D f⟩
  · intro hMX' hMY' hj
    exact isProperMorphismDMStacks_stackActionMixedQuotientMapAlong (Tgrp t) X A classifying Y D f
      hX hY hMX' hMY' hj
  · intro Z W AZ AW g α _hFib d _hReg
    have hquot : ∃ q : StackInGroupoids.Hom (stackActionQuotient (Tgrp t) W AW).X
        (stackActionQuotient (Tgrp t) X A).X,
        IsTwoCartesian q
          (stackActionQuotientMap (Tgrp t) W Z AW AZ
            (coherentActionFibreProjection (yonedaGrp.obj (Tgrp t)) g f α)).left
          (stackActionQuotientMap (Tgrp t) X Y A D f).left
          (stackActionQuotientMap (Tgrp t) Z Y AZ D g).left :=
      exists_isTwoCartesian_coherentActionFibreProjection (Tgrp t) Y Z X W D AZ A AW g f α _hFib
    have hm := ((isStackRegularClosedImmersionOfCodimension_iff d _).1 (hreg d _hReg)).1
    exact stackActionMixedQuotientMapAlong_comparison (Tgrp t) classifying X Y Z W A D AZ AW f g
      (coherentActionFibreProjection (yonedaGrp.obj (Tgrp t)) g f α) hquot hm

end HodgeAtoms.Stack
