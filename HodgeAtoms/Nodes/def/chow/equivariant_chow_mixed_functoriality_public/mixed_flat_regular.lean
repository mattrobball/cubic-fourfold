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


import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.mixed_change
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.scheme_quotient_open_yoneda
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_properties
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_dm
import HodgeAtoms.Nodes.«def».stack_layer.closed_immersion_of_noetherian_affine_tests.stackAtlas_isLocallyNoetherian
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMap.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.scheme_stack_map_representable_flat

public section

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


/-- Separatedness, flatness and regularity of the mixed map. -/
theorem equivariantChow_mixed_flat_regular {t c : ℕ}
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
    let MX := StackOver.twoFibreProduct qX classifying
    let MY := StackOver.twoFibreProduct qY classifying
    let j := coherentActionUnderlyingMap (Tgrp t) X A Y D f
    let m : StackOver.Hom MX MY :=
      stackActionMixedQuotientMapAlong (Tgrp t) X A classifying Y D f
    IsSeparatedDMFiniteType MX ∧ IsSeparatedDMFiniteType MY ∧
      (∀ d : ℕ, IsFlatMorphismDMStacks j.left → IsPureRelativeDimensionDMStacks j.left d →
        IsFlatMorphismDMStacks m.left ∧ IsPureRelativeDimensionDMStacks m.left d) ∧
      (∀ d : ℕ, IsStackRegularClosedImmersionOfCodimension d j.left →
        IsStackRegularClosedImmersionOfCodimension d m.left) := by
  intro qX qY MX MY j m
  let B := a.quotient
  let P := a.torsorObject
  have := a.separated
  have := a.finiteType
  have := a.quasiCompact
  obtain ⟨κ⟩ := classifies
  obtain ⟨κ'⟩ := Classical.choose_spec (torsor_classifyingMap_exists (T t) B P)
  let c' := Classical.choose (torsor_classifyingMap_exists (T t) B P)
  let θ := strongTrans_iso_of_schemeStack B
    (show (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map B.hom))).X.toSchPseudofunctor ⟶
      (BT t).X.toSchPseudofunctor from c'.left)
    (show (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map B.hom))).X.toSchPseudofunctor ⟶
      (BT t).X.toSchPseudofunctor from classifying.left)
    (κ' ≪≫ κ.symm)
  obtain ⟨d, e, hd, he, i, hi⟩ := exists_equiv_stackActionMixedQuotientMapAlong (Tgrp t) X A
    classifying c' θ Y D f
  have h₂ : IsSeparatedDMFiniteType (stackActionMixedQuotient (Tgrp t) X A B P) :=
    have h := stackActionMixedQuotient_isSeparatedFiniteTypeDM (k := K) rfl (Tgrp t) X A B P hX
    ⟨⟨h.1.1, h.1.2⟩, h.2.1, h.2.2⟩
  have h₂N : IsSeparatedDMFiniteType (stackActionMixedQuotient (Tgrp t) Y D B P) :=
    have h := stackActionMixedQuotient_isSeparatedFiniteTypeDM (k := K) rfl (Tgrp t) Y D B P hY
    ⟨⟨h.1.1, h.1.2⟩, h.2.1, h.2.2⟩
  let m₂ := stackActionMixedQuotientMap (Tgrp t) X A B P Y D f
  have i₂ : ∃ i : Pseudofunctor.StrongTrans.Modification (d.vcomp m.left)
      (Pseudofunctor.StrongTrans.vcomp m₂.left e.left), ∀ U, IsIso (i.app U) := by
    have h : m₂ = stackActionMixedQuotientMapAlong (Tgrp t) X A c' Y D f :=
      stackActionMixedQuotientMap_eq (Tgrp t) X A B P Y D f
    rw [h]
    exact ⟨i, hi⟩
  obtain ⟨i₂, hi₂⟩ := i₂
  have props := stackActionMixedQuotientMap_properties (Tgrp t) X Y A D f B P
  obtain ⟨hMX, hMY, hflat⟩ := flat_pure_of_equiv m m₂ d hd e he i₂ hi₂ h₂ h₂N
  refine ⟨hMX, hMY, fun n hf hp => ?_, fun n hr => ?_⟩
  · obtain ⟨hf₂, hp₂⟩ := props.2.1 n hf hp
    exact hflat n hf₂ hp₂
  · have hp : IsRepresentableWith (HoldsViaSome @Flat)
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase
          (HodgeAtoms.schemeStackMap P.E.hom)) := by
      have : Flat P.E.hom := inferInstance
      exact isRepresentableWith_fst_of_isTwoCartesian
        (stackTwoFibreProductCartesianCell_isTwoCartesian
          (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase
          (HodgeAtoms.schemeStackMap P.E.hom))
        (schemeStackMap_representableFlat P.E.hom)
    have hNoeth : ∀ a : SmoothAtlas
        (stackActionMixedQuotient (Tgrp t) Y D B P).X.toSchPseudofunctor,
        IsLocallyNoetherian a.U := by
      intro a
      obtain ⟨hAlg, a₀, -, hlft⟩ :=
        (dmFiniteTypeProperStacks_isFiniteTypeStack_iff _).1 h₂N.2.2
      have hloc := (dmFiniteTypeProperStacks_isLocallyOfFiniteTypeStack_iff _).2 ⟨hAlg, a₀, hlft⟩
      exact stackAtlas_isLocallyNoetherian a
        ((finite_type_atlas_criterion _ hAlg).1.2 hloc a)
    exact regularClosedImmersion_of_equiv m.left m₂.left d hd e.left he i₂ hi₂ n
      (props.2.2.2 hp hNoeth n hr)

end HodgeAtoms.Stack
