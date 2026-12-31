module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.substack_function_field_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stack_function_field_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.RingTheory.Nagata
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.induced_coarse_morphism

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The stack morphism from the whole source `S'` to `S̄'` induces a morphism of the
selected coarse spaces, compatible with the coarse maps up to modification. This is the
coarse-space part of `localization_normalization_function_field_pullback`. -/
@[blueprint "localization_normalization_coarse_map"]
theorem localizationNormalizationCoarseMap
    {K : Type u} [Field K] (Y : StackOver (Spec (CommRingCat.of K)))
    (W : IntegralClosedSubstack Y)
    (ν : normalizationDatum Y W)
    (Ybar : StackOver (Spec (CommRingCat.of K)))
    (Wbar : IntegralClosedSubstack Ybar)
    (νbar : normalizationDatum Ybar Wbar)
    (i : StackOver.Hom ν.source (νbar.sourceWhole.W.toStackOver νbar.source)) :
    ∃ c : (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).1 ⟶
        (selectedCoarseDenseAffineOpen νbar.source νbar.sourceWhole).1,
      Nonempty (Pseudofunctor.StrongTrans.Modification
        ((selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.1.left.vcomp
          (HodgeAtoms.Stack.ofPresheafHom c.left.hom))
        (((ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left.vcomp i.left).vcomp
          (selectedCoarseDenseAffineOpen νbar.source νbar.sourceWhole).2.1.left)) := by
  classical
  set a := selectedCoarseDenseAffineOpen ν.source ν.sourceWhole with ha
  set b := selectedCoarseDenseAffineOpen νbar.source νbar.sourceWhole with hb
  let q : (ν.sourceWhole.W.toStackOver ν.source).toOver ⟶
      (νbar.sourceWhole.W.toStackOver νbar.source).toOver :=
    ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W ≫ i
  have huniq := inducedCoarseMorphism (ν.sourceWhole.W.toStackOver ν.source)
    νbar.sourceWhole.W.toStack.toSchPseudofunctor
    a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2.1 a.1.left b.1.left
    a.2.1.left b.2.1.left a.2.2.2.2.2.2.2.1 q.left
  obtain ⟨f0, ⟨hmod0, -⟩⟩ := huniq
  have hw : f0 ≫ b.1.hom = a.1.hom := by
    have hBase := a.2.2.2.2.2.2.2.1.1 (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K)))
      (ν.sourceWhole.W.toStackOver ν.source).toBase
    have h1 : Nonempty (Pseudofunctor.StrongTrans.Modification
        (a.2.1.left.vcomp (HodgeAtoms.Stack.ofPresheafHom a.1.hom.hom))
        (ν.sourceWhole.W.toStackOver ν.source).toBase) := by
      have heq : a.2.1.left.vcomp
          (HodgeAtoms.Stack.ofPresheafHom a.1.hom.hom) =
          (ν.sourceWhole.W.toStackOver ν.source).toBase := Over.w a.2.1
      rw [heq]
      exact ⟨Pseudofunctor.StrongTrans.Modification.id _⟩
    have h2 : Nonempty (Pseudofunctor.StrongTrans.Modification
        (a.2.1.left.vcomp
          (HodgeAtoms.Stack.ofPresheafHom (f0 ≫ b.1.hom).hom))
        (ν.sourceWhole.W.toStackOver ν.source).toBase) := by
      have heq : a.2.1.left.vcomp
          (HodgeAtoms.Stack.ofPresheafHom (f0 ≫ b.1.hom).hom) =
          (ν.sourceWhole.W.toStackOver ν.source).toBase := by
        apply strongTrans_eq_of_pt
        intro T x
        obtain ⟨m⟩ := hmod0
        have hm : f0.hom.app (op T)
            (pt a.1.left.obj ((a.2.1.left.app ⟨op T⟩).toFunctor.obj x)) =
            pt b.1.left.obj ((b.2.1.left.app ⟨op T⟩).toFunctor.obj
              ((q.left.app ⟨op T⟩).toFunctor.obj x)) :=
          hom_eq b.1.left.obj ((m.app ⟨op T⟩).toNatTrans.app x)
        have hstep : b.1.hom.hom.app (op T) (f0.hom.app (op T)
            (pt a.1.left.obj ((a.2.1.left.app ⟨op T⟩).toFunctor.obj x))) =
            b.1.hom.hom.app (op T) (pt b.1.left.obj
              ((b.2.1.left.app ⟨op T⟩).toFunctor.obj ((q.left.app ⟨op T⟩).toFunctor.obj x))) :=
          congrArg (b.1.hom.hom.app (op T)) hm
        have hstrV := b.2.1.str_app T ((q.left.app ⟨op T⟩).toFunctor.obj x)
        have hstrW := StackOver.Hom.str_app q T x
        exact hstep.trans (hstrV.trans hstrW)
      rw [heq]
      exact ⟨Pseudofunctor.StrongTrans.Modification.id _⟩
    exact hBase.unique h2 h1
  refine ⟨Over.homMk f0 hw, ?_⟩
  exact hmod0

end HodgeAtoms.Stack
