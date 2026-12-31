module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation
public import HodgeAtoms.Nodes.Concepts.marked_curve_infinitesimal_lifts
public import HodgeAtoms.Nodes.Concepts.scheme_section_cotangent_pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans
public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.Relative
public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.Functoriality
public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.CotangentSheafComparison
public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.BaseChange
import StacksFrontier.AlgebraicGeometry.Descent.QuasiCoherent.DifferentialSections
import HodgeAtoms.Nodes.Concepts.GwMarkedSectionCotangentLine.api
public import StacksFrontier.Topology.Sheaves.Modules.Differentials
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.marked_section_cotangent_line.scheme_section_cotangent_is_invertible
public import TauCeti.RingTheory.Derivation.TrivSqZeroExt
public import Mathlib.RingTheory.Kaehler.Basic
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.cotangent_base

import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation.unique

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TopologicalSpace
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open HodgeAtoms.Stack.MarkedCurveSections HodgeAtoms.Nodes.Concepts

namespace HodgeAtoms.Stack

universe u

variable {n : ℕ} 
    (hG : IsGroupoidValued (markedCurveStack.{u} n))
    (hS : (markedCurveStack.{u} n).IsStack Scheme.fppfTopology)

set_option quotPrecheck false in
local notation "Curves" => (⟨markedCurveStack n, hG, hS⟩ : StackInGroupoids)

set_option backward.isDefEq.respectTransparency false

/-- An augmented morphism of split extensions carries any functional to
a unique functional on the source test. -/
theorem markedLift_extend (L : StackFiniteLocallyFreeModule Curves) :
      let obj {R : CommRingCat.{u}} (x : Family n (Spec R)) :
          (markedCurveStack n).CoGrothendieck := ⟨Spec R, x⟩
      let sections {R : CommRingCat.{u}} (x : Family n (Spec R)) : ModuleCat.{u} R :=
        (ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj (L.carrier.val.obj (op (obj x)))
      letI {R : CommRingCat.{u}} (N : ModuleCat.{u} R) : Module (MulOpposite R) N :=
        Module.compHom N (RingEquiv.toOpposite R).symm.toRingHom
      letI {R : CommRingCat.{u}} (N : ModuleCat.{u} R) : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
          ∀ {R A : CommRingCat.{u}} (f : R ⟶ A) (x : Family n (Spec A)) (y : Family n (Spec R))
            (t : obj x ⟶ obj y) (_ht : t.base = Spec.map f)
            (N : ModuleCat.{u} R) (P : ModuleCat.{u} A) (g : TrivSqZeroExt R N →+* TrivSqZeroExt A P),
            (∀ r, g (TrivSqZeroExt.inl r) = TrivSqZeroExt.inl (f r)) →
            (∀ s, (g (TrivSqZeroExt.inr s)).fst = 0) →
            ∀ ω : sections y ⟶ N, ∃! ω' : sections x ⟶ P,
              ∀ a : sections y, ω' (L.carrier.val.map t.op a) = (g (TrivSqZeroExt.inr (ω a))).snd := by
  intro obj sections
  let {R : CommRingCat.{u}} (N : ModuleCat.{u} R) : Module (MulOpposite R) N :=
    Module.compHom N (RingEquiv.toOpposite R).symm.toRingHom
  let {R : CommRingCat.{u}} (N : ModuleCat.{u} R) : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
  intro R A f x y t ht N P g hl hr ω
  let b : sections y ⟶ (ModuleCat.restrictScalars f.hom).obj P :=
    ModuleCat.ofHom (X := sections y) (Y := (ModuleCat.restrictScalars f.hom).obj P)
      { toFun := fun a => (g (TrivSqZeroExt.inr (ω a))).snd
        map_add' := fun a b => by
          change (g (TrivSqZeroExt.inr (ω (a + b)))).snd = _
          rw [map_add ω.hom, TrivSqZeroExt.inr_add, map_add, TrivSqZeroExt.snd_add]
        map_smul' := fun r a => by
          change (g (TrivSqZeroExt.inr (ω (r • a)))).snd =
            f r • (g (TrivSqZeroExt.inr (ω a))).snd
          have he : g (TrivSqZeroExt.inr (ω a)) =
              TrivSqZeroExt.inr (g (TrivSqZeroExt.inr (ω a))).snd :=
            TrivSqZeroExt.ext (hr _) rfl
          rw [map_smul ω.hom, ← TrivSqZeroExt.inl_mul_inr, map_mul, hl]
          conv_lhs => rw [he, TrivSqZeroExt.inl_mul_inr]
          rfl }
  exact markedLift_carrier_extend L f x y t ht P b

end HodgeAtoms.Stack
