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

import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.lift_forward
import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.lift_backward
import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.schematic_equivalence
import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.restrict_lift
import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.arrow_comp
import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.extend_split
import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation.api

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TopologicalSpace
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open HodgeAtoms.Stack.MarkedCurveSections HodgeAtoms.Nodes.Concepts

namespace HodgeAtoms.Stack

universe u

variable {n : ℕ} (i : Fin n)
    (hG : IsGroupoidValued (markedCurveStack.{u} n))
    (hS : (markedCurveStack.{u} n).IsStack Scheme.fppfTopology)

set_option quotPrecheck false in
local notation "Curves" => (⟨markedCurveStack n, hG, hS⟩ : StackInGroupoids)

set_option backward.isDefEq.respectTransparency false in
/-- Compatible schematic cotangent comparisons identify affine linear maps with lifts. -/
@[blueprint "HodgeAtoms.Stack.prestableMarkedCotangentRepresentation_of_charts"]
theorem prestableMarkedCotangentRepresentation_of_charts
    (L : StackFiniteLocallyFreeModule Curves)
    (hrank : ∀ x, ∀ t : x.base, FiniteLocallyFreeSheaf.rank (L.pullback x) t = 1)
    (hcharts : (∃ α : ∀ (x : (markedCurveStack.{u} n).CoGrothendieck)
          (P : PointedPrestableFamily x.base n)
          (e : (familyOf x.fiber).space.left.obj ≅ yoneda.obj P.total),
          e.hom ≫ yoneda.map P.toBase = (familyOf x.fiber).space.hom.hom →
          (∀ j, yoneda.map (P.marking j) ≫ e.inv = ((familyOf x.fiber).marking j).hom) →
          ((L.pullback x).obj ≅ gwMarkedSectionCotangentLine.{u} P.toBase (P.marking i)),
        ∀ (x y : (markedCurveStack.{u} n).CoGrothendieck) (t : x ⟶ y)
          (P : PointedPrestableFamily x.base n)
          (e : (familyOf x.fiber).space.left.obj ≅ yoneda.obj P.total)
          (heBase : e.hom ≫ yoneda.map P.toBase = (familyOf x.fiber).space.hom.hom)
          (heMark : ∀ j, yoneda.map (P.marking j) ≫ e.inv = ((familyOf x.fiber).marking j).hom)
          (Q : PointedPrestableFamily y.base n)
          (e' : (familyOf y.fiber).space.left.obj ≅ yoneda.obj Q.total)
          (he'Base : e'.hom ≫ yoneda.map Q.toBase = (familyOf y.fiber).space.hom.hom)
          (he'Mark : ∀ j, yoneda.map (Q.marking j) ≫ e'.inv = ((familyOf y.fiber).marking j).hom)
          (φ : P.total ⟶ Q.total),
          e.hom ≫ yoneda.map φ =
            (familyHom t.fiber).left.hom ≫
              pullback.fst (familyOf y.fiber).space.hom.hom (AlgSpace.ofScheme.map t.base).hom ≫
              e'.hom →
          ∀ (hπ : φ ≫ Q.toBase = P.toBase ≫ t.base)
            (hσ : P.marking i ≫ φ = t.base ≫ Q.marking i),
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj t.base (L.pullback y)).symm ≫
            (stackFiniteLocallyFree_trans L t).hom.hom ≫ (α x P e heBase heMark).hom =
            (Scheme.Modules.pullback t.base).map (α y Q e' he'Base he'Mark).hom ≫
              schemeSectionCotangentPullback Q.toBase (Q.marking i) P.toBase (P.marking i)
                t.base φ t.base hπ hσ)) :
    IsPrestableMarkedCotangentRepresentation i hG hS L := by
  apply (isPrestableMarkedCotangentRepresentation_iff i hG hS).mpr
  intro obj sections
  let {R : CommRingCat.{u}} (N : ModuleCat.{u} R) : Module (MulOpposite R) N :=
    Module.compHom N (RingEquiv.toOpposite R).symm.toRingHom
  let {R : CommRingCat.{u}} (N : ModuleCat.{u} R) : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
  obtain ⟨E, hE⟩ := markedLift_schematic i hG hS L hcharts
  have fw := markedLift_forward i hG hS L E hE
  have bw := markedLift_backward i hG hS L E hE
  let e (R : CommRingCat.{u}) (y : Family n (Spec R)) (N : ModuleCat.{u} R) :
      (sections y ⟶ N) ≃ markedCurveInfinitesimalLifts (familyOf y) i N :=
    { toFun := fun ω => (fw R y N ω).choose
      invFun := fun v => (bw R y N v).choose
      left_inv := fun ω => (bw R y N _).choose_eq_iff.mpr (fw R y N ω).choose_spec.1
      right_inv := fun v => (fw R y N _).choose_eq_iff.mpr (bw R y N v).choose_spec.1 }
  refine ⟨hrank, e, ?_⟩
  intro R A f x y t ht N P g hl hr ω ω' hω arrow
  obtain ⟨v, hv, _⟩ := markedLift_restrict i f x y t ht N P g hl hr (e R y N ω)
  have he : e A x P ω' = v := by
    apply (fw A x P ω').choose_eq_iff.mpr
    intro B a z hz s hs Q m ml mr w p hw b
    let T := Spec (CommRingCat.of (TrivSqZeroExt B Q))
    have eq (u : N) : g (TrivSqZeroExt.inr u) =
        TrivSqZeroExt.inr (g (TrivSqZeroExt.inr u)).snd :=
      TrivSqZeroExt.ext (hr u) rfl
    have hbase : (s ≫ t).base = Spec.map (f ≫ a) := by
      change s.base ≫ t.base = _
      rw [hs, ht, Spec.map_comp]
    have hleft (r : R) : m.comp g (TrivSqZeroExt.inl r) = TrivSqZeroExt.inl ((f ≫ a) r) := by
      rw [RingHom.comp_apply, hl, ml]
      rfl
    have hright (u : N) : (m.comp g (TrivSqZeroExt.inr u)).fst = 0 := by
      rw [RingHom.comp_apply, eq, mr]
    have hcomp : ((familyHom (s ≫ t).fiber).left.hom ≫
        pullback.fst (familyOf y).space.hom.hom (AlgSpace.ofScheme.map (s ≫ t).base).hom).app
        (op T) w.val = (familyOf y).space.left.obj.map
          (Spec.map (CommRingCat.ofHom (m.comp g))).op (e R y N ω).val := by
      erw [markedLift_arrow_comp s t]
      change arrow.app (op T) (p.app (op T) w.val) = _
      rw [hw]
      let k := Spec.map (CommRingCat.ofHom m)
      refine (congrArg (fun r => r v.val) (arrow.naturality k.op)).trans ?_
      change (familyOf y).space.left.obj.map k.op (arrow.app _ v.val) = _
      change arrow.app _ v.val = _ at hv
      erw [hv, ← Functor.map_comp_apply, ← op_comp, ← Spec.map_comp]
      rfl
    obtain ⟨δ, hδ, _⟩ := markedLift_extend hG hS L a z x s hs P Q m ml mr ω'
    have heq : (E B z hz Q).symm w = δ := by
      apply (markedLift_extend hG hS L (f ≫ a) z y (s ≫ t) hbase N Q (m.comp g)
        hleft hright ω).unique
      · exact (fw R y N ω).choose_spec.1 B (f ≫ a) z hz (s ≫ t) hbase Q
          (m.comp g) hleft hright w hcomp
      · intro c
        erw [op_comp, PresheafOfModules.map_comp_apply, hδ, hω, RingHom.comp_apply, eq]
        rfl
    rw [heq]
    exact hδ b
  rw [he]
  exact hv

end HodgeAtoms.Stack
