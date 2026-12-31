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

import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.is_lift
import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.extend_split
import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.restrict_lift
import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.arrow_comp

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

set_option backward.isDefEq.respectTransparency false

/-- A functional determines a unique lift by comparison on all schematic tests. -/
@[blueprint "HodgeAtoms.Stack.markedLift_forward"]
theorem markedLift_forward (L : StackFiniteLocallyFreeModule Curves) :
      let obj {R : CommRingCat.{u}} (x : Family n (Spec R)) :
          (markedCurveStack n).CoGrothendieck := ⟨Spec R, x⟩
      let sections {R : CommRingCat.{u}} (x : Family n (Spec R)) : ModuleCat.{u} R :=
        (ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj (L.carrier.val.obj (op (obj x)))
      letI {R : CommRingCat.{u}} (N : ModuleCat.{u} R) : Module (MulOpposite R) N :=
        Module.compHom N (RingEquiv.toOpposite R).symm.toRingHom
      letI {R : CommRingCat.{u}} (N : ModuleCat.{u} R) : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
      let schematic {R : CommRingCat.{u}} (x : Family n (Spec R)) : Prop :=
        ∃ (P : PointedPrestableFamily (Spec R) n)
          (e : (familyOf x).space.left.obj ≅ yoneda.obj P.total),
          e.hom ≫ yoneda.map P.toBase = (familyOf x).space.hom.hom ∧
          ∀ j, yoneda.map (P.marking j) ≫ e.inv = ((familyOf x).marking j).hom
        ∀ e : ∀ (R : CommRingCat.{u}) (x : Family n (Spec R)) (_ : schematic x) (N : ModuleCat.{u} R),
            (sections x ⟶ N) ≃ markedCurveInfinitesimalLifts (familyOf x) i N,
          (∀ {R A : CommRingCat.{u}} (f : R ⟶ A) (x : Family n (Spec A)) (y : Family n (Spec R))
            (hx : schematic x) (hy : schematic y) (t : obj x ⟶ obj y) (_ht : t.base = Spec.map f)
            (N : ModuleCat.{u} R) (P : ModuleCat.{u} A) (g : TrivSqZeroExt R N →+* TrivSqZeroExt A P),
            (∀ r, g (TrivSqZeroExt.inl r) = TrivSqZeroExt.inl (f r)) →
            (∀ s, (g (TrivSqZeroExt.inr s)).fst = 0) →
            ∀ (ω : sections y ⟶ N) (ω' : sections x ⟶ P),
              (∀ a, ω' (L.carrier.val.map t.op a) = (g (TrivSqZeroExt.inr (ω a))).snd) →
              let arrow := (familyHom t.fiber).left.hom ≫
                pullback.fst (familyOf y).space.hom.hom (AlgSpace.ofScheme.map t.base).hom
              arrow.app (op (Spec (CommRingCat.of (TrivSqZeroExt A P)))) (e A x hx P ω').val =
                (familyOf y).space.left.obj.map (Spec.map (CommRingCat.ofHom g)).op (e R y hy N ω).val) →
        ∀ (R : CommRingCat.{u}) (y : Family n (Spec R)) (N : ModuleCat.{u} R),
          ∀ ω : sections y ⟶ N, ∃! v : markedCurveInfinitesimalLifts (familyOf y) i N,
            ∀ (A : CommRingCat.{u}) (f : R ⟶ A) (x : Family n (Spec A)) (hx : schematic x)
              (t : obj x ⟶ obj y), t.base = Spec.map f →
              ∀ (P : ModuleCat.{u} A) (g : TrivSqZeroExt R N →+* TrivSqZeroExt A P),
              (∀ r, g (TrivSqZeroExt.inl r) = TrivSqZeroExt.inl (f r)) →
              (∀ s, (g (TrivSqZeroExt.inr s)).fst = 0) →
              ∀ w : markedCurveInfinitesimalLifts (familyOf x) i P,
              let arrow := (familyHom t.fiber).left.hom ≫
                pullback.fst (familyOf y).space.hom.hom (AlgSpace.ofScheme.map t.base).hom
              arrow.app (op (Spec (CommRingCat.of (TrivSqZeroExt A P)))) w.val =
                (familyOf y).space.left.obj.map (Spec.map (CommRingCat.ofHom g)).op v.val →
              ∀ a : sections y, (e A x hx P).symm w (L.carrier.val.map t.op a) =
                (g (TrivSqZeroExt.inr (ω a))).snd := by
  intro obj sections schematic E hE R y N ω
  let {A : CommRingCat.{u}} (P : ModuleCat.{u} A) : Module (MulOpposite A) P :=
    Module.compHom P (RingEquiv.toOpposite A).symm.toRingHom
  let {A : CommRingCat.{u}} (P : ModuleCat.{u} A) : IsCentralScalar A P := ⟨fun _ _ => rfl⟩
  let F := (familyOf y).space.left.obj
  let D {A : CommRingCat.{u}} (P : ModuleCat.{u} A) := CommRingCat.of (TrivSqZeroExt A P)
  let U (A : CommRingCat.{u}) (a : R ⟶ A) (x : Family n (Spec A))
      (t : obj x ⟶ obj y) (ht : t.base = Spec.map a)
      (P : ModuleCat.{u} A) (g : TrivSqZeroExt R N →+* TrivSqZeroExt A P)
      (gl : ∀ r, g (TrivSqZeroExt.inl r) = TrivSqZeroExt.inl (a r))
      (gr : ∀ s, (g (TrivSqZeroExt.inr s)).fst = 0) :=
    (markedLift_extend hG hS L a x y t ht N P g gl gr ω).choose
  let p {A : CommRingCat.{u}} {x : Family n (Spec A)} (t : obj x ⟶ obj y) :=
    (familyHom t.fiber).left.hom ≫
      pullback.fst (familyOf y).space.hom.hom (AlgSpace.ofScheme.map t.base).hom
  let Z (A : CommRingCat.{u}) (a : R ⟶ A) (x : Family n (Spec A)) (hx : schematic x)
      (t : obj x ⟶ obj y) (ht : t.base = Spec.map a)
      (P : ModuleCat.{u} A) (g : TrivSqZeroExt R N →+* TrivSqZeroExt A P)
      (gl : ∀ r, g (TrivSqZeroExt.inl r) = TrivSqZeroExt.inl (a r))
      (gr : ∀ s, (g (TrivSqZeroExt.inr s)).fst = 0) :=
    (p t).app (op (Spec (D P))) (E A x hx P (U A a x t ht P g gl gr)).val
  have H := markedLift_test_descent hG y N (Scheme.Spec.rightOp ⋙ F) (by
    intro S ι B f he hs x hx
    exact markedLift_glue_affine S ι B f he hs F (familyOf y).space.left.property.isSheaf x hx) Z
  obtain ⟨v, hv, hu⟩ := H (by
    intro A B a b x x' hx hx' t t' ht ht' P Q g h gl gr hl hr u s m hs hc ha hg ml mr
    subst t' h
    let δ := U A a x t ht P g gl gr
    let ε := U B b x' (s ≫ t) ht' Q (m.comp g) hl hr
    have hδ : ∀ r : sections y, δ (L.carrier.val.map t.op r) =
        (g (TrivSqZeroExt.inr (ω r))).snd :=
      (markedLift_extend hG hS L a x y t ht N P g gl gr ω).choose_spec.1
    obtain ⟨δ', hd, _⟩ := markedLift_extend hG hS L u x' x s hs P Q m ml mr δ
    have he : ε = δ' := by
      apply (markedLift_extend hG hS L b x' y (s ≫ t) ht' N Q (m.comp g) hl hr ω).choose_eq_iff.mpr
      intro r
      have eq : g (TrivSqZeroExt.inr (ω r)) =
          TrivSqZeroExt.inr (g (TrivSqZeroExt.inr (ω r))).snd := TrivSqZeroExt.ext (gr _) rfl
      erw [op_comp, PresheafOfModules.map_comp_apply, hd, hδ, RingHom.comp_apply, eq]
      rfl
    have hw := hE u x' x hx' hx s hs P Q m ml mr δ ε (he.symm ▸ hd)
    let q := (familyHom s.fiber).left.hom ≫
      pullback.fst (familyOf x).space.hom.hom (AlgSpace.ofScheme.map s.base).hom
    let k := Spec.map (CommRingCat.ofHom m)
    change F.map k.op ((p t).app _ (E A x hx P δ).val) =
      (p (s ≫ t)).app (op (Spec (D Q))) (E B x' hx' Q ε).val
    refine (congrArg (fun r => r (E A x hx P δ).val) ((p t).naturality k.op)).symm.trans ?_
    change q.app _ (E B x' hx' Q ε).val = _ at hw
    dsimp only [p]
    erw [markedLift_arrow_comp s t]
    exact congrArg (fun r => (p t).app (op (Spec (D Q))) r) hw.symm)
  obtain ⟨w, hw⟩ := markedLift_is_lift i y N v (by
    intro A a x hx t ht P g gl gr
    exact ⟨E A x hx P (U A a x t ht P g gl gr), (hv A a x hx t ht P g gl gr).symm⟩)
  refine ⟨w, ?_, ?_⟩
  · intro A a x hx t ht P g gl gr w' arrow hw' r
    let δ := U A a x t ht P g gl gr
    have e : w' = E A x hx P δ := by
      apply (markedLift_restrict i a x y t ht N P g gl gr w).unique hw'
      change (p t).app _ (E A x hx P δ).val = F.map (Spec.map (CommRingCat.ofHom g)).op w.val
      rw [hw]
      exact (hv A a x hx t ht P g gl gr).symm
    rw [e, Equiv.symm_apply_apply]
    exact (markedLift_extend hG hS L a x y t ht N P g gl gr ω).choose_spec.1 r
  · intro w' hw'
    apply Subtype.ext
    rw [hw]
    apply hu
    intro A a x hx t ht P g gl gr
    obtain ⟨w'', hw'', _⟩ := markedLift_restrict i a x y t ht N P g gl gr w'
    have e : U A a x t ht P g gl gr = (E A x hx P).symm w'' :=
      (markedLift_extend hG hS L a x y t ht N P g gl gr ω).choose_eq_iff.mpr
        (hw' A a x hx t ht P g gl gr w'' hw'')
    dsimp only [Z]
    rw [e, Equiv.apply_symm_apply]
    exact hw''.symm

end HodgeAtoms.Stack
