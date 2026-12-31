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

import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.coeff_descent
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

/-- A lift determines a unique functional by comparison on all schematic tests. -/
@[blueprint "HodgeAtoms.Stack.markedLift_backward"]
theorem markedLift_backward (L : StackFiniteLocallyFreeModule Curves) :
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
          ∀ v : markedCurveInfinitesimalLifts (familyOf y) i N, ∃! ω : sections y ⟶ N,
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
  intro obj sections schematic E hE R y N v
  let {A : CommRingCat.{u}} (P : ModuleCat.{u} A) : Module (MulOpposite A) P :=
    Module.compHom P (RingEquiv.toOpposite A).symm.toRingHom
  let {A : CommRingCat.{u}} (P : ModuleCat.{u} A) : IsCentralScalar A P := ⟨fun _ _ => rfl⟩
  let W (A : CommRingCat.{u}) (a : R ⟶ A) (x : Family n (Spec A))
      (t : obj x ⟶ obj y) (ht : t.base = Spec.map a)
      (P : ModuleCat.{u} A) (g : TrivSqZeroExt R N →+* TrivSqZeroExt A P)
      (gl : ∀ r, g (TrivSqZeroExt.inl r) = TrivSqZeroExt.inl (a r))
      (gr : ∀ s, (g (TrivSqZeroExt.inr s)).fst = 0) :=
    (markedLift_restrict i a x y t ht N P g gl gr v).choose
  let Z (A : CommRingCat.{u}) (a : R ⟶ A) (x : Family n (Spec A)) (hx : schematic x)
      (t : obj x ⟶ obj y) (ht : t.base = Spec.map a)
      (P : ModuleCat.{u} A) (g : TrivSqZeroExt R N →+* TrivSqZeroExt A P)
      (gl : ∀ r, g (TrivSqZeroExt.inl r) = TrivSqZeroExt.inl (a r))
      (gr : ∀ s, (g (TrivSqZeroExt.inr s)).fst = 0) :
      sections y ⟶ (ModuleCat.restrictScalars a.hom).obj P := by
    let δ := (E A x hx P).symm (W A a x t ht P g gl gr)
    refine ModuleCat.ofHom (X := sections y) (Y := (ModuleCat.restrictScalars a.hom).obj P)
      { toFun := fun b => δ (L.carrier.val.map t.op b)
        map_add' := fun b c => ?_
        map_smul' := fun r b => ?_ }
    · erw [map_add (L.carrier.val.map t.op).hom, map_add δ.hom]
    · have he : (Scheme.Γ.map t.base.op).hom ((Scheme.ΓSpecIso R).inv.hom r) =
          (Scheme.ΓSpecIso A).inv.hom (a r) := by
        rw [ht]
        exact congrArg (fun l => l.hom r) (Scheme.ΓSpecIso_inv_naturality a).symm
      let ρ : sections y → sections x := fun d => L.carrier.val.map t.op d
      have h : ρ (r • b) =
          (Scheme.Γ.map t.base.op).hom ((Scheme.ΓSpecIso R).inv.hom r) •
            ρ b :=
        (L.carrier.val.map t.op).hom.map_smul ((Scheme.ΓSpecIso R).inv.hom r) b
      rw [he] at h
      exact (congrArg (fun c => δ c) h).trans (δ.hom.map_smul (a r) _)
  have H := markedLift_coeff_descent hG y (sections y) N Z
  obtain ⟨ω, hω, hu⟩ := H (by
    intro A B a b x x' hx hx' t t' ht ht' P Q g h gl gr hl hr u s m hs hc ha hg ml mr r
    subst t' h
    let w := W A a x t ht P g gl gr
    let δ := (E A x hx P).symm w
    obtain ⟨δ', hδ', _⟩ := markedLift_extend hG hS L u x' x s hs P Q m ml mr δ
    have hw := (markedLift_restrict i a x y t ht N P g gl gr v).choose_spec.1
    let p := (familyHom t.fiber).left.hom ≫
      pullback.fst (familyOf y).space.hom.hom (AlgSpace.ofScheme.map t.base).hom
    let q := (familyHom s.fiber).left.hom ≫
      pullback.fst (familyOf x).space.hom.hom (AlgSpace.ofScheme.map s.base).hom
    have hw' := hE u x' x hx' hx s hs P Q m ml mr δ δ' hδ'
    let T := Spec (CommRingCat.of (TrivSqZeroExt B Q))
    have he : W B b x' (s ≫ t) ht' Q (m.comp g) hl hr = E B x' hx' Q δ' := by
      apply (markedLift_restrict i b x' y (s ≫ t) ht' N Q (m.comp g) hl hr v).choose_eq_iff.mpr
      erw [markedLift_arrow_comp s t]
      change p.app (op T) (q.app (op T) (E B x' hx' Q δ').val) = _
      change q.app (op T) (E B x' hx' Q δ').val = _ at hw'
      rw [hw']
      let k := Spec.map (CommRingCat.ofHom m)
      have hd : E A x hx P δ = w := (E A x hx P).apply_symm_apply w
      rw [hd]
      refine (congrArg (fun l => l w.val) (p.naturality k.op)).trans ?_
      change (familyOf y).space.left.obj.map k.op (p.app _ w.val) = _
      change p.app _ w.val = _ at hw
      erw [hw, ← Functor.map_comp_apply, ← op_comp, ← Spec.map_comp]
      rfl
    change (m (TrivSqZeroExt.inr (δ (L.carrier.val.map t.op r)))).snd =
      (E B x' hx' Q).symm (W B b x' (s ≫ t) ht' Q (m.comp g) hl hr)
        (L.carrier.val.map (s ≫ t).op r)
    erw [he, Equiv.symm_apply_apply, op_comp, PresheafOfModules.map_comp_apply, hδ'])
  refine ⟨ω, ?_, fun ω' hω' => hu ω' ?_⟩
  · intro A a x hx t ht P g gl gr w arrow hw r
    have e : W A a x t ht P g gl gr = w :=
      (markedLift_restrict i a x y t ht N P g gl gr v).choose_eq_iff.mpr hw
    rw [← e]
    exact hω A a x hx t ht P g gl gr r
  · intro A a x hx t ht P g gl gr r
    exact hω' A a x hx t ht P g gl gr (W A a x t ht P g gl gr)
      (markedLift_restrict i a x y t ht N P g gl gr v).choose_spec.1 r

end HodgeAtoms.Stack
