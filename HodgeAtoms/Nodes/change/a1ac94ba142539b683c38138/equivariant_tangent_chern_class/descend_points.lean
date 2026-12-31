module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.EffectiveEpi.Basic
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
import HodgeAtoms.Nodes.def.iritani.seidel_space.variety_public.seidelVariety_nonempty_helpers.seidel_points

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open CategoryTheory.Limits

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)

/-- A morphism `f : A ⟶ X` over `ℂ` that is constant on the fibres of a smooth surjective map
`q : A ⟶ Q` with `X` separated and locally of finite type descends uniquely to `Q`. -/
theorem existsUnique_descend_of_points {A Q X : Over S} (q : A ⟶ Q)
    [Smooth q.left] [Surjective q.left] [Smooth Q.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType X.hom]
    (f : A ⟶ X) (hf : ∀ p p' : 𝟙_ (Over S) ⟶ A, p ≫ q = p' ≫ q → p ≫ f = p' ≫ f) :
    ∃! g : Q ⟶ X, q ≫ g = f := by
  classical
  have hpb_over : IsPullback (pullback.fst q q) (pullback.snd q q) q q :=
    IsPullback.of_hasPullback q q
  have hpb_left : IsPullback (pullback.fst q q).left (pullback.snd q q).left
      q.left q.left := by
    simpa using CategoryTheory.Functor.map_isPullback (Over.forget S) hpb_over
  have hSsnd : Smooth (pullback.snd q q).left :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb_left
      (inferInstance : Smooth q.left)
  have hSfst : Smooth (pullback.fst q q).left :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb_left.flip
      (inferInstance : Smooth q.left)
  have hR : Smooth (pullback q q).hom := by
    rw [← Over.w (pullback.fst q q), ← Over.w q]
    have : Smooth (pullback.fst q q).left := hSfst
    infer_instance
  have hpb : pullback.fst q q ≫ f = pullback.snd q q ≫ f := by
    apply HodgeAtoms.SeidelVarietyHelpers.hom_ext_points
    intro p
    rw [← Category.assoc, ← Category.assoc]
    apply hf
    rw [Category.assoc, Category.assoc, pullback.condition]
  have hE : EffectiveEpi q.left := inferInstance
  have hcond : ∀ {Z : Scheme} (g₁ g₂ : Z ⟶ A.left),
      g₁ ≫ q.left = g₂ ≫ q.left → g₁ ≫ f.left = g₂ ≫ f.left := by
    intro Z g₁ g₂ h
    have hbase : g₁ ≫ A.hom = g₂ ≫ A.hom := by
      simpa [Category.assoc, Over.w q] using congrArg (fun k => k ≫ Q.hom) h
    let Zover : Over S := Over.mk (g₁ ≫ A.hom)
    let l₁ : Zover ⟶ A := Over.homMk g₁ rfl
    let l₂ : Zover ⟶ A := Over.homMk g₂ hbase.symm
    have hq : l₁ ≫ q = l₂ ≫ q := Over.OverMorphism.ext h
    let l : Zover ⟶ pullback q q := pullback.lift l₁ l₂ hq
    have h1 : l.left ≫ (pullback.fst q q).left = g₁ := by
      have h := congrArg Over.Hom.left (pullback.lift_fst l₁ l₂ hq)
      rw [Over.comp_left] at h
      exact h
    have h2 : l.left ≫ (pullback.snd q q).left = g₂ := by
      have h := congrArg Over.Hom.left (pullback.lift_snd l₁ l₂ hq)
      rw [Over.comp_left] at h
      exact h
    have hpb_left_f : (pullback.fst q q).left ≫ f.left =
        (pullback.snd q q).left ≫ f.left := congrArg Over.Hom.left hpb
    calc
      g₁ ≫ f.left = (l.left ≫ (pullback.fst q q).left) ≫ f.left := by rw [h1]
      _ = l.left ≫ ((pullback.fst q q).left ≫ f.left) := by rw [Category.assoc]
      _ = l.left ≫ ((pullback.snd q q).left ≫ f.left) := by rw [hpb_left_f]
      _ = (l.left ≫ (pullback.snd q q).left) ≫ f.left := by rw [Category.assoc]
      _ = g₂ ≫ f.left := by rw [h2]
  let gLeft : Q.left ⟶ X.left := EffectiveEpi.desc q.left f.left hcond
  have hgLeft_fac : q.left ≫ gLeft = f.left := EffectiveEpi.fac q.left f.left hcond
  have hgw : gLeft ≫ X.hom = Q.hom := by
    refine (cancel_epi q.left).mp ?_
    calc
      q.left ≫ (gLeft ≫ X.hom) = (q.left ≫ gLeft) ≫ X.hom := by rw [Category.assoc]
      _ = f.left ≫ X.hom := by rw [hgLeft_fac]
      _ = A.hom := Over.w f
      _ = q.left ≫ Q.hom := (Over.w q).symm
  let g : Q ⟶ X := Over.homMk gLeft hgw
  have hqg : q ≫ g = f := Over.OverMorphism.ext hgLeft_fac
  refine ⟨g, hqg, fun g' hg' => ?_⟩
  apply Over.OverMorphism.ext
  apply (cancel_epi q.left).mp
  have hg'left : q.left ≫ g'.left = f.left := by
    simpa using congrArg Over.Hom.left hg'
  exact hg'left.trans hgLeft_fac.symm

/-- A smooth morphism `q : A ⟶ Q` over `ℂ` whose target is locally of finite type and which
meets every complex point of `Q` is surjective. -/
theorem surjective_of_points {A Q : Over S} (q : A ⟶ Q) [Smooth q.left]
    [LocallyOfFiniteType Q.hom]
    (h : ∀ b : 𝟙_ (Over S) ⟶ Q, ∃ a : 𝟙_ (Over S) ⟶ A, a ≫ q = b) :
    Surjective q.left := by
  classical
  have : JacobsonSpace Q.left := LocallyOfFiniteType.jacobsonSpace Q.hom
  have : UniversallyOpen q.left := inferInstance
  have hopen : IsOpen (Set.range q.left) := q.left.isOpenMap.isOpen_range
  refine ⟨fun y => ?_⟩
  by_contra hy
  have hne : ((Set.range q.left)ᶜ : Set Q.left).Nonempty := ⟨y, hy⟩
  obtain ⟨z, hzS, hzclosed⟩ :=
    nonempty_inter_closedPoints (Z := (Set.range q.left)ᶜ) hne hopen.isClosed_compl.isLocallyClosed
  have hz_closed : IsClosed ({z} : Set Q.left) := mem_closedPoints_iff.mp hzclosed
  let b : Point ℂ Q := ⟨pointOfClosedPoint Q.hom z hz_closed, 𝟙 _, by simp⟩
  have hb_under : b.underlying = z := by
    have hb := pointOfClosedPoint_apply Q.hom z hz_closed (IsLocalRing.closedPoint ℂ)
    exact hb
  obtain ⟨a, ha⟩ := h b
  let aPt : Point ℂ A := a
  have hqa : q.left aPt.underlying = z := by
    have h' : (Point.map q aPt).underlying = b.underlying := by
      simpa [Point.map, aPt] using congrArg Point.underlying ha
    rw [Point.underlying_map, hb_under] at h'
    exact h'
  exact hzS ⟨aPt.underlying, hqa⟩

end HodgeAtoms
