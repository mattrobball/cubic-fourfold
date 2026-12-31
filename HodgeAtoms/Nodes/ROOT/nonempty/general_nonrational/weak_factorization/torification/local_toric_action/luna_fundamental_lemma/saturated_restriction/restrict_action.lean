module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Action
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Pullbacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

universe u

/-- A `G`-action on `Y` whose quotient map `q : Y → Q` is invariant restricts to the
saturated open subscheme `q ⁻¹ᵁ O` for any open `O` of `Q`: the action restricts, the
inclusion is equivariant, and `q` restricts to a morphism `q ⁻¹ᵁ O → O`. -/
theorem modObjRestrict_openPreimage {S : Scheme.{u}} (G : Over S) [GrpObj G]
    (Y Q : Over S) (act : ModObj G Y) (q : Y ⟶ Q)
    (hq : act.smul ≫ q = snd G Y ≫ q) (O : Q.left.Opens) :
    ∃ (act' : ModObj G (Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom)))
      (iY : Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom) ⟶ Y)
      (iQ : Over.mk (O.ι ≫ Q.hom) ⟶ Q)
      (q' : Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom) ⟶ Over.mk (O.ι ≫ Q.hom))
      (hq' : act'.smul ≫ q' =
        snd G (Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom)) ≫ q'),
      iY.left = (q.left ⁻¹ᵁ O).ι ∧ iQ.left = O.ι ∧
      (letI := act'; IsModHom G iY) ∧
      q' ≫ iQ = iY ≫ q ∧ q'.left = q.left ∣_ O ∧
      act'.smul ≫ iY = (G ◁ iY) ≫ act.smul := by
  classical
  letI : ModObj G Y := act
  let Y' : Over S := Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom)
  let Q' : Over S := Over.mk (O.ι ≫ Q.hom)
  let iY : Y' ⟶ Y := Over.homMk (q.left ⁻¹ᵁ O).ι rfl
  let iQ : Q' ⟶ Q := Over.homMk O.ι rfl
  haveI : Mono iY := Over.mono_of_mono_left iY
  haveI : Mono iQ := Over.mono_of_mono_left iQ
  let q' : Y' ⟶ Q' := Over.homMk (q.left ∣_ O) (by
    show (q.left ∣_ O) ≫ (O.ι ≫ Q.hom) = (q.left ⁻¹ᵁ O).ι ≫ Y.hom
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, q.w])
  have hcompat : q' ≫ iQ = iY ≫ q := by
    ext1
    show (q.left ∣_ O) ≫ O.ι = (q.left ⁻¹ᵁ O).ι ≫ q.left
    exact morphismRestrict_ι q.left O
  -- The action morphism of `Y` along `G ⊗ Y'` lands in the saturated open.
  have hrange : Set.range ⇑((G ◁ iY).left ≫ act.smul.left) ⊆
      Set.range ⇑(q.left ⁻¹ᵁ O).ι := by
    intro z hz
    obtain ⟨t, rfl⟩ := hz
    have hhom : ((G ◁ iY).left ≫ act.smul.left) ≫ q.left =
        (snd G Y').left ≫ (iY.left ≫ q.left) := by
      calc ((G ◁ iY).left ≫ act.smul.left) ≫ q.left
          = (G ◁ iY).left ≫ (act.smul.left ≫ q.left) := Category.assoc _ _ _
        _ = (G ◁ iY).left ≫ ((snd G Y).left ≫ q.left) := by
            congr 1
            exact congrArg Over.Hom.left hq
        _ = ((G ◁ iY).left ≫ (snd G Y).left) ≫ q.left := (Category.assoc _ _ _).symm
        _ = ((snd G Y').left ≫ iY.left) ≫ q.left := by
            congr 1
            exact congrArg Over.Hom.left (CartesianMonoidalCategory.whiskerLeft_snd G iY)
        _ = (snd G Y').left ≫ (iY.left ≫ q.left) := Category.assoc _ _ _
    have ht : q.left (((G ◁ iY).left ≫ act.smul.left) t) =
        q.left (iY.left ((snd G Y').left t)) := by
      have h := congrFun (congrArg (fun φ : (G ⊗ Y').left ⟶ Q.left => ⇑φ) hhom) t
      simpa only [Scheme.Hom.comp_apply] using h
    refine ⟨⟨((G ◁ iY).left ≫ act.smul.left) t, ?_⟩, ?_⟩
    · show q.left (((G ◁ iY).left ≫ act.smul.left) t) ∈ (O : Set Q.left)
      rw [ht]
      have hiYl : iY.left = (q.left ⁻¹ᵁ O).ι := rfl
      rw [hiYl]
      show q.left (((snd G Y').left t).val) ∈ (O : Set Q.left)
      exact ((snd G Y').left t).property
    · simp [Scheme.Opens.ι_apply]
  let liftOver : G ⊗ Y' ⟶ Y' := Over.homMk
    (IsOpenImmersion.lift (q.left ⁻¹ᵁ O).ι ((G ◁ iY).left ≫ act.smul.left) hrange)
    (by
      show IsOpenImmersion.lift (q.left ⁻¹ᵁ O).ι ((G ◁ iY).left ≫ act.smul.left) hrange ≫
          ((q.left ⁻¹ᵁ O).ι ≫ Y.hom) = (G ⊗ Y').hom
      rw [← Category.assoc, IsOpenImmersion.lift_fac, Category.assoc, act.smul.w]
      exact (G ◁ iY).w)
  have hfac : liftOver ≫ iY = (G ◁ iY) ≫ act.smul := by
    ext1
    show IsOpenImmersion.lift (q.left ⁻¹ᵁ O).ι ((G ◁ iY).left ≫ act.smul.left) hrange ≫
        (q.left ⁻¹ᵁ O).ι = (G ◁ iY).left ≫ act.smul.left
    exact IsOpenImmersion.lift_fac _ _ hrange
  let act' : ModObj G Y' := ClosedPointAction.openActionFromFactorization iY liftOver hfac
  have hq' : act'.smul ≫ q' = snd G Y' ≫ q' := by
    apply (cancel_mono iQ).1
    calc (act'.smul ≫ q') ≫ iQ = liftOver ≫ (iY ≫ q) := by
          have hsmul : act'.smul = liftOver := rfl
          rw [hsmul, Category.assoc, hcompat]
      _ = (G ◁ iY) ≫ (act.smul ≫ q) := by rw [← Category.assoc, hfac, Category.assoc]
      _ = (G ◁ iY) ≫ (snd G Y ≫ q) := by rw [hq]
      _ = snd G Y' ≫ (iY ≫ q) := by
          rw [← Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc]
      _ = (snd G Y' ≫ q') ≫ iQ := by rw [Category.assoc, hcompat]
  refine ⟨act', iY, iQ, q', hq', rfl, rfl, ?_, hcompat, rfl, hfac⟩
  letI := act'
  exact ⟨hfac⟩

end HodgeAtoms
