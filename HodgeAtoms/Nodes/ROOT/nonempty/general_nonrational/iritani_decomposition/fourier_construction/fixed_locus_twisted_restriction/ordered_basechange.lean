module
public import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map.fiber.api
import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map.api
import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_curve_classification.rigidity_over_base
import Hironaka.Scheme.BlowUp.BlowUpMapSquare
public import Mathlib.Analysis.Complex.Polynomial.Basic
public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open Pseudofunctor.CoGrothendieck (map ι cartesianLift eq_ι_map_comp_cartesianLift)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)

/-- Both tests on an ordered family persist on any refinement of its chart. -/
theorem bigJFixed_ordered_basechange {Y : Scheme.{0}} {q : Y ⟶ S} {k m : ℕ}
    (P : (markedMapSlicePseudofunctor q k).ObjectProperty) [P.IsClosedUnderMapObj]
    [∀ U, IsGroupoid (P.fullsubcategory.obj U)]
    {X : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}} (α : X ⟶ P.fullsubcategory)
    {I : Type} (ρ : I ↪ Equiv.Perm (Fin m)) :
    let G := map α
    let C := fun x => (G.obj x).fiber.obj.of.obj.curve
    ∀ w : ∀ x, Fin m → (x.base.left ⟶ (C x).total),
    (∀ x b, w x b ≫ (C x).toBase = 𝟙 _) →
    (∀ {x y} (r : x ⟶ y) b, w x b ≫ markedMapTotalCurveMap P (G.map r) =
      r.base.left ≫ w y b) →
    let good := fun T : P.fullsubcategory.CoGrothendieck =>
      let A := T.fiber.obj.of.obj.curve
      ∃ s : Fin m → (T.base.left ⟶ A.total),
      (∀ b, s b ≫ A.toBase = 𝟙 _) ∧ (∀ b, IsClosedImmersion (s b)) ∧
      (∀ z : T.base.left, Function.Injective fun b => s b z) ∧
      (∀ (x : X.CoGrothendieck) (v : Over.mk (𝟙 S) ⟶ x.base) (l : G.obj x ⟶ T),
        ∃ a, ∀ b, (w x b ≫ markedMapTotalCurveMap P l) (v.left (IsLocalRing.closedPoint ℂ)) =
          (l.base.left ≫ s (ρ a b)) (v.left (IsLocalRing.closedPoint ℂ))) ∧
      (∀ a, ∃ (x : X.obj ⟨op T.base⟩) (l : (α.app ⟨op T.base⟩).toFunctor.obj x ⟶ T.fiber),
        ∀ b, w ((ι X T.base).obj x) b ≫ l.hom.iso.hom.hom.curve.hom = s (ρ a b))
    ∀ {T V : P.fullsubcategory.CoGrothendieck}, (T ⟶ V) → good V → good T := by
  intro G C w hw hn good T V f hv
  obtain ⟨s,hs,hc,hd,test,con⟩ := hv
  let p := markedMapTotalCurveMap P f
  have pb := ((exists_markedMapTotalCurveMap_iff P (x := T) (y := V) f.base p).mp
    ⟨f,rfl,rfl⟩).1
  let r := fun j => pb.lift (f.base.left ≫ s j) (𝟙 T.base.left)
    (by rw [Category.assoc,hs,Category.comp_id,Category.id_comp])
  have hr (j) : r j ≫ T.fiber.obj.of.obj.curve.toBase = 𝟙 _ := pb.lift_snd ..
  have fac (j) : r j ≫ p = f.base.left ≫ s j := pb.lift_fst ..
  have sq (j) := isPullback_section pb (hs j) (hr j) (fac j)
  refine ⟨r,hr,fun j => MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @IsClosedImmersion) (sq j).flip (hc j),?_,?_,?_⟩
  · intro z a b h
    apply hd (f.base.left z)
    change (f.base.left ≫ s a) z = (f.base.left ≫ s b) z
    rw [← fac,← fac]
    exact congrArg p h
  · intro x v l
    obtain ⟨a,ha⟩ := test x v (l ≫ f)
    refine ⟨a,fun b => ?_⟩
    let z := v.left (IsLocalRing.closedPoint ℂ)
    let u := w x b ≫ markedMapTotalCurveMap P l
    have h : u z ∈ Set.range (r (ρ a b)) := by
      rw [AlgebraicGeometry.range_fst_of_isPullback (sq _)]
      refine ⟨(l ≫ f).base.left z,?_⟩
      have e := ha b
      rw [markedMapTotalCurveMap_comp,← Category.assoc] at e
      exact e.symm
    obtain ⟨y,hy⟩ := h
    have ey : y = l.base.left z := by
      have e : u ≫ T.fiber.obj.of.obj.curve.toBase = l.base.left := by
        unfold u
        erw [Category.assoc,(markedMapTotalCurveMap_comm P l).1,← Category.assoc,hw,Category.id_comp]
      erw [← e,Scheme.Hom.comp_apply,← hy,← Scheme.Hom.comp_apply,hr]
      rfl
    subst y
    exact hy.symm
  · intro a
    obtain ⟨x,l,hl⟩ := con a
    let d := cartesianLift x f.base
    let y := (X.map f.base.op.toLoc).toFunctor.obj x
    let h := G.map d ≫ (ι P.fullsubcategory V.base).map l
    have hf : h.base = f.base := Category.comp_id _
    have aux (h : G.obj ((ι X T.base).obj y) ⟶ V) (he : h.base = f.base) :
        ∃ g : (α.app ⟨op T.base⟩).toFunctor.obj y ⟶ T.fiber,
          (ι P.fullsubcategory T.base).map g ≫ f = h := by
      obtain ⟨b,z⟩ := h
      change b = f.base at he
      subst b
      have : IsIso f.fiber := IsGroupoid.all_isIso (C := P.fullsubcategory.obj ⟨op T.base⟩) f.fiber
      obtain ⟨k,_,hk⟩ := this.out
      let g := z ≫ k
      refine ⟨g,?_⟩
      have h₁ := eq_ι_map_comp_cartesianLift f
      have h₂ := eq_ι_map_comp_cartesianLift
        (show G.obj ((ι X T.base).obj y) ⟶ V from ⟨f.base,z⟩)
      refine Eq.trans (congrArg ((ι P.fullsubcategory T.base).map g ≫ ·) h₁) (Eq.trans ?_ h₂.symm)
      erw [← Category.assoc,← Functor.map_comp]
      unfold g
      erw [Category.assoc,hk,Category.comp_id]
      rfl
    obtain ⟨g,hg⟩ := aux h hf
    refine ⟨y,g,fun b => ?_⟩
    apply pb.hom_ext
    · erw [fac]
      have eq := congrArg (markedMapTotalCurveMap P) hg
      unfold h at eq
      erw [markedMapTotalCurveMap_comp,markedMapTotalCurveMap_comp,markedMapTotalCurveMap_ι,
        markedMapTotalCurveMap_ι] at eq
      erw [Category.assoc,show p = markedMapTotalCurveMap P f from rfl,eq,← Category.assoc,hn,Category.assoc,hl]
      rfl
    · erw [hr,Category.assoc,g.hom.iso.hom.hom.curve.hom_comp_toBase]
      exact hw _ _
end HodgeAtoms
