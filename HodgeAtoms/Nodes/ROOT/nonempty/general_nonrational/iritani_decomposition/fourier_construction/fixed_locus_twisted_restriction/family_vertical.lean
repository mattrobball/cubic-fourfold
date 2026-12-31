module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.family_test
import HodgeAtoms.Nodes.def.stack_layer.cogrothendieck_map_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.marks_open

public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open AlgebraicTopology.Singular
open Pseudofunctor (CoGrothendieck)
open CategoryTheory.Functor
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

/-- A self-map of the stable-map stack identified with the identity induces
a vertical isomorphism of the universal curves, preserving targets and marks. -/
theorem bigJFixed_family_vertical {F : SmoothProjectiveComplexVariety} {m : ℕ}
    {β : IntegralSingularHomology 2 (ComplexPoint F.over)}
    (r : StackInGroupoids.Hom (stableMapDMRealization F m β).X (stableMapDMRealization F m β).X)
    (c : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (stableMapDMRealization F m β).X.toSchPseudofunctor)
      (G := (stableMapDMRealization F m β).X.toSchPseudofunctor))
      r (𝟙 (stableMapDMRealization F m β).X.toSchPseudofunctor)) :
    let R := CoGrothendieck.map r
    ∃ e : R ⋙ stableMapCurve F m β ≅ stableMapCurve F m β,
      (∀ z, e.hom.app z ≫ stableMapCurveBase z = stableMapCurveBase (R.obj z)) ∧
      (∀ z, e.hom.app z ≫ ((stableMapFamily F m β).obj z).fiber.of.obj.map ≫ pullback.fst _ _ =
        ((stableMapFamily F m β).obj (R.obj z)).fiber.of.obj.map ≫ pullback.fst _ _) ∧
      ∀ z l, (stableMapCurveMark l (R.obj z)).1 ≫ e.hom.app z = (stableMapCurveMark l z).1 := by
  intro R
  have vertical {X : StackInGroupoids.{0}} {a : StackInGroupoids.Hom X X}
      (b : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := X.toSchPseudofunctor) (G := X.toSchPseudofunctor)) a (𝟙 X.toSchPseudofunctor)) :
      ∃ w : CoGrothendieck.map a ≅ 𝟭 _, ∀ z, (w.hom.app z).base = 𝟙 z.base := by
    let w : CoGrothendieck.map a ≅ 𝟭 _ := NatIso.ofComponents
      (fun z => (coGrothendieckMapIso b).app z) (by
        intro x y f
        have h := (coGrothendieckMapIso b).hom.naturality f
        rw [CoGrothendieck.map_id_map] at h
        exact h)
    refine ⟨w, fun z => ?_⟩
    change ((coGrothendieckMapIso b).hom.app z).base = _
    rw [coGrothendieckMapIso_hom_app]
    rfl
  have hV : ∃ v : R ≅ 𝟭 _, ∀ z, (v.hom.app z).base = 𝟙 z.base := vertical (X := (stableMapDMRealization F m β).X) (a := r) c
  obtain ⟨v,hv⟩ := hV
  let f (z) : R.obj z ⟶ z := v.hom.app z
  have hf (z) : (f z).base = 𝟙 z.base := hv z
  let C := stableMapCurve F m β
  let e : R ⋙ C ≅ C := NatIso.ofComponents (fun z => C.mapIso (v.app z)) (by
    intro z w f
    exact (C.map_comp (R.map f) (v.hom.app w)).symm.trans
      ((congrArg C.map (v.hom.naturality f)).trans (C.map_comp (v.hom.app z) f)))
  have he (z) : e.hom.app z = C.map (f z) := rfl
  refine ⟨e,?_,?_,?_⟩
  · intro z
    rw [he]
    have h := (stableMapCurve_isPullback (Y := F) (n := m) (β := β) (z := R.obj z) (w := z) (f z)).w
    rw [hf] at h
    exact h.trans (Category.comp_id (stableMapCurveBase (R.obj z)))
  · intro z
    rw [he]
    exact (markedMapCurveMap_cartesian ((stableMapFamily F m β).map (f z))).2.2
  · intro z l
    rw [he]
    have h := stableMapCurveMark_natural (Y := F) (n := m) (β := β) l (z := R.obj z) (w := z) (f z)
    rw [hf] at h
    exact h.trans (Category.id_comp (stableMapCurveMark l z).1)
end HodgeAtoms.Stack
