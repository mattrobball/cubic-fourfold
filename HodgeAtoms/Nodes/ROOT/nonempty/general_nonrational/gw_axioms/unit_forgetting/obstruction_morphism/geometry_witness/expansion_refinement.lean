module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_data_public.Family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family_category
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.expansion_overlap_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.expansion_chart_compare_iso
import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.pullback
public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

open MarkedCurveSections

/-- Compare the expanded curves after a change of chart base, using just the
pullback and section equations in the common old curve presheaf. -/
@[blueprint "HodgeAtoms.Stack.expansion_refinement"]
theorem expansion_refinement {S S' T : Scheme.{u}} {n : ℕ}
    (Q : PointedPrestableFamily S n) (δ : S ⟶ Q.total) (hδ : δ ≫ Q.toBase = 𝟙 S)
    (F : PrestableMap Q.toBase (n + 1)) (hF : GenusZero F.curve.toBase)
    (sF : F.IsStableMap) (h0 : F.curve.marking 0 ≫ F.map = δ)
    (hs : ∀ j : Fin n, F.curve.marking j.succ ≫ F.map = Q.marking j)
    (hc : IsForgottenMarkFiberContraction F
      (⟨Q, 𝟙 _, Category.id_comp _⟩ : PrestableMap Q.toBase n) 0 F.map F.w)
    (Q' : PointedPrestableFamily S' n) (δ' : S' ⟶ Q'.total) (hδ' : δ' ≫ Q'.toBase = 𝟙 S')
    (F' : PrestableMap Q'.toBase (n + 1)) (hF' : GenusZero F'.curve.toBase)
    (sF' : F'.IsStableMap) (h0' : F'.curve.marking 0 ≫ F'.map = δ')
    (hs' : ∀ j : Fin n, F'.curve.marking j.succ ≫ F'.map = Q'.marking j)
    (hc' : IsForgottenMarkFiberContraction F'
      (⟨Q', 𝟙 _, Category.id_comp _⟩ : PrestableMap Q'.toBase n) 0 F'.map F'.w)
    (g : T ⟶ S) (g' : T ⟶ S')
    (hQ : GenusZero Q.toBase)
    {B : Scheme.{u}} {W : Scheme.{u}ᵒᵖ ⥤ Type u}
    (w : W ⟶ yoneda.obj B) (t : T ⟶ B)
    (p : yoneda.obj Q.total ⟶ W) (p' : yoneda.obj Q'.total ⟶ W)
    (hp : IsPullback (yoneda.map (pullback.fst Q.toBase g) ≫ p)
      (yoneda.map (pullback.snd Q.toBase g)) w (yoneda.map t))
    (hp' : IsPullback (yoneda.map (pullback.fst Q'.toBase g') ≫ p')
      (yoneda.map (pullback.snd Q'.toBase g')) w (yoneda.map t))
    (hm : ∀ j, yoneda.map (g' ≫ Q'.marking j) ≫ p' = yoneda.map (g ≫ Q.marking j) ≫ p)
    (hd : yoneda.map (g' ≫ δ') ≫ p' = yoneda.map (g ≫ δ) ≫ p)
    {X Y : Family (n + 1) T}
    (a : familyOf X ≅ MarkedCurveFamily.ofPointed (F.curve.pullback g))
    (a' : familyOf Y ≅ MarkedCurveFamily.ofPointed (F'.curve.pullback g'))
    (r : (familyOf X).space.left.obj ⟶ W)
    (r' : (familyOf Y).space.left.obj ⟶ W)

    (hr : a.hom.1.left.hom ≫ yoneda.map (F.pullback g).map ≫
      yoneda.map (pullback.fst Q.toBase g) ≫ p = r)
    (hr' : a'.hom.1.left.hom ≫ yoneda.map (F'.pullback g').map ≫
      yoneda.map (pullback.fst Q'.toBase g') ≫ p' = r') :
    ∃! m : X ⟶ Y, (familyHom m).left.hom ≫ r' = r := by
  obtain ⟨e, he, hep, hsec⟩ := expansion_chart_compare_iso hp' hp
  refine expansion_overlap_family Q δ hδ F hF sF h0 hs hc Q' δ' hδ' F' hF' sF'
    h0' hs' hc' g g' (Q.pullback g)
    (GenusZero.of_isPullback (IsPullback.of_hasPullback Q.toBase g) hQ)
    (Iso.refl _) (Category.id_comp _) (fun _ => Category.comp_id _) e he ?_ ?_
    _ w (yoneda.map t) hp a a' r r' ?_ ?_
  · intro j
    refine hsec _ _ (PointedPrestableFamily.pullback_marking_snd _ _ _)
      (PointedPrestableFamily.pullback_marking_snd _ _ _) ?_
    erw [← yoneda.map_comp_assoc _ (pullback.fst Q'.toBase g') p',
      ← yoneda.map_comp_assoc _ (pullback.fst Q.toBase g) p,
      PointedPrestableFamily.pullback_marking_fst, PointedPrestableFamily.pullback_marking_fst]
    exact hm j
  · erw [Iso.refl_hom, Category.comp_id]
    symm
    refine hsec _ _ (pullback.lift_snd _ _ _) (pullback.lift_snd _ _ _) ?_
    erw [← yoneda.map_comp_assoc _ (pullback.fst Q'.toBase g') p',
      ← yoneda.map_comp_assoc _ (pullback.fst Q.toBase g) p,
      pullback.lift_fst, pullback.lift_fst]
    exact hd
  · erw [Iso.refl_hom, Category.comp_id]
    exact hr
  · erw [yoneda.map_comp_assoc, hep]
    exact hr'

end HodgeAtoms.Stack
