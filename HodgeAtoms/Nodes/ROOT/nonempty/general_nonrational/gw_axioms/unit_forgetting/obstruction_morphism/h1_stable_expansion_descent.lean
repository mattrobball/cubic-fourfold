module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family_category
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_data_public.Family
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_stable_expansion_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_cover_glue
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_pullback_rigid
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_genus_chart

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
open MarkedCurveSections
universe u

/-- A stabilization agrees uniquely with an expansion specified on an étale cover.
The expansion charts need only project to the prescribed old curve and section. -/
theorem forgettingStableExpansionDescent {S V : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    (F : PrestableMap q (n + 1)) (G : PrestableMap q n)
    (hF : GenusZero F.curve.toBase) (hG : GenusZero G.curve.toBase)
    (sF : F.IsStableMap) (sG : G.IsStableMap)
    (r : F.curve.total ⟶ G.curve.total) (hr : r ≫ G.curve.toBase = F.curve.toBase)
    (hfib : IsForgottenMarkFiberContraction F G 0 r hr)
    (hm : r ≫ G.map = F.map)
    (hs : ∀ i : Fin n, F.curve.marking i.succ ≫ r = G.curve.marking i)
    (hX : (MarkedCurveFamily.ofPointed F.curve).GenusZero)
    (Y : Family (n + 1) S)
    (c₀ : (familyOf Y).space.left.obj ⟶ yoneda.obj G.curve.total)
    (cover : Scheme.Cover.{u} Scheme.etalePrecoverage S)
    (hloc : ∀ j : cover.I₀, let T := cover.X j
      let g := cover.f j
      ∃ (P : PointedPrestableFamily T (n + 1)) (Q : PointedPrestableFamily T n)
        (a : (familyOf Y).pullback g ≅ MarkedCurveFamily.ofPointed P)
        (b : (MarkedCurveFamily.ofPointed G.curve).pullback g ≅ MarkedCurveFamily.ofPointed Q)
        (c : P.total ⟶ Q.total) (hc : c ≫ Q.toBase = P.toBase)
        (δ : T ⟶ Q.total) (hδ : δ ≫ Q.toBase = 𝟙 T),
        yoneda.map δ ≫ b.inv.1.left.hom ≫
          pullback.fst (yoneda.map G.curve.toBase) (yoneda.map g) =
            yoneda.map g ≫ yoneda.map (F.curve.marking 0 ≫ r) ∧
        a.hom.1.left.hom ≫ yoneda.map c ≫ b.inv.1.left.hom ≫
          pullback.fst (yoneda.map G.curve.toBase) (yoneda.map g) =
            pullback.fst (familyOf Y).space.hom.hom (yoneda.map g) ≫ c₀ ∧
        extraMarkFiberDescription (Nat.succ_pos n)
          (PrestableMap.const (q := 𝟙 T) P (𝟙 T) (by simp))
          (PrestableMap.const (q := 𝟙 T) Q (𝟙 T) (by simp)) (Iso.refl T) c hc δ hδ) :
    let X : Family (n + 1) S := (ShrinkHoms.functor
      ((markedCurveFamilies (n + 1)).obj ⟨op S⟩)).obj
        ⟨Core.mk (MarkedCurveFamily.ofPointed F.curve), hX⟩
    ∃! m : X ⟶ Y, (familyHom m).left.hom ≫ c₀ = yoneda.map r := by
  intro X
  refine forgettingComparison_glue_of_cover (X := X) (Y := Y) (yoneda.map r) c₀ cover ?_
    (fun j _ h => forgettingContraction_pullback_rigid hfib hF hG (h ≫ cover.f j))
  intro j g
  obtain ⟨P, Q, a, b, c, hc, δ, hδ, h0, ha, hx⟩ := hloc j
  have hP := genusZero_of_markedChart (familyOf Y)
    ((ShrinkHoms.inverse ((markedCurveFamilies (n+1)).obj ⟨op S⟩)).obj Y).property
    g (cover.map_prop j) P a
  obtain ⟨e, he⟩ := forgettingStableExpansionChart F G hF hG sF sG r hr hfib hm hs
    g Q b δ hδ h0 P hP c hc hx
  let E := ShrinkHoms.inverse ((markedCurveFamilies (n+1)).obj ⟨op (cover.X j)⟩)
  let D := ((markedCurveStack (n+1)).map g.op.toLoc).toFunctor
  let χ : E.obj (D.obj X) ⟶ E.obj (D.obj Y) :=
    ObjectProperty.homMk (Core.isoMk (e ≪≫ a.symm)).hom
  let m : D.obj X ⟶ D.obj Y := (ShrinkHoms.functor _).map χ
  have hm' : (familyHom m).left.hom = e.hom.1.left.hom ≫ a.inv.1.left.hom :=
    congrArg (fun t => t.hom.iso.hom.1.left.hom) (Equiv.symm_apply_apply (equivShrink _) χ)
  have hi : a.inv.1.left.hom ≫ a.hom.1.left.hom = 𝟙 _ :=
    congrArg (fun f : MarkedCurveFamily.ofPointed P ⟶ _ => f.1.left.hom) a.inv_hom_id
  refine ⟨m, ?_⟩
  erw [hm', ← ha, Category.assoc, ← Category.assoc a.inv.1.left.hom, hi, Category.id_comp]
  exact he

end HodgeAtoms.Stack
