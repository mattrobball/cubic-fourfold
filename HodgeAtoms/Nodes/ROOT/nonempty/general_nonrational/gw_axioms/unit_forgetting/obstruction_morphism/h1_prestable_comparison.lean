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
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.SplitEpi
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_stable_expansion_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_section_projection
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
open MarkedCurveSections
universe u

/-- Comparison with the inserted family for a specified identification of the
old marked curve carrying the extra section to the contracted first marking. -/
theorem forgettingPrestableExpansionComparison {S V : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    (F : PrestableMap q (n + 1)) (G : PrestableMap q n)
    (hF : GenusZero F.curve.toBase) (hG : GenusZero G.curve.toBase)
    (sF : F.IsStableMap) (sG : G.IsStableMap)
    (r : F.curve.total ⟶ G.curve.total) (hr : r ≫ G.curve.toBase = F.curve.toBase)
    (hfib : IsForgottenMarkFiberContraction F G 0 r hr)
    (hm : r ≫ G.map = F.map)
    (hs : ∀ i : Fin n, F.curve.marking i.succ ≫ r = G.curve.marking i)
    (hX : (MarkedCurveFamily.ofPointed F.curve).GenusZero)
    (Y : Family (n + 1) S)
    (A : MarkedCurveFamily S n) (e : A ≅ MarkedCurveFamily.ofPointed G.curve)
    (s : SplitEpi A.space.hom.hom)
    (hsec : s.section_ ≫ e.hom.1.left.hom = yoneda.map (F.curve.marking 0 ≫ r))
    (c₀ : (familyOf Y).space.left.obj ⟶ A.space.left.obj)
    (cover : Scheme.Cover.{u} Scheme.etalePrecoverage S)
    (hloc : ∀ j : cover.I₀, let T := cover.X j
      let g := cover.f j
      ∃ (P : PointedPrestableFamily T (n + 1)) (Q : PointedPrestableFamily T n)
        (a : (familyOf Y).pullback g ≅ MarkedCurveFamily.ofPointed P)
        (b : A.pullback g ≅ MarkedCurveFamily.ofPointed Q)
        (c : P.total ⟶ Q.total) (hc : c ≫ Q.toBase = P.toBase)
        (δ : T ⟶ Q.total) (hδ : δ ≫ Q.toBase = 𝟙 T),
        (s.pullback (yoneda.map g)).section_ ≫ b.hom.1.left.hom = yoneda.map δ ∧
        a.hom.1.left.hom ≫ yoneda.map c ≫ b.inv.1.left.hom ≫
          pullback.fst A.space.hom.hom (yoneda.map g) =
            pullback.fst (familyOf Y).space.hom.hom (yoneda.map g) ≫ c₀ ∧
        extraMarkFiberDescription (Nat.succ_pos n)
          (PrestableMap.const (q := 𝟙 T) P (𝟙 T) (by simp))
          (PrestableMap.const (q := 𝟙 T) Q (𝟙 T) (by simp)) (Iso.refl T) c hc δ hδ) :
    let X : Family (n + 1) S := (ShrinkHoms.functor
      ((markedCurveFamilies (n + 1)).obj ⟨op S⟩)).obj
        ⟨Core.mk (MarkedCurveFamily.ofPointed F.curve), hX⟩
    ∃! m : X ⟶ Y, (familyHom m).left.hom ≫ c₀ ≫ e.hom.1.left.hom = yoneda.map r := by
  intro X
  refine forgettingStableExpansionDescent F G hF hG sF sG r hr hfib hm hs hX Y
    (c₀ ≫ e.hom.1.left.hom) cover ?_
  intro j T g
  obtain ⟨P, Q, a, b, c, hc, δ, hδ, hd, ha, hx⟩ := hloc j
  let E := (MarkedCurveFamily.pullbackFunctor g n).mapIso e
  have hE : E.hom.1.left.hom ≫ pullback.fst (yoneda.map G.curve.toBase) (yoneda.map g) =
      pullback.fst A.space.hom.hom (yoneda.map g) ≫ e.hom.1.left.hom :=
    pullback.lift_fst _ _ _
  have hδ' := forgettingExpansionSectionProjection A g Q b s δ hd
  refine ⟨P, Q, a, E.symm ≪≫ b, c, hc, δ, hδ, ?_, ?_, hx⟩
  · change yoneda.map δ ≫ (b.inv.1.left.hom ≫ E.hom.1.left.hom) ≫ _ = _
    erw [Category.assoc b.inv.1.left.hom, hE, ← Category.assoc b.inv.1.left.hom,
      ← Category.assoc (yoneda.map δ), hδ', Category.assoc, hsec]
  · change a.hom.1.left.hom ≫ yoneda.map c ≫ (b.inv.1.left.hom ≫ E.hom.1.left.hom) ≫ _ = _
    erw [Category.assoc b.inv.1.left.hom, hE, ← Category.assoc b.inv.1.left.hom,
      ← Category.assoc (yoneda.map c), ← Category.assoc a.hom.1.left.hom, ha, Category.assoc]

end HodgeAtoms.Stack
