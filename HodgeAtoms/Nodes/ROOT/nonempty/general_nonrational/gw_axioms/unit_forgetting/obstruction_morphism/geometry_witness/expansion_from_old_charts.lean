module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_data_public.Family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family_category
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.expansion_chart_common_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.expansion_chart_lift_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.expansion_chart_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.prestable_expansion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription
public import Mathlib.CategoryTheory.Sites.Descent.IsStack

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

open MarkedCurveSections

universe u v

/-- An extra section of a curve with genus-zero marked scheme charts
admits a global expanded family with compatible local contractions. -/
@[blueprint "HodgeAtoms.Stack.expansion_from_old_charts"]
theorem expansion_from_old_charts {S : Scheme.{u}} {n : ℕ} {ι : Type v} {U : ι → Scheme.{u}}
    (f : ∀ i, U i ⟶ S) (hf : Sieve.ofArrows U f ∈ Scheme.fppfTopology S)
    {W : Scheme.{u}ᵒᵖ ⥤ Type u} (w : W ⟶ yoneda.obj S)
    (Q : ∀ i, PointedPrestableFamily (U i) n)
    (p : ∀ i, yoneda.obj (Q i).total ⟶ W)
    (hQ : ∀ i, GenusZero (Q i).toBase)
    (hp : ∀ i, IsPullback (p i) (yoneda.map (Q i).toBase) w (yoneda.map (f i)))
    (m : Fin n → (yoneda.obj S ⟶ W))
    (hm : ∀ i l, yoneda.map ((Q i).marking l) ≫ p i = yoneda.map (f i) ≫ m l)
    (d : yoneda.obj S ⟶ W)
    (hd : d ≫ w = 𝟙 _) :
    let A := markedCurveStack.{u} (n + 1)
    ∃ (δ : ∀ i, U i ⟶ (Q i).total) (hδ : ∀ i, δ i ≫ (Q i).toBase = 𝟙 _)
      (F : ∀ i, PrestableMap (Q i).toBase (n + 1)),
      (∀ i, yoneda.map (δ i) ≫ p i = yoneda.map (f i) ≫ d) ∧
      (∀ i, GenusZero (F i).curve.toBase) ∧ (∀ i, (F i).IsStableMap) ∧
      (∀ i, (F i).curve.marking 0 ≫ (F i).map = δ i) ∧
      (∀ i (l : Fin n), (F i).curve.marking l.succ ≫ (F i).map = (Q i).marking l) ∧
      (∀ i, IsForgottenMarkFiberContraction (F i)
        (⟨Q i, 𝟙 _, Category.id_comp _⟩ : PrestableMap (Q i).toBase n) 0 (F i).map (F i).w) ∧
      (∀ i, extraMarkFiberDescription (Nat.succ_pos n)
        (PrestableMap.const (q := 𝟙 (U i)) (F i).curve (𝟙 _) (by simp))
        (PrestableMap.const (q := 𝟙 (U i)) (Q i) (𝟙 _) (by simp))
        (Iso.refl (U i)) (F i).map (F i).w (δ i) (hδ i)) ∧
    ∃ (M : Family (n + 1) S) (X : ∀ i, Family (n + 1) (U i))
      (a : ∀ i, familyOf (X i) ≅ MarkedCurveFamily.ofPointed (F i).curve)
      (e : ∀ i, (A.map (f i).op.toLoc).toFunctor.obj M ≅ X i),
      let r := fun i => (a i).hom.1.left.hom ≫ yoneda.map (F i).map ≫ p i
      ∀ (T : Scheme.{u}) (t : T ⟶ S) (i j : ι) (g : T ⟶ U i) (k : T ⟶ U j)
        (hg : g ≫ f i = t) (hk : k ≫ f j = t),
      ∃ m : (A.map g.op.toLoc).toFunctor.obj (X i) ⟶ (A.map k.op.toLoc).toFunctor.obj (X j),
        ((familyHom m).left.hom ≫ pullback.fst (familyOf (X j)).space.hom.hom (yoneda.map k) ≫ r j =
          pullback.fst (familyOf (X i)).space.hom.hom (yoneda.map g) ≫ r i) ∧
        (A.map g.op.toLoc).toFunctor.map (e i).hom ≫ m =
          ((A.toDescentData f).obj M).hom t g k hg hk ≫
            (A.map k.op.toLoc).toFunctor.map (e j).hom := by
  intro A
  choose δ hδ hδp using fun i =>
    (expansion_chart_lift_section _ _ W _ w (hp i) d hd).exists
  have localExpansion (i : ι) :
      ∃ F : PrestableMap (Q i).toBase (n + 1),
        GenusZero F.curve.toBase ∧ F.IsStableMap ∧ F.curve.marking 0 ≫ F.map = δ i ∧
        (∀ l : Fin n, F.curve.marking l.succ ≫ F.map = (Q i).marking l) ∧
        IsForgottenMarkFiberContraction F
          (⟨Q i, 𝟙 _, Category.id_comp _⟩ : PrestableMap (Q i).toBase n) 0 F.map F.w ∧
        extraMarkFiberDescription (Nat.succ_pos n)
          (PrestableMap.const (q := 𝟙 (U i)) F.curve (𝟙 _) (by simp))
          (PrestableMap.const (q := 𝟙 (U i)) (Q i) (𝟙 _) (by simp))
          (Iso.refl (U i)) F.map F.w (δ i) (hδ i) := by
    obtain ⟨F, r, hr, eq, h, hs, h0, hm, hc, hx, -⟩ :=
      exists_unique_prestableExpansion_up_to_iso (Q i) (hQ i) (δ i) (hδ i)
    subst r
    exact ⟨F, h, hs, h0, hm, hc, hx⟩
  choose F hF sF h0 hs hc hx using localExpansion
  exact ⟨δ, hδ, F, hδp, hF, sF, h0, hs, hc, hx,
    expansion_chart_descent f hf w Q p δ hδ F hF sF h0 hs hc
      (expansion_chart_common_model f w Q p δ hδ hQ hp m hm d hδp)⟩

end HodgeAtoms.Stack
