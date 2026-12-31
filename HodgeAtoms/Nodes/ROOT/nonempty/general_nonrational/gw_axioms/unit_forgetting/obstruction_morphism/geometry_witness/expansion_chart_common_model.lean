module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_data_public.Family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family_category
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.expansion_chart_pullback_presheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.expansion_chart_compare_iso
import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.pullback
public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

open MarkedCurveSections

universe u v

/-- Scheme charts of the same presheaf with compatible markings and
extra section admit a common marked model on every overlap. -/
@[blueprint "HodgeAtoms.Stack.expansion_chart_common_model"]
theorem expansion_chart_common_model {S : Scheme.{u}} {n : ℕ} {ι : Type v} {U : ι → Scheme.{u}}
    (f : ∀ i, U i ⟶ S)
    {W : Scheme.{u}ᵒᵖ ⥤ Type u} (w : W ⟶ yoneda.obj S)
    (Q : ∀ i, PointedPrestableFamily (U i) n)
    (p : ∀ i, yoneda.obj (Q i).total ⟶ W)
    (δ : ∀ i, U i ⟶ (Q i).total) (hδ : ∀ i, δ i ≫ (Q i).toBase = 𝟙 _)
    (hQ : ∀ i, GenusZero (Q i).toBase)
    (hp : ∀ i, IsPullback (p i) (yoneda.map (Q i).toBase) w (yoneda.map (f i)))
    (m : Fin n → (yoneda.obj S ⟶ W))
    (hm : ∀ i l, yoneda.map ((Q i).marking l) ≫ p i = yoneda.map (f i) ≫ m l)
    (d : yoneda.obj S ⟶ W)
    (hd : ∀ i, yoneda.map (δ i) ≫ p i = yoneda.map (f i) ≫ d) :
    ∀ (T : Scheme.{u}) (t : T ⟶ S) (i j : ι) (g : T ⟶ U i) (k : T ⟶ U j),
      g ≫ f i = t → k ≫ f j = t →
      ∃ (R : PointedPrestableFamily T n) (z : yoneda.obj R.total ⟶ W)
        (b : pullback (Q i).toBase g ≅ R.total) (d : pullback (Q j).toBase k ≅ R.total),
        GenusZero R.toBase ∧ IsPullback z (yoneda.map R.toBase) w (yoneda.map t) ∧
        b.hom ≫ R.toBase = pullback.snd (Q i).toBase g ∧
        (∀ l, ((Q i).pullback g).marking l ≫ b.hom = R.marking l) ∧
        d.hom ≫ R.toBase = pullback.snd (Q j).toBase k ∧
        (∀ l, ((Q j).pullback k).marking l ≫ d.hom = R.marking l) ∧
        yoneda.map b.hom ≫ z = yoneda.map (pullback.fst (Q i).toBase g) ≫ p i ∧
        yoneda.map d.hom ≫ z = yoneda.map (pullback.fst (Q j).toBase k) ≫ p j ∧
        pullback.lift (g ≫ δ i) (𝟙 T)
          (by rw [Category.assoc, hδ, Category.comp_id, Category.id_comp]) ≫ b.hom =
        pullback.lift (k ≫ δ j) (𝟙 T)
          (by rw [Category.assoc, hδ, Category.comp_id, Category.id_comp]) ≫ d.hom := by
  intro T t i j g k hg hk
  have hi := expansion_chart_pullback_presheaf _ _ _ _ hg W _ _ (hp i)
  have hj := expansion_chart_pullback_presheaf _ _ _ _ hk W _ _ (hp j)
  obtain ⟨e, he, he', hsec⟩ := expansion_chart_compare_iso hj hi
  have project {a : ι} (u : T ⟶ U a) (hu : u ≫ f a = t)
      (s : U a ⟶ (Q a).total) (x : T ⟶ pullback (Q a).toBase u)
      (hx : x ≫ pullback.fst _ _ = u ≫ s)
      (r : yoneda.obj S ⟶ W) (hr : yoneda.map s ≫ p a = yoneda.map (f a) ≫ r) :
      yoneda.map x ≫ yoneda.map (pullback.fst _ _) ≫ p a = yoneda.map t ≫ r := by
    rw [← yoneda.map_comp_assoc, hx, yoneda.map_comp_assoc, hr, ← yoneda.map_comp_assoc, hu]
  refine ⟨(Q i).pullback g, _, Iso.refl _, e, GenusZero.of_isPullback
    (IsPullback.of_hasPullback (Q i).toBase g) (hQ i), hi, Category.id_comp _,
    fun l => Category.comp_id _, he, ?_, ?_, he', ?_⟩
  · intro l
    refine hsec _ _ (PointedPrestableFamily.pullback_marking_snd _ _ _)
      (PointedPrestableFamily.pullback_marking_snd _ _ _) ?_
    exact (project k hk _ _ (PointedPrestableFamily.pullback_marking_fst _ _ _) _ (hm j l)).trans
      (project g hg _ _ (PointedPrestableFamily.pullback_marking_fst _ _ _) _ (hm i l)).symm
  · erw [Iso.refl_hom, yoneda.map_id, Category.id_comp]
  · erw [Iso.refl_hom, Category.comp_id]
    symm
    refine hsec _ _ (pullback.lift_snd _ _ _) (pullback.lift_snd _ _ _) ?_
    exact (project k hk _ _ (pullback.lift_fst _ _ _) _ (hd j)).trans
      (project g hg _ _ (pullback.lift_fst _ _ _) _ (hd i)).symm

end HodgeAtoms.Stack
