module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_fiber_condition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_condition_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.hilbert_polynomial_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.projective_base_change
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import Hironaka.Scheme.ProjectiveBundle.Proper

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.HilbertGraph

/-- The fibre of a family embedded in a product is the inverse image of the family in the fibre of
the product. -/
private theorem isPullback_fibre {B W T K C : Scheme.{0}} {w : W ⟶ B} {t : T ⟶ B}
    (δ : C ⟶ pullback t w) (y : K ⟶ T)
    (e₁ : pullback (δ ≫ pullback.fst t w) y ⟶ pullback w (y ≫ t))
    (h₁ : e₁ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ δ ≫ pullback.snd t w)
    (h₂ : e₁ ≫ pullback.snd _ _ = pullback.snd _ _) :
    ∃ m : pullback w (y ≫ t) ⟶ pullback t w, IsPullback e₁ (pullback.fst _ _) m δ := by
  let m : pullback w (y ≫ t) ⟶ pullback t w :=
    pullback.lift (pullback.snd _ _ ≫ y) (pullback.fst _ _)
      (by rw [Category.assoc, ← pullback.condition])
  have hm₁ : m ≫ pullback.fst t w = pullback.snd _ _ ≫ y := pullback.lift_fst _ _ _
  have hm₂ : m ≫ pullback.snd t w = pullback.fst _ _ := pullback.lift_snd _ _ _
  have hm : IsPullback m (pullback.snd w (y ≫ t)) (pullback.fst t w) y := by
    refine IsPullback.of_right ?_ hm₁ (IsPullback.of_hasPullback t w).flip
    rw [hm₂]
    exact IsPullback.of_hasPullback w (y ≫ t)
  have hsq : pullback.fst (δ ≫ pullback.fst t w) y ≫ δ = e₁ ≫ m := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, hm₁, ← Category.assoc e₁, h₂, pullback.condition]
    · rw [Category.assoc, Category.assoc, hm₂, h₁]
  refine ⟨m, IsPullback.of_right ?_ hsq.symm hm.flip⟩
  rw [h₂]
  exact (IsPullback.of_hasPullback (δ ≫ pullback.fst t w) y).flip

/-- A closed embedded flat family satisfies the Hilbert condition when the structure sheaves of its
geometric fibres have the given bihomogeneous Hilbert polynomial for the restricted line
bundles. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.graph_hilbert_condition"]
theorem hilbertFiberCondition_ker {B W : Scheme.{0}} (w : W ⟶ B) [IsGrothendieckProjective w]
    (L₁ L₂ : InvertibleSheaf W) (poly : MvPolynomial (Fin 2) ℚ) (T : Over B) {C : Scheme.{0}}
    (δ : C ⟶ pullback T.hom w) [IsClosedImmersion δ]
    {π : C ⟶ T.left} (hπ : δ ≫ pullback.fst T.hom w = π)
    [Flat π] [LocallyOfFinitePresentation π]
    (h : ∀ (K : Type) [Field K] [IsAlgClosed K] (y : Spec (.of K) ⟶ T.left),
      letI : (pullback π y).Over (Spec (.of K)) := ⟨pullback.snd _ y⟩
      ∃ (_ : IsGrothendieckProjective
          (pullback π y ↘ Spec (.of K)))
        (M₁ M₂ : InvertibleSheaf (pullback π y)),
        Nonempty ((InvertibleSheaf.pullback
          (pullback.fst π y ≫ δ ≫ pullback.snd T.hom w)).obj L₁ ≅ M₁) ∧
        Nonempty ((InvertibleSheaf.pullback
          (pullback.fst π y ≫ δ ≫ pullback.snd T.hom w)).obj L₂ ≅ M₂) ∧
        HasBihomogeneousHilbertPolynomial K (pullback π y)
          (InvertibleSheaf.trivial _).obj M₁ M₂ poly) :
    hilbertFiberCondition W w L₁ L₂ poly T δ.ker := by
  subst hπ
  obtain ⟨κ, hκ⟩ : ∃ κ : C ≅ δ.ker.subscheme, κ.hom ≫ δ.ker.subschemeι = δ :=
    ⟨asIso δ.toImage, δ.toImage_imageι⟩
  have hz : δ.ker.subschemeι ≫ pullback.fst T.hom w = κ.inv ≫ δ ≫ pullback.fst T.hom w := by
    rw [Iso.eq_inv_comp, ← Category.assoc, hκ]
  refine ⟨by rw [hz]; infer_instance, by rw [hz]; infer_instance, fun K _ _ y => ?_⟩
  intro σ WK z Z e
  letI : (pullback (δ ≫ pullback.fst T.hom w) y).Over (Spec (.of K)) := ⟨pullback.snd _ y⟩
  obtain ⟨hproj, M₁, M₂, ⟨ε₁⟩, ⟨ε₂⟩, hP⟩ := h K y
  have hWK : IsGrothendieckProjective (pullback.snd w σ) :=
    isGrothendieckProjective_pullback_snd w σ
  refine ⟨hWK, ?_⟩
  letI : WK.Over (Spec (.of K)) := ⟨pullback.snd w σ⟩
  letI : IsGrothendieckProjective (WK ↘ Spec (.of K)) := hWK
  let i : pullback (δ ≫ pullback.fst T.hom w) y ≅ Z :=
    asIso (pullback.map (δ ≫ pullback.fst T.hom w) y z y κ.hom (𝟙 _) (𝟙 _)
      (by rw [Category.comp_id, ← Category.assoc, hκ]) (by simp))
  have hi₁ : i.hom ≫ pullback.fst z y = pullback.fst _ _ ≫ κ.hom := pullback.lift_fst _ _ _
  have hi₂ : i.hom ≫ pullback.snd z y = pullback.snd _ _ :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have he₁ : (i.hom ≫ e) ≫ pullback.fst w σ = pullback.fst _ _ ≫ δ ≫ pullback.snd T.hom w := by
    rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hi₁, Category.assoc,
      ← Category.assoc κ.hom, hκ]
  have he₂ : (i.hom ≫ e) ≫ pullback.snd w σ = pullback.snd _ _ := by
    rw [Category.assoc, pullback.lift_snd, hi₂]
  obtain ⟨m, hm⟩ := isPullback_fibre δ y (i.hom ≫ e) he₁ he₂
  haveI : IsClosedImmersion (i.hom ≫ e) := MorphismProperty.of_isPullback hm.flip inferInstance
  haveI : (i.hom ≫ e).IsOver (Spec (.of K)) := ⟨he₂⟩
  have res : ∀ (L : InvertibleSheaf W) (M : InvertibleSheaf _),
      ((InvertibleSheaf.pullback
        (pullback.fst (δ ≫ pullback.fst T.hom w) y ≫ δ ≫ pullback.snd T.hom w)).obj L ≅ M) →
      Nonempty ((InvertibleSheaf.pullback (i.hom ≫ e)).obj
        ((InvertibleSheaf.pullback (pullback.fst w σ)).obj L) ≅ M) := fun L M ε =>
    ⟨(InvertibleSheaf.pullbackCompIsoOfEq he₁).app L ≪≫ ε⟩
  obtain ⟨ρ₁⟩ := res L₁ M₁ ε₁
  obtain ⟨ρ₂⟩ := res L₂ M₂ ε₂
  let t : (Scheme.Modules.pushforward e).obj (SheafOfModules.unit Z.ringCatSheaf) ≅
      (Scheme.Modules.pushforward (i.hom ≫ e)).obj (InvertibleSheaf.trivial _).obj :=
    (Scheme.Modules.pushforward e).mapIso (pushforwardUnitIsoOfIso i).symm ≪≫
      (Scheme.Modules.pushforwardComp i.hom e).app _ ≪≫
      (Scheme.Modules.pushforward (i.hom ≫ e)).mapIso (InvertibleSheaf.trivialObjIsoUnit _).symm
  exact hasBihomogeneousHilbertPolynomial_pushforward K (i.hom ≫ e) t _ _ ρ₁ ρ₂ poly hP

end HodgeAtoms.HilbertGraph
