module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_lift
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_mono
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_glue_full
import HodgeAtoms.Nodes.«def».stack_layer.flat_stack_hom_descent
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.faithful_of_smooth_cover
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.faces_support
import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.open_lift
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.closed_immersion_twoFibreProductFst
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.two_fibre_product_dm_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_gysin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
set_option quotPrecheck false
/-- The functor of a map of stacks on the objects over a scheme. -/
local notation "at(" f "," T ")" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op T⟩)
local notation "Cell(" A "," B ";" f "," g ")" => Nonempty (@Iso
  (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
  Pseudofunctor.StrongTrans.homCategory f g)
/-- The value of the stable maps at the mark `i`. -/
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))
/-- The map from the matched stack to `X` given by `x` on `P`. -/
local notation "matched(" test "," ι "," x "," X ")" =>
  ((show (StackOver.twoFibreProduct test ι).toOver ⟶ StackOver.toOver X from
    StackOver.twoFibreProductFst test ι ≫ x) : StackOver.Hom (StackOver.twoFibreProduct test ι) X)

/-- Values in a scheme that agree on a part of a product agree as maps on this part. -/
theorem nonempty_matched_cell {C : Type*} [Bicategory C] {Q P X₁ X₂ V V₁ V₂ Y W : C} (f : Q ⟶ P)
    (x₁ : P ⟶ X₁) (x₂ : P ⟶ X₂) (v₁ : X₁ ⟶ V₁) (v₂ : X₂ ⟶ V₂) (π₁ : V₁ ⟶ Y) (π₂ : V₂ ⟶ Y) (t : P ⟶ V)
    (p₁ : V ⟶ V₁) (p₂ : V ⟶ V₂) (s : Q ⟶ W) (ι : W ⟶ V) (e₁ : t ≫ p₁ ≅ x₁ ≫ v₁) (e₂ : t ≫ p₂ ≅ x₂ ≫ v₂)
    (e : f ≫ t ≅ s ≫ ι) (h : ι ≫ p₁ ≫ π₁ ≅ ι ≫ p₂ ≫ π₂) :
    Nonempty ((f ≫ x₁) ≫ (v₁ ≫ π₁) ≅ (f ≫ x₂) ≫ (v₂ ≫ π₂)) := by
  have key : ∀ {X₁ V₁ : C} (x₁ : P ⟶ X₁) (v₁ : X₁ ⟶ V₁) (π₁ : V₁ ⟶ Y) (p₁ : V ⟶ V₁) (_ : t ≫ p₁ ≅ x₁ ≫ v₁),
      Nonempty ((f ≫ x₁) ≫ (v₁ ≫ π₁) ≅ s ≫ (ι ≫ p₁ ≫ π₁)) := fun x₁ v₁ π₁ p₁ e₁ =>
    ⟨Bicategory.associator f x₁ (v₁ ≫ π₁) ≪≫ Bicategory.whiskerLeftIso f
      ((Bicategory.associator x₁ v₁ π₁).symm ≪≫ Bicategory.whiskerRightIso e₁.symm π₁ ≪≫
        Bicategory.associator t p₁ π₁) ≪≫ (Bicategory.associator f t (p₁ ≫ π₁)).symm ≪≫
      Bicategory.whiskerRightIso e (p₁ ≫ π₁) ≪≫ Bicategory.associator s ι (p₁ ≫ π₁)⟩
  obtain ⟨a⟩ := key x₁ v₁ π₁ p₁ e₁
  obtain ⟨b⟩ := key x₂ v₂ π₂ p₂ e₂
  exact ⟨a ≪≫ Bicategory.whiskerLeftIso s h ≪≫ b.symm⟩

/-- Let `P` be the product of `X₁` and `X₂` over the base, and `Q` a full part of `P` consisting of the pairs whose
values in the scheme `Y` agree. Then `Q` is the fibre product of `X₁` and `X₂` over `Y`. -/
theorem isTwoCartesian_of_matched_part {Q P X₁ X₂ : StackInGroupoids.{0}} {S Y : Scheme.{0}}
    (f : StackInGroupoids.Hom Q P) (x₁ : StackInGroupoids.Hom P X₁) (x₂ : StackInGroupoids.Hom P X₂)
    (b₁ : StackInGroupoids.Hom X₁ (schemeStack S)) (b₂ : StackInGroupoids.Hom X₂ (schemeStack S))
    (hP : IsTwoCartesian x₁ x₂ b₁ b₂) (v₁ : StackInGroupoids.Hom X₁ (schemeStack Y))
    (v₂ : StackInGroupoids.Hom X₂ (schemeStack Y)) (c : StackInGroupoids.Hom (schemeStack Y) (schemeStack S))
    (h₁ : Cell(X₁,(schemeStack S);v₁.vcomp c,b₁)) (h₂ : Cell(X₂,(schemeStack S);v₂.vcomp c,b₂))
    (hf : ∀ T : Scheme.{0}, at(f,T).Faithful ∧ at(f,T).Full)
    (cell : Cell(Q,(schemeStack Y);(f.vcomp x₁).vcomp v₁,(f.vcomp x₂).vcomp v₂))
    (lift : ∀ (T : Scheme.{0}) (p : P.toSchPseudofunctor.obj ⟨op T⟩),
      Nonempty (at(v₁,T).obj (at(x₁,T).obj p) ≅ at(v₂,T).obj (at(x₂,T).obj p)) →
        ∃ q : Q.toSchPseudofunctor.obj ⟨op T⟩, Nonempty (at(f,T).obj q ≅ p)) :
    IsTwoCartesian (f.vcomp x₁) (f.vcomp x₂) v₁ v₂ := by
  obtain ⟨cell⟩ := cell
  refine isTwoCartesian_of_lift_isEquivalence _ _ _ _ cell fun b => ?_
  obtain ⟨T⟩ := b
  let L := ((TauCeti.Stack.twoFiberProduct.lift.{1, 0} v₁ v₂ (f.vcomp x₁) (f.vcomp x₂) cell).app ⟨op T⟩).toFunctor
  obtain ⟨hf₁, hf₂⟩ := hf T
  have hfaith : L.Faithful := ⟨fun {x y g g'} hg => at(f,T).map_injective
    ((qrrMatchingLift hP T (at(f,T).obj x) (at(f,T).obj y) _ _).unique
      ⟨congrArg (fun τ => τ.fst) hg, congrArg (fun τ => τ.snd) hg⟩ ⟨rfl, rfl⟩)⟩
  have hfull : L.Full := ⟨fun {x y} φ => by
    obtain ⟨g, ⟨hg₁, hg₂⟩, -⟩ := qrrMatchingLift hP T (at(f,T).obj x) (at(f,T).obj y) φ.fst φ.snd
    obtain ⟨k, rfl⟩ := at(f,T).map_surjective g
    exact ⟨k, CategoricalPullback.hom_ext hg₁ hg₂⟩⟩
  have hess : L.EssSurj := ⟨fun z => by
    obtain ⟨a₁⟩ := nonempty_iso_at h₁ T z.fst
    obtain ⟨a₂⟩ := nonempty_iso_at h₂ T z.snd
    obtain ⟨p, ⟨e₁⟩, ⟨e₂⟩⟩ := hP.exists_obj_of_iso z.fst z.snd (a₁.symm ≪≫ at(c,T).mapIso z.iso ≪≫ a₂)
    obtain ⟨q, ⟨e⟩⟩ := lift T p ⟨at(v₁,T).mapIso e₁ ≪≫ z.iso ≪≫ (at(v₂,T).mapIso e₂).symm⟩
    exact ⟨q, ⟨CategoricalPullback.mkIso (at(x₁,T).mapIso e ≪≫ e₁) (at(x₂,T).mapIso e ≪≫ e₂)
      (schemeStack_hom_subsingleton _ _ _)⟩⟩⟩
  exact { faithful := hfaith, full := hfull, essSurj := hess }

/-- **The cut stack is the fibre product over the target.** The stack of pairs of stable maps with equal values at
the two marks is the fibre product of the two evaluation maps. -/
theorem OneNodeCut.isTwoCartesian_value {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)} {n₁ n₂ k : ℕ}
    {i₁ : Fin n₁} {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k} (C : OneNodeCut Y β₁ β₂ β i₁ i₂ e) :
    IsTwoCartesian matched(C.test,C.ι,C.x,M(Y,n₁,β₁)).left matched(C.test,C.ι,C.y,M(Y,n₂,β₂)).left
      value(Y,n₁,β₁,i₁) value(Y,n₂,β₂,i₂) := by
  have ic : HodgeAtoms.Stack.IsClosedImmersion C.ι.left :=
    ((isStackRegularClosedImmersionOfCodimension_iff _ _).1 C.regular).1
  have base : ∀ (n : ℕ) (δ : H₂(Y)) (i : Fin n), Cell(M(Y,n,δ).X,(schemeStack S₀);
      Pseudofunctor.StrongTrans.vcomp value(Y,n,δ,i) (schemeStackMap Y.over.hom),M(Y,n,δ).toBase) := by
    intro n δ i
    have h₁ : (schemeStackMap (WidePullback.π (fun _ : Fin n => Y.over.hom) i)).vcomp (schemeStackMap Y.over.hom) =
        schemeStackMap (schemePower Y.over n).hom := by
      rw [← schemeStackMap_comp_eq]
      exact congrArg schemeStackMap (WidePullback.π_arrow (fun _ : Fin n => Y.over.hom) i)
    have h₂ : (evaluationProductMorphism Y n δ).left ≫ schemeStackMap (schemePower Y.over n).hom =
        M(Y,n,δ).toBase ≫ 𝟙 _ := (evaluationProductMorphism Y n δ).w
    exact ⟨Bicategory.associator (B := SchPseudofunctor.{0}) (evaluationProductMorphism Y n δ).left _ _ ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) _ (eqToIso h₁) ≪≫ eqToIso h₂ ≪≫
      Bicategory.rightUnitor (B := SchPseudofunctor.{0}) _⟩
  have inc₁ := C.inclusion
  have hι : ∀ (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (w), ((C.ι.left.app V).toFunctor.obj w).down.as =
      w.down.as ≫ pullback.lift _ _ _ := fun V w => by
    rw [inc₁]; exact schemeStackMap_point_down_as _ V w
  have pts : ∀ (T : Scheme.{0}) {X : Scheme.{0}} (a b : (schemeStack X).toSchPseudofunctor.obj ⟨op T⟩),
      Nonempty (a ≅ b) → a.down.as = b.down.as := fun T X a b h =>
    congrArg (fun z => z.down.as) (eq_of_hom_schemeFibre h.some.hom)
  refine isTwoCartesian_of_matched_part (StackOver.twoFibreProductFst C.test C.ι).left C.x.left C.y.left _ _
    C.product _ _ (schemeStackMap Y.over.hom) (base _ _ _) (base _ _ _)
    (isClosedImmersion_fibrewise_fullyFaithful _ (isClosedImmersion_twoFibreProductFst C.ι C.test ic)) ?_
    fun T p hp => ?_
  · obtain ⟨e₀⟩ := nonempty_iso_of_isTwoCartesian (twoFibreProduct_cartesian C.test C.ι)
    refine nonempty_matched_cell (C := SchPseudofunctor.{0}) (StackOver.twoFibreProductFst C.test C.ι).left C.x.left
      C.y.left (evaluationProductMorphism Y n₁ β₁).left (evaluationProductMorphism Y n₂ β₂).left _ _ C.test.left
      _ _ (StackOver.twoFibreProductSnd C.test C.ι).left C.ι.left C.value_left C.value_right e₀ (eqToIso ?_)
    change C.ι.left.vcomp ((schemeStackMap _).vcomp (schemeStackMap _)) =
      C.ι.left.vcomp ((schemeStackMap _).vcomp (schemeStackMap _))
    rw [← schemeStackMap_comp_eq, ← schemeStackMap_comp_eq, inc₁, ← schemeStackMap_comp_eq,
      ← schemeStackMap_comp_eq, pullback.lift_fst_assoc, pullback.lift_snd_assoc]
    exact congrArg schemeStackMap pullback.condition
  · have h := pts T _ _ hp
    have a₁ := pts T _ _ (nonempty_iso_at ⟨C.value_left⟩ T p)
    have a₂ := pts T _ _ (nonempty_iso_at ⟨C.value_right⟩ T p)
    have b₁ := schemeStackMap_point_down_as (pullback.fst (schemePower Y.over n₁).hom (schemePower Y.over n₂).hom)
      ⟨op T⟩ (at(C.test.left,T).obj p)
    have b₂ := schemeStackMap_point_down_as (pullback.snd (schemePower Y.over n₁).hom (schemePower Y.over n₂).hom)
      ⟨op T⟩ (at(C.test.left,T).obj p)
    have h' := (schemeStackMap_point_down_as (WidePullback.π (fun _ : Fin n₁ => Y.over.hom) i₁) ⟨op T⟩
      (at((evaluationProductMorphism Y n₁ β₁).left,T).obj (at(C.x.left,T).obj p))).symm.trans
        (h.trans (schemeStackMap_point_down_as (WidePullback.π (fun _ : Fin n₂ => Y.over.hom) i₂) ⟨op T⟩
          (at((evaluationProductMorphism Y n₂ β₂).left,T).obj (at(C.y.left,T).obj p))))
    let w := ULift.up (Discrete.mk (pullback.lift _ _ h'))
    obtain ⟨t⟩ := nonempty_schemeStack_iso_of_down_as_eq ⟨op T⟩ (at(C.test.left,T).obj p) (at(C.ι.left,T).obj w) (by
      rw [hι]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst]
        exact b₁.symm.trans (a₁.trans (pullback.lift_fst _ _ _).symm)
      · rw [Category.assoc, pullback.lift_snd]
        exact b₂.symm.trans (a₂.trans (pullback.lift_snd _ _ _).symm))
    obtain ⟨q, hq, -⟩ := (twoFibreProduct_cartesian C.test C.ι).exists_obj_of_iso p w t
    exact ⟨q, hq⟩

/-- The gluing map of a cut is fully faithful over every scheme. -/
theorem OneNodeCut.fullyFaithful_p {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)} (hβ : β₁ + β₂ = β)
    {n₁ n₂ k : ℕ} (hl : 2 ≤ n₁) (hr : 2 ≤ n₂) {i₁ : Fin n₁} {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k}
    (C : OneNodeCut Y β₁ β₂ β i₁ i₂ e) (T : Scheme.{0}) : at(C.p.left,T).Full ∧ at(C.p.left,T).Faithful :=
  qrrGluedVertical Y i₁ i₂ e hl hr β₁ β₂ β hβ _ _ _ C.isTwoCartesian_value C.p C.glue T

end HodgeAtoms
