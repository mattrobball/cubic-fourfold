module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.good_pair_principal_projection
public import HodgeAtoms.Nodes.«def».stack_layer.absolute_edidin_graham_mixed_spaces
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
public import HodgeAtoms.Nodes.«def».stack_layer.edidin_graham_relative_mixed_spaces.induced_diagram
import HodgeAtoms.Nodes.«def».stack_layer.absolute_edidin_graham_mixed_spaces.api
import HodgeAtoms.Nodes.Concepts.absolute_mixed_stage_base_smooth
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.base_lift
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.rank_inputs.api
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.stage_base
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.effective
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.«def».chow.good_pair_quotient_smooth
import HodgeAtoms.Nodes.Concepts.stable_map_universal_target_under_postcomposition.two_fiber_product_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false

local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z

/-- Maps to a stack equivalent to a scheme have at most one comparison, and
they are isomorphic when their composites to the scheme are. -/
theorem cells_to_schemeEquiv {K W : StackInGroupoids.{0}} {B : Scheme.{0}}
    (s : StackInGroupoids.Hom W (schemeStack B)) (hs : s.IsFiberwiseEquiv) (x y : St K ⟶ St W) :
    (∀ c c' : x ≅ y, c = c') ∧
      (Nonempty ((x ≫ s : St K ⟶ St (schemeStack B)) ≅ y ≫ s) → Nonempty (x ≅ y)) := by
  have hs' : ∀ V : LocallyDiscrete Scheme.{0}ᵒᵖ, (s.app V).toFunctor.IsEquivalence :=
    fun ⟨⟨T⟩⟩ => (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp hs T
  have thin (V : LocallyDiscrete Scheme.{0}ᵒᵖ)
      {x y : (schemeStack B).toSchPseudofunctor.obj V} (p q : x ⟶ y) : p = q :=
    Discrete.hom_eq (X := x.down) (Y := y.down)
  constructor
  · intro c c'
    apply Iso.ext
    refine Pseudofunctor.StrongTrans.homCategory.ext fun V => Cat.Hom₂.ext ?_
    refine NatTrans.ext (funext fun z => (s.app V).toFunctor.map_injective ?_)
    exact thin V _ _
  · rintro ⟨c⟩
    let e := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence s
    have unit : 𝟙 (St W) ≅ s ≫ e.inv := e.unit
    exact ⟨(ρ_ x).symm ≪≫ whiskerLeftIso x unit ≪≫ (α_ x s e.inv).symm ≪≫
      whiskerRightIso c e.inv ≪≫ α_ y s e.inv ≪≫ whiskerLeftIso y unit.symm ≪≫ ρ_ y⟩

/-- If b lifts a map along s, a map whose composite with s factors through that
map has the same composite with s as the corresponding map through b. -/
theorem nonempty_liftFactor {K U W C : SchPseudofunctor.{0}} {x : K ⟶ W} {s : W ⟶ C}
    {ρ : K ⟶ U} {π₀ : U ⟶ C} {b : U ⟶ W} (y : x ≫ s ≅ ρ ≫ π₀) (hb : b ≫ s ≅ π₀) :
    Nonempty (x ≫ s ≅ (ρ ≫ b) ≫ s) :=
  ⟨y ≪≫ (whiskerLeftIso (B := SchPseudofunctor.{0}) ρ hb).symm ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{0}) ρ b s).symm⟩

variable {k : Type} [Field k] {r : ℕ} {v d : ℤ} {Q : StackOver (Spec (CommRingCat.of k))}
  (q : StackOver.Hom Q (quotientStackOver
    (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))))
    (Over.mk (𝟙 (Spec (CommRingCat.of k))))))
  (a c : EdidinGrahamStablePair (K := k) r v d)

/-- Maps to the base of an absolute mixed stage have at most one comparison,
and are isomorphic when their composites to the pair quotient are. -/
theorem absoluteMixedStageBase_cells {K : StackInGroupoids.{0}}
    (x y : St K ⟶ St (a.mixed (absoluteEdidinGrahamMixedSpaces q).baseAction).X) :
    let s := (StackOver.twoFibreProductSnd (absoluteEdidinGrahamMixedSpaces q).baseAction
      a.classifying).left
    (∀ c c' : x ≅ y, c = c') ∧
      (Nonempty ((x ≫ s : St K ⟶ St (schemeStack a.pair.quotient.left)) ≅ y ≫ s) →
        Nonempty (x ≅ y)) := by
  let BT := quotientStackOver (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))))
    (Over.mk (𝟙 (Spec (CommRingCat.of k))))
  have aux : ∀ (B : StackOver (Spec (CommRingCat.of k))) (s : StackOver.Hom B BT),
      B = BT → HEq s (𝟙 (StackOver.toOver BT)) →
      (StackOver.twoFibreProductSnd s a.classifying).left.IsFiberwiseEquiv := by
    intro B s h hs
    subst B
    cases eq_of_heq hs
    exact StackInGroupoids.twoFiberProduct.isFiberwiseEquiv_snd_id (Z := BT.X) (g := a.classifying.left)
  exact cells_to_schemeEquiv _ (aux _ _ (absoluteEdidinGrahamMixedSpaces_base (q := q))
    (absoluteEdidinGrahamMixedSpaces_baseAction_heq (q := q))) x y

/-- The common principal cover is representable over the common stage, and
some surjective étale scheme chart of the common stage lifts to it. -/
theorem goodPairCommonLiftAtlas (hZ : IsDeligneMumford (a.common c q).X) :
    let π := (StackOver.twoFibreProductFst (a.commonFst c q) (a.principalProjection q)).left
    IsRepresentableWith (fun _ _ _ => True) π ∧
    ∃ (A : Scheme.{0}) (l : StackInGroupoids.Hom (schemeStack A)
        (StackOver.twoFibreProduct (a.commonFst c q) (a.principalProjection q)).X),
      IsRepresentableWith (HoldsViaSome @Etale) (l.vcomp π) ∧
      IsRepresentableWith (HoldsViaSome @Surjective) (l.vcomp π) := by
  intro π
  let G := Grp.X (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r)))
  let U := a.pair.torsorObject
  let g : StackInGroupoids.Hom (a.common c q).X (a.mixed q).X := (a.commonFst c q).left
  let z : StackInGroupoids.Hom (a.mixed q).X (schemeStack a.pair.quotient.left) :=
    (StackOver.twoFibreProductSnd q a.classifying).left
  let cov : StackInGroupoids.Hom (a.principalCover q).X (a.mixed q).X := (a.principalProjection q).left
  constructor
  · have h : IsRepresentableWith (HoldsViaSome @Surjective) cov :=
      twoFiberProductFst_isRepresentableWith_gen z (schemeStackMap U.π.left)
        (fun _ => inferInstance) (fun _ => inferInstance)
        (schemeStackMap_of_stableUnderBaseChange (@Surjective) U.π.left U.isTorsor.isSurjective)
    have h' : IsRepresentableWith (HoldsViaSome @Surjective) π :=
      twoFiberProductFst_isRepresentableWith_gen g cov
        (fun _ => inferInstance) (fun _ => inferInstance) h
    exact ⟨h'.1, h'.2.1, fun T t => ⟨(h'.2.2 T t).choose, trivial⟩⟩
  · have : SmoothOfRelativeDimension r G.hom :=
      splitTorusGroup_smoothOfRelativeDimension (k := k) (r := r)
    have : IsFppfGTorsor (G := G) U.π := U.isTorsor
    have : SmoothOfRelativeDimension r U.π.left :=
      fppfTorsor_smoothOfRelativeDimension (G := G) U.π
    have : Smooth U.π.left := SmoothOfRelativeDimension.smooth r _
    have : Surjective U.π.left := U.isTorsor.isSurjective
    obtain ⟨A, l, he, hs⟩ := etaleAtlasOfSmoothPullback U.π.left hZ (g.vcomp z)
    let F : StackInGroupoids.Hom (twoFibreProductStack (g.vcomp z) (schemeStackMap U.π.left))
        (a.common c q).X := TauCeti.Stack.twoFiberProduct.fst.{1, 0} _ _
    let E : StackInGroupoids.Hom (twoFibreProductStack (g.vcomp z) (schemeStackMap U.π.left))
        (schemeStack U.E.left) := TauCeti.Stack.twoFiberProduct.snd.{1, 0} _ _
    let κ : ((F.vcomp g) ≫ z : St _ ⟶ St (schemeStack a.pair.quotient.left)) ≅
        E ≫ schemeStackMap U.π.left :=
      Bicategory.associator (B := SchPseudofunctor.{0}) F g z ≪≫ twoFibreProductComm.{0, 1} (g.vcomp z) (schemeStackMap U.π.left)
    let w : StackInGroupoids.Hom (twoFibreProductStack (g.vcomp z) (schemeStackMap U.π.left))
        (a.principalCover q).X :=
      TauCeti.Stack.twoFiberProduct.lift.{1, 0} z (schemeStackMap U.π.left) (F.vcomp g) E κ
    have hw : w.vcomp cov = F.vcomp g := twoFiberProduct_lift_comp_fst_eq _ _ _
    let y : StackInGroupoids.Hom (twoFibreProductStack (g.vcomp z) (schemeStackMap U.π.left))
        (StackOver.twoFibreProduct (a.commonFst c q) (a.principalProjection q)).X :=
      TauCeti.Stack.twoFiberProduct.lift.{1, 0} g cov F w (eqToIso hw.symm)
    have hy : y.vcomp π = F := twoFiberProduct_lift_comp_fst_eq _ _ _
    refine ⟨A, l.vcomp y, ?_⟩
    have ht : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := St (schemeStack A)) (G := St (a.common c q).X)) (l.vcomp F) ((l.vcomp y).vcomp π) := by
      rw [← hy]
      exact (Bicategory.associator (B := SchPseudofunctor.{0}) l y π).symm
    exact ⟨isRepresentableWith_of_iso ht he, isRepresentableWith_of_iso ht hs⟩

end HodgeAtoms.Stack
