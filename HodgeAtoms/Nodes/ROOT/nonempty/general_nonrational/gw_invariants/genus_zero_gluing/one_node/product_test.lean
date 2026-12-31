module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.boundary_cycle
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_eval
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.target_map_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.dm_two_fibre_product_fst_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.two_fibre_product_snd_is_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward_public.schemeStackOver_isProper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.base_change_points_two_fibre_product_homeomorph
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.quotient_label_support

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.AlgebraicGeometry.Spaces
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false
attribute [local instance] CategoryTheory.uliftCategory

local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))

/-- A stack over `B` whose structure morphism to the base stack is a proper morphism of
separated finite-type Deligne–Mumford stacks is a proper stack over `B`. -/
theorem isProperStack_of_isProperMorphismDMStacks_toBase {B : Scheme.{0}} {𝒳 : StackOver B}
    {p : StackOver.Hom 𝒳 (baseStackL B)}
    (h𝒳 : IsSeparatedDMFiniteType 𝒳) (hB : IsSeparatedDMFiniteType (baseStackL B))
    (hp : IsProperMorphismDMStacks h𝒳 hB p) (hpleft : p.left = 𝒳.toBase) :
    dmFiniteTypeProperStacks.IsProperStack 𝒳 := by
  refine ⟨h𝒳.2.2, h𝒳.2.1, ?_⟩
  intro T
  letI : TopologicalSpace (dmFiniteTypeProperStacks.baseChangePoints 𝒳 T) :=
    dmFiniteTypeProperStacks.baseChangePointsTopology 𝒳 T
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points
      (twoFibreProductStack 𝒳.toBase (schemeStackMap T.hom))) :=
    dmFiniteTypeProperStacks.pointsTopology _
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points (schemeStack T.left)) :=
    dmFiniteTypeProperStacks.pointsTopology _
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points
      (ofAlgSpace (AlgSpace.ofScheme.obj T.left))) :=
    dmFiniteTypeProperStacks.pointsTopology _
  letI : TopologicalSpace (dmFiniteTypeProperStacks.baseChangePoints 𝒳 (Over.mk T.hom)) :=
    dmFiniteTypeProperStacks.baseChangePointsTopology 𝒳 (Over.mk T.hom)
  obtain ⟨e, _heq, hcomm⟩ := baseChangePoints_homeomorph_twoFibreProduct 𝒳 T.left T.hom
  let j := Classical.choose (points_space_agreement_homeomorph (AlgSpace.ofScheme.obj T.left))
  have hclosed₀ := hp.2.2.2 T.left (schemeStackMap T.hom)
  have hclosed : IsClosedMap (Classical.choose (points_map_continuous
      (X := twoFibreProductStack 𝒳.toBase (schemeStackMap T.hom)) (Y := schemeStack T.left)
      (TauCeti.Stack.twoFiberProduct.snd 𝒳.toBase (schemeStackMap T.hom)))) := by
    have h := congrArg (fun q => @IsClosedMap _ _
      (dmFiniteTypeProperStacks.pointsTopology (twoFibreProductStack q (schemeStackMap T.hom)))
      (dmFiniteTypeProperStacks.pointsTopology (schemeStack T.left))
      (Classical.choose (points_map_continuous
        (X := twoFibreProductStack q (schemeStackMap T.hom)) (Y := schemeStack T.left)
        (TauCeti.Stack.twoFiberProduct.snd q (schemeStackMap T.hom))))) hpleft
    exact h ▸ hclosed₀
  have hfun : ∀ q, j (dmFiniteTypeProperStacks.baseChangePointsProjection 𝒳 T q) =
      Classical.choose (points_map_continuous
        (X := twoFibreProductStack 𝒳.toBase (schemeStackMap T.hom)) (Y := schemeStack T.left)
        (TauCeti.Stack.twoFiberProduct.snd 𝒳.toBase (schemeStackMap T.hom))) (e q) := by
    intro q
    have h := congrFun hcomm q
    simp only [Function.comp_apply] at h
    have h2 := congrArg ((isHomeomorph_stackPointsOfScheme_id T.left).homeomorph) h
    simp only [Homeomorph.apply_symm_apply] at h2
    exact h2.symm
  have hcomp : IsClosedMap (j ∘ dmFiniteTypeProperStacks.baseChangePointsProjection 𝒳 T) := by
    have hfun' : (⇑j) ∘ dmFiniteTypeProperStacks.baseChangePointsProjection 𝒳 T =
        Classical.choose (points_map_continuous
          (X := twoFibreProductStack 𝒳.toBase (schemeStackMap T.hom)) (Y := schemeStack T.left)
          (TauCeti.Stack.twoFiberProduct.snd 𝒳.toBase (schemeStackMap T.hom))) ∘ ⇑e :=
      funext hfun
    rw [hfun']
    exact hclosed.comp e.isClosedMap
  change IsClosedMap (dmFiniteTypeProperStacks.baseChangePointsProjection 𝒳 T)
  have hproj : dmFiniteTypeProperStacks.baseChangePointsProjection 𝒳 T =
      (⇑j.symm) ∘ ((⇑j) ∘ dmFiniteTypeProperStacks.baseChangePointsProjection 𝒳 T) := by
    funext q
    simp
  rw [hproj]
  exact j.symm.isClosedMap.comp hcomp



/-- The product of two stable-map stacks, with its proper evaluation map to the product of the
two powers of the target. -/
theorem stableMapProduct_evaluation (Y : SmoothProjectiveComplexVariety) (n₁ n₂ : ℕ)
    (β₁ β₂ : H₂(Y)) :
    let L := schemePower Y.over n₁
    let R := schemePower Y.over n₂
    let T := Over.mk (pullback.fst L.hom R.hom ≫ L.hom)
    let X := stableMapDMRealization Y n₁ β₁
    let X' := stableMapDMRealization Y n₂ β₂
    ∀ hT : IsSeparatedDMFiniteType (schemeOverStack T),
    ∃ (P : StackOver (Spec (.of ℂ))) (hP : IsSeparatedDMFiniteType P)
      (x : StackOver.Hom P X) (y : StackOver.Hom P X')
      (_ : IsTwoCartesian x.left y.left X.toBase X'.toBase)
      (test : StackOver.Hom P (schemeOverStack T)),
      IsProperMorphismDMStacks hP hT test ∧
      Nonempty ((test.left ≫ schemeStackMap (pullback.fst L.hom R.hom) :
        P.X.toSchPseudofunctor ⟶ (schemeStack L.left).toSchPseudofunctor) ≅
          x.left ≫ (evaluationProductMorphism Y n₁ β₁).left) ∧
      Nonempty ((test.left ≫ schemeStackMap (pullback.snd L.hom R.hom) :
        P.X.toSchPseudofunctor ⟶ (schemeStack R.left).toSchPseudofunctor) ≅
          y.left ≫ (evaluationProductMorphism Y n₂ β₂).left) := by
  intro _L _R _T _X _X' hT
  obtain ⟨_, _, hXft, hXdm, hXsep, hXprop⟩ := stableMapDMRealization_properties.{0} Y n₁ β₁
  obtain ⟨_, _, hX'ft, hX'dm, hX'sep, hX'prop⟩ := stableMapDMRealization_properties.{0} Y n₂ β₂
  have hX : IsSeparatedDMFiniteType (stableMapDMRealization Y n₁ β₁) := ⟨hXdm, hXsep, hXft⟩
  have hX' : IsSeparatedDMFiniteType (stableMapDMRealization Y n₂ β₂) := ⟨hX'dm, hX'sep, hX'ft⟩
  have hB : IsSeparatedDMFiniteType (baseStackL (Spec (.of ℂ))) := baseStackL_dm ℂ
  have hstr_sch {S Z B : Scheme.{0}} (f : Z ⟶ B)
      (z : (schemeStack Z).toSchPseudofunctor.obj ⟨op S⟩) :
      (⟨schemeStack Z, schemeStackMap f⟩ : StackOver B).str z =
        pt (yoneda.obj Z) z ≫ f := by
    change pt (yoneda.obj B) (((schemeStackMap f).app ⟨op S⟩).toFunctor.obj z) = _
    rw [pt_schemeStackMap_apply]
  have hstr_pt : ∀ {B : Scheme.{0}} (𝒳 : StackOver B) {S : Scheme.{0}}
      (x : 𝒳.X.toSchPseudofunctor.obj ⟨op S⟩), 𝒳.str x =
      pt (yoneda.obj B) ((𝒳.toBase.app ⟨op S⟩).toFunctor.obj x) := by
    intro B 𝒳 S x
    rfl
  have pt_map_eq {S Z : Scheme.{0}} {a b : (schemeStack Z).toSchPseudofunctor.obj ⟨op S⟩}
      (φ : a ⟶ b) : pt (yoneda.obj Z) a = pt (yoneda.obj Z) b := by
    have h1 : ∀ {S Z : Scheme.{0}} (z : (schemeStack Z).toSchPseudofunctor.obj ⟨op S⟩),
        pt (yoneda.obj Z) z = z.down.as := fun z => rfl
    rw [h1, h1]
    exact Discrete.eq_of_hom φ
  let P := StackOver.twoFibreProduct (toBaseHomL (stableMapDMRealization Y n₁ β₁))
    (toBaseHomL (stableMapDMRealization Y n₂ β₂))
  have hP : IsSeparatedDMFiniteType P := twoFibreProduct_dmFiniteType hX' hB hX _ _
  let fstP := StackOver.twoFibreProductFst (toBaseHomL (stableMapDMRealization Y n₁ β₁))
    (toBaseHomL (stableMapDMRealization Y n₂ β₂))
  let sndP := StackOver.twoFibreProductSnd (toBaseHomL (stableMapDMRealization Y n₁ β₁))
    (toBaseHomL (stableMapDMRealization Y n₂ β₂))
  have hprod : IsTwoCartesian fstP.left sndP.left (stableMapDMRealization Y n₁ β₁).toBase
      (stableMapDMRealization Y n₂ β₂).toBase := by
    refine ⟨{ isGroupoidValued_source := fun T => inferInstance
              isGroupoidValued_target := fun T => inferInstance
              isGroupoidValued_base := fun T => inferInstance
              apex := TauCeti.Stack.twoFiberProduct.{1, 0}
                (stableMapDMRealization Y n₁ β₁).toBase
                (stableMapDMRealization Y n₂ β₂).toBase
              fst := TauCeti.Stack.twoFiberProduct.fst _ _
              snd := TauCeti.Stack.twoFiberProduct.snd _ _
              comm := twoFibreProductComm _ _
              isEquivalence := fun b => by
                refine { faithful := ⟨?_⟩, full := ⟨?_⟩, essSurj := ⟨?_⟩ }
                · intro x y φ₁ φ₂ h
                  exact CategoricalPullback.Hom.ext (congrArg (fun φ => φ.fst) h)
                    (congrArg (fun φ => φ.snd) h)
                · intro x y g
                  refine ⟨⟨g.fst, g.snd, ?_⟩, ?_⟩
                  · have h1 := TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app
                      (α := (stableMapDMRealization Y n₁ β₁).toBase)
                      (β := (stableMapDMRealization Y n₂ β₂).toBase) ⟨b⟩ x
                    have h2 := TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app
                      (α := (stableMapDMRealization Y n₁ β₁).toBase)
                      (β := (stableMapDMRealization Y n₂ β₂).toBase) ⟨b⟩ y
                    rw [← h1, ← h2]
                    simpa [twoFibreProductComm,
                      TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app,
                      TauCeti.Stack.twoFiberProduct.iso_inv_as_app_toNatTrans_app] using g.w
                  · apply CategoricalPullback.Hom.ext <;> rfl
                · intro y
                  exact ⟨y, ⟨eqToIso (by cases y; simp only [CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback, Pseudofunctor.StrongTrans.isoApp_hom, Pseudofunctor.StrongTrans.isoApp_inv, Cat.Hom.toNatIso]; rfl)⟩⟩ }, ?_, ?_, ?_⟩
    · show TauCeti.Stack.twoFiberProduct.{1, 0} (stableMapDMRealization Y n₁ β₁).toBase
          (stableMapDMRealization Y n₂ β₂).toBase =
        TauCeti.Stack.twoFiberProduct.{1, 0} (toBaseHomL (stableMapDMRealization Y n₁ β₁)).left
          (toBaseHomL (stableMapDMRealization Y n₂ β₂)).left
      rw [toBaseHomL_left, toBaseHomL_left]
    · show HEq (TauCeti.Stack.twoFiberProduct.fst.{1, 0} (stableMapDMRealization Y n₁ β₁).toBase
          (stableMapDMRealization Y n₂ β₂).toBase)
        (TauCeti.Stack.twoFiberProduct.fst.{1, 0} (toBaseHomL (stableMapDMRealization Y n₁ β₁)).left
          (toBaseHomL (stableMapDMRealization Y n₂ β₂)).left)
      rw [toBaseHomL_left, toBaseHomL_left]
    · show HEq (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (stableMapDMRealization Y n₁ β₁).toBase
          (stableMapDMRealization Y n₂ β₂).toBase)
        (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (toBaseHomL (stableMapDMRealization Y n₁ β₁)).left
          (toBaseHomL (stableMapDMRealization Y n₂ β₂)).left)
      rw [toBaseHomL_left, toBaseHomL_left]
  have hfst : IsProperMorphismDMStacks hP hX fstP :=
    dmStacks_twoFibreProductFst_isProper hX hB hX' _ _ hP
      (properDMStack_hom_isProper hX' hB hX'prop _)

  have hcompP : IsProperMorphismDMStacks hP hB
      (show P.toOver ⟶ (baseStackL (Spec (.of ℂ))).toOver from fstP ≫ toBaseHomL _) :=
    dmStackProperComposition hP hX hB _ _ hfst (properDMStack_hom_isProper hX hB hXprop _)

  have hPprop : dmFiniteTypeProperStacks.IsProperStack P := by
    have heq : (show P.toOver ⟶ (baseStackL (Spec (.of ℂ))).toOver from
        fstP ≫ toBaseHomL (stableMapDMRealization Y n₁ β₁)) = toBaseHomL P := by
      apply Over.OverMorphism.ext
      dsimp only
      rw [CategoryTheory.Over.comp_left, toBaseHomL_left, toBaseHomL_left]
      apply strongTrans_eq_of_pt
      intro S x
      change pt (yoneda.obj (Spec (.of ℂ)))
          (((stableMapDMRealization Y n₁ β₁).toBase.app ⟨op S⟩).toFunctor.obj
            ((fstP.left.app ⟨op S⟩).toFunctor.obj x)) =
        pt (yoneda.obj (Spec (.of ℂ))) ((P.toBase.app ⟨op S⟩).toFunctor.obj x)
      rw [← hstr_pt (stableMapDMRealization Y n₁ β₁), ← hstr_pt P, fstP.str_app]
    rw [heq] at hcompP
    exact isProperStack_of_isProperMorphismDMStacks_toBase hP hB hcompP (toBaseHomL_left _)

  let ev1pt (S : Scheme.{0}) (x : P.X.toSchPseudofunctor.obj ⟨op S⟩) :
      S ⟶ (schemePower Y.over n₁).left :=
    pt (yoneda.obj (schemePower Y.over n₁).left)
      (((evaluationProductMorphism Y n₁ β₁).left.app ⟨op S⟩).toFunctor.obj
        ((fstP.left.app ⟨op S⟩).toFunctor.obj x))
  let ev2pt (S : Scheme.{0}) (x : P.X.toSchPseudofunctor.obj ⟨op S⟩) :
      S ⟶ (schemePower Y.over n₂).left :=
    pt (yoneda.obj (schemePower Y.over n₂).left)
      (((evaluationProductMorphism Y n₂ β₂).left.app ⟨op S⟩).toFunctor.obj
        ((sndP.left.app ⟨op S⟩).toFunctor.obj x))
  have hstr1 : ∀ (S : Scheme.{0}) (x : P.X.toSchPseudofunctor.obj ⟨op S⟩),
      ev1pt S x ≫ (schemePower Y.over n₁).hom = P.str x := by
    intro S x
    have e1 := (evaluationProductMorphism Y n₁ β₁).str_app S
      ((fstP.left.app ⟨op S⟩).toFunctor.obj x)
    rw [hstr_sch] at e1
    show pt (yoneda.obj (schemePower Y.over n₁).left)
        (((evaluationProductMorphism Y n₁ β₁).left.app ⟨op S⟩).toFunctor.obj
          ((fstP.left.app ⟨op S⟩).toFunctor.obj x)) ≫ (schemePower Y.over n₁).hom = P.str x
    rw [e1]
    exact fstP.str_app S x

  have hstr2 : ∀ (S : Scheme.{0}) (x : P.X.toSchPseudofunctor.obj ⟨op S⟩),
      ev2pt S x ≫ (schemePower Y.over n₂).hom = P.str x := by
    intro S x
    have e2 := (evaluationProductMorphism Y n₂ β₂).str_app S
      ((sndP.left.app ⟨op S⟩).toFunctor.obj x)
    rw [hstr_sch] at e2
    show pt (yoneda.obj (schemePower Y.over n₂).left)
        (((evaluationProductMorphism Y n₂ β₂).left.app ⟨op S⟩).toFunctor.obj
          ((sndP.left.app ⟨op S⟩).toFunctor.obj x)) ≫ (schemePower Y.over n₂).hom = P.str x
    rw [e2]
    exact sndP.str_app S x

  have hcompat : ∀ (S : Scheme.{0}) (x : P.X.toSchPseudofunctor.obj ⟨op S⟩),
      ev1pt S x ≫ (schemePower Y.over n₁).hom = ev2pt S x ≫ (schemePower Y.over n₂).hom :=
    fun S x => (hstr1 S x).trans (hstr2 S x).symm
  let testPt (S : Scheme.{0}) (x : P.X.toSchPseudofunctor.obj ⟨op S⟩) :
      S ⟶ Limits.pullback (schemePower Y.over n₁).hom (schemePower Y.over n₂).hom :=
    pullback.lift (ev1pt S x) (ev2pt S x) (hcompat S x)
  have hev1_hom : ∀ (S : Scheme.{0}) {a b : P.X.toSchPseudofunctor.obj ⟨op S⟩} (φ : a ⟶ b),
      ev1pt S a = ev1pt S b := by
    intro S a b φ
    exact pt_map_eq (((evaluationProductMorphism Y n₁ β₁).left.app ⟨op S⟩).toFunctor.map
      ((fstP.left.app ⟨op S⟩).toFunctor.map φ))

  have hev2_hom : ∀ (S : Scheme.{0}) {a b : P.X.toSchPseudofunctor.obj ⟨op S⟩} (φ : a ⟶ b),
      ev2pt S a = ev2pt S b := by
    intro S a b φ
    exact pt_map_eq (((evaluationProductMorphism Y n₂ β₂).left.app ⟨op S⟩).toFunctor.map
      ((sndP.left.app ⟨op S⟩).toFunctor.map φ))

  have hev1_pull : ∀ {S T : Scheme.{0}} (f : T ⟶ S)
      (a : P.X.toSchPseudofunctor.obj ⟨op S⟩),
      ev1pt T ((P.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj a) = f ≫ ev1pt S a := by
    intro S T f a
    have hnat1 := pt_map_eq (((evaluationProductMorphism Y n₁ β₁).left.app ⟨op T⟩).toFunctor.map
      ((fstP.left.naturality f.op.toLoc).hom.toNatTrans.app a))
    have hnat2 := pt_map_eq (((evaluationProductMorphism Y n₁ β₁).left.naturality
        f.op.toLoc).hom.toNatTrans.app ((fstP.left.app ⟨op S⟩).toFunctor.obj a))
    calc ev1pt T ((P.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj a)
        = pt (yoneda.obj (schemePower Y.over n₁).left)
            (((evaluationProductMorphism Y n₁ β₁).left.app ⟨op T⟩).toFunctor.obj
              (((stableMapDMRealization Y n₁ β₁).X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
                ((fstP.left.app ⟨op S⟩).toFunctor.obj a))) := hnat1
      _ = pt (yoneda.obj (schemePower Y.over n₁).left)
            ((((schemeStack (schemePower Y.over n₁).left).toSchPseudofunctor.map
                f.op.toLoc).toFunctor.obj
              (((evaluationProductMorphism Y n₁ β₁).left.app ⟨op S⟩).toFunctor.obj
                ((fstP.left.app ⟨op S⟩).toFunctor.obj a)))) := hnat2
      _ = f ≫ ev1pt S a := rfl

  have hev2_pull : ∀ {S T : Scheme.{0}} (f : T ⟶ S)
      (a : P.X.toSchPseudofunctor.obj ⟨op S⟩),
      ev2pt T ((P.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj a) = f ≫ ev2pt S a := by
    intro S T f a
    have hnat1 := pt_map_eq (((evaluationProductMorphism Y n₂ β₂).left.app ⟨op T⟩).toFunctor.map
      ((sndP.left.naturality f.op.toLoc).hom.toNatTrans.app a))
    have hnat2 := pt_map_eq (((evaluationProductMorphism Y n₂ β₂).left.naturality
        f.op.toLoc).hom.toNatTrans.app ((sndP.left.app ⟨op S⟩).toFunctor.obj a))
    calc ev2pt T ((P.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj a)
        = pt (yoneda.obj (schemePower Y.over n₂).left)
            (((evaluationProductMorphism Y n₂ β₂).left.app ⟨op T⟩).toFunctor.obj
              (((stableMapDMRealization Y n₂ β₂).X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
                ((sndP.left.app ⟨op S⟩).toFunctor.obj a))) := hnat1
      _ = pt (yoneda.obj (schemePower Y.over n₂).left)
            ((((schemeStack (schemePower Y.over n₂).left).toSchPseudofunctor.map
                f.op.toLoc).toFunctor.obj
              (((evaluationProductMorphism Y n₂ β₂).left.app ⟨op S⟩).toFunctor.obj
                ((sndP.left.app ⟨op S⟩).toFunctor.obj a)))) := hnat2
      _ = f ≫ ev2pt S a := rfl

  have hpull : ∀ {S T : Scheme.{0}} (f : T ⟶ S)
      (a : P.X.toSchPseudofunctor.obj ⟨op S⟩),
      testPt T ((P.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj a) = f ≫ testPt S a := by
    intro S T f a
    apply pullback.hom_ext
    · show testPt T ((P.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj a) ≫
          pullback.fst (schemePower Y.over n₁).hom (schemePower Y.over n₂).hom = _
      rw [show testPt T ((P.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj a) ≫
          pullback.fst (schemePower Y.over n₁).hom (schemePower Y.over n₂).hom =
          ev1pt T ((P.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj a) from pullback.lift_fst _ _ _,
        Category.assoc,
        show testPt S a ≫ pullback.fst (schemePower Y.over n₁).hom
            (schemePower Y.over n₂).hom = ev1pt S a from pullback.lift_fst _ _ _]
      exact hev1_pull f a
    · show testPt T ((P.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj a) ≫
          pullback.snd (schemePower Y.over n₁).hom (schemePower Y.over n₂).hom = _
      rw [show testPt T ((P.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj a) ≫
          pullback.snd (schemePower Y.over n₁).hom (schemePower Y.over n₂).hom =
          ev2pt T ((P.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj a) from pullback.lift_snd _ _ _,
        Category.assoc,
        show testPt S a ≫ pullback.snd (schemePower Y.over n₁).hom
            (schemePower Y.over n₂).hom = ev2pt S a from pullback.lift_snd _ _ _]
      exact hev2_pull f a

  have testPt_eq : ∀ {S : Scheme.{0}} {a b : P.X.toSchPseudofunctor.obj ⟨op S⟩} (φ : a ⟶ b),
      testPt S a = testPt S b := by
    intro S a b φ
    apply pullback.hom_ext
    · show testPt S a ≫ pullback.fst (schemePower Y.over n₁).hom
          (schemePower Y.over n₂).hom = _
      rw [show testPt S a ≫ pullback.fst (schemePower Y.over n₁).hom
            (schemePower Y.over n₂).hom = ev1pt S a from pullback.lift_fst _ _ _,
          show testPt S b ≫ pullback.fst (schemePower Y.over n₁).hom
            (schemePower Y.over n₂).hom = ev1pt S b from pullback.lift_fst _ _ _]
      exact hev1_hom S φ
    · show testPt S a ≫ pullback.snd (schemePower Y.over n₁).hom
          (schemePower Y.over n₂).hom = _
      rw [show testPt S a ≫ pullback.snd (schemePower Y.over n₁).hom
            (schemePower Y.over n₂).hom = ev2pt S a from pullback.lift_snd _ _ _,
          show testPt S b ≫ pullback.snd (schemePower Y.over n₁).hom
            (schemePower Y.over n₂).hom = ev2pt S b from pullback.lift_snd _ _ _]
      exact hev2_hom S φ

  have hpt : ∀ {S Z : Scheme.{0}} (z : (schemeStack Z).toSchPseudofunctor.obj ⟨op S⟩),
      pt (yoneda.obj Z) z = z.down.as := fun z => rfl
  have hnatcomp : ∀ {S T : Scheme.{0}} (f : T ⟶ S)
      (a : P.X.toSchPseudofunctor.obj ⟨op S⟩),
      (show ULift.{1} (Discrete (T ⟶ Limits.pullback (schemePower Y.over n₁).hom
          (schemePower Y.over n₂).hom)) from
        ⟨⟨testPt T ((P.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj a)⟩⟩) =
      ((schemeStack (Limits.pullback (schemePower Y.over n₁).hom
          (schemePower Y.over n₂).hom)).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
        (show ULift.{1} (Discrete (S ⟶ Limits.pullback (schemePower Y.over n₁).hom
          (schemePower Y.over n₂).hom)) from ⟨⟨testPt S a⟩⟩) := by
    intro S T f a
    apply ULift.ext
    apply Discrete.ext
    exact hpull f a
  have hH : ∀ U : Scheme.{0}ᵒᵖ, IsGroupoid
      ((schemeStack (Limits.pullback (schemePower Y.over n₁).hom
        (schemePower Y.over n₂).hom)).toSchPseudofunctor.obj ⟨U⟩) := fun U => inferInstance
  let f : P.X.toSchPseudofunctor.CoGrothendieck ⥤
      (schemeStack (Limits.pullback (schemePower Y.over n₁).hom
        (schemePower Y.over n₂).hom)).toSchPseudofunctor.CoGrothendieck :=
    { obj := fun z => ⟨z.base, ⟨⟨testPt z.base z.fiber⟩⟩⟩
      map := fun {z w} φ => ⟨φ.base, ⟨(testPt_eq φ.fiber).trans
        (hpull φ.base.op.unop w.fiber)⟩⟩
      map_id := fun z => by
        apply coGrothendieck_hom_ext <;> rfl
      map_comp := fun {z w u} φ ψ => by
        apply coGrothendieck_hom_ext <;> rfl }
  let over : f ⋙ Pseudofunctor.CoGrothendieck.forget _ ≅
      Pseudofunctor.CoGrothendieck.forget _ :=
    NatIso.ofComponents (fun z => Iso.refl _) (fun φ => by change φ.base ≫ 𝟙 _ = 𝟙 _ ≫ φ.base; simp)
  let st : StackInGroupoids.Hom P.X
      (schemeStack (Limits.pullback (schemePower Y.over n₁).hom
        (schemePower Y.over n₂).hom)) :=
    strongTransOfFibredFunctor hH f over
  have hpt_test : ∀ (S : Scheme.{0}) (x : P.X.toSchPseudofunctor.obj ⟨op S⟩),
      pt (yoneda.obj (Limits.pullback (schemePower Y.over n₁).hom
          (schemePower Y.over n₂).hom))
        ((st.app ⟨op S⟩).toFunctor.obj x) = testPt S x := by
    intro S x
    let z : P.X.toSchPseudofunctor.CoGrothendieck := ⟨S, x⟩
    have hbase := strongTransOfFibredFunctorIso_base hH f over z
    have hover : over.hom.app z = 𝟙 z.base := rfl
    rw [hover] at hbase
    have hb : ((strongTransOfFibredFunctorIso hH f over).hom.app z).base = 𝟙 z.base :=
      (Category.comp_id _).symm.trans hbase
    have hfiber := pt_map_eq (((strongTransOfFibredFunctorIso hH f over).hom.app z).fiber)
    rw [hb] at hfiber
    calc pt (yoneda.obj (Limits.pullback (schemePower Y.over n₁).hom
            (schemePower Y.over n₂).hom))
          ((st.app ⟨op S⟩).toFunctor.obj x)
        = pt (yoneda.obj (Limits.pullback (schemePower Y.over n₁).hom
            (schemePower Y.over n₂).hom))
          (((schemeStack (Limits.pullback (schemePower Y.over n₁).hom
              (schemePower Y.over n₂).hom)).toSchPseudofunctor.map
            (𝟙 z.base).op.toLoc).toFunctor.obj (f.obj z).fiber) := hfiber
      _ = testPt S x := by
          show 𝟙 S ≫ testPt S x = testPt S x
          exact Category.id_comp _
  let test : StackOver.Hom P (schemeOverStack _T) :=
    StackOver.Hom.mk' st (fun S x => by
      calc (schemeOverStack _T).str ((st.app ⟨op S⟩).toFunctor.obj x)
          = pt (yoneda.obj _T.left) ((st.app ⟨op S⟩).toFunctor.obj x) ≫ _T.hom :=
            hstr_sch _T.hom _
        _ = testPt S x ≫ _T.hom := congrArg (· ≫ _T.hom) (hpt_test S x)
        _ = ev1pt S x ≫ (schemePower Y.over n₁).hom :=
            (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (schemePower Y.over n₁).hom)
              (pullback.lift_fst (ev1pt S x) (ev2pt S x) (hcompat S x)))
        _ = P.str x := hstr1 S x)
  have hiso1 : Nonempty ((test.left ≫ schemeStackMap
        (pullback.fst (schemePower Y.over n₁).hom (schemePower Y.over n₂).hom) :
      P.X.toSchPseudofunctor ⟶ (schemeStack (schemePower Y.over n₁).left).toSchPseudofunctor) ≅
        fstP.left ≫ (evaluationProductMorphism Y n₁ β₁).left) := by
    refine ⟨strongTransIsoSchemeStackOfObjEq (fun S x => ?_)⟩
    rw [← hpt, ← hpt]
    calc pt (yoneda.obj (schemePower Y.over n₁).left)
          (((test.left ≫ schemeStackMap
            (pullback.fst (schemePower Y.over n₁).hom (schemePower Y.over n₂).hom)).app
              ⟨op S⟩).toFunctor.obj x)
        = pt (yoneda.obj (Limits.pullback (schemePower Y.over n₁).hom
              (schemePower Y.over n₂).hom))
            ((test.left.app ⟨op S⟩).toFunctor.obj x) ≫
          pullback.fst (schemePower Y.over n₁).hom (schemePower Y.over n₂).hom :=
          pt_schemeStackMap_apply _ _
      _ = ev1pt S x := by
          change pt (yoneda.obj (Limits.pullback (schemePower Y.over n₁).hom
              (schemePower Y.over n₂).hom))
            ((st.app ⟨op S⟩).toFunctor.obj x) ≫ _ = _
          rw [hpt_test]
          exact pullback.lift_fst _ _ _
      _ = pt (yoneda.obj (schemePower Y.over n₁).left)
            (((fstP.left ≫ (evaluationProductMorphism Y n₁ β₁).left).app
              ⟨op S⟩).toFunctor.obj x) := rfl
  have hiso2 : Nonempty ((test.left ≫ schemeStackMap
        (pullback.snd (schemePower Y.over n₁).hom (schemePower Y.over n₂).hom) :
      P.X.toSchPseudofunctor ⟶ (schemeStack (schemePower Y.over n₂).left).toSchPseudofunctor) ≅
        sndP.left ≫ (evaluationProductMorphism Y n₂ β₂).left) := by
    refine ⟨strongTransIsoSchemeStackOfObjEq (fun S x => ?_)⟩
    rw [← hpt, ← hpt]
    calc pt (yoneda.obj (schemePower Y.over n₂).left)
          (((test.left ≫ schemeStackMap
            (pullback.snd (schemePower Y.over n₁).hom (schemePower Y.over n₂).hom)).app
              ⟨op S⟩).toFunctor.obj x)
        = pt (yoneda.obj (Limits.pullback (schemePower Y.over n₁).hom
              (schemePower Y.over n₂).hom))
            ((test.left.app ⟨op S⟩).toFunctor.obj x) ≫
          pullback.snd (schemePower Y.over n₁).hom (schemePower Y.over n₂).hom :=
          pt_schemeStackMap_apply _ _
      _ = ev2pt S x := by
          change pt (yoneda.obj (Limits.pullback (schemePower Y.over n₁).hom
              (schemePower Y.over n₂).hom))
            ((st.app ⟨op S⟩).toFunctor.obj x) ≫ _ = _
          rw [hpt_test]
          exact pullback.lift_snd _ _ _
      _ = pt (yoneda.obj (schemePower Y.over n₂).left)
            (((sndP.left ≫ (evaluationProductMorphism Y n₂ β₂).left).app
              ⟨op S⟩).toFunctor.obj x) := rfl
  refine ⟨P, hP, fstP, sndP, hprod, test,
    properDMStack_hom_isProper hP hT hPprop test, hiso1, hiso2⟩

/-- A matched locus of a proper stack over a closed subscheme of the test scheme is proper. -/
theorem matchedStack_isProper {T W : Over (Spec (.of ℂ))} {P : StackOver (Spec (.of ℂ))}
    (hP : IsSeparatedDMFiniteType P) (hT : IsSeparatedDMFiniteType (schemeOverStack T))
    (hW : IsSeparatedDMFiniteType (schemeOverStack W)) [IsProper W.hom]
    (test : StackOver.Hom P (schemeOverStack T)) (ht : IsProperMorphismDMStacks hP hT test)
    (ι : StackOver.Hom (schemeOverStack W) (schemeOverStack T)) :
    dmFiniteTypeProperStacks.IsProperStack (StackOver.twoFibreProduct test ι) := by
  have hQ : IsSeparatedDMFiniteType (StackOver.twoFibreProduct test ι) :=
    twoFibreProduct_dmFiniteType hW hT hP ι test
  have hB : IsSeparatedDMFiniteType (baseStackL (Spec (.of ℂ))) := baseStackL_dm ℂ
  have hWprop : dmFiniteTypeProperStacks.IsProperStack (schemeOverStack W) :=
    schemeStackOver_isProper W
  have hsnd : IsProperMorphismDMStacks hQ hW (StackOver.twoFibreProductSnd test ι) :=
    twoFibreProductSnd_isProper_of_isTwoCartesian hT hW hP ι test hQ ht
  have hWbase : IsProperMorphismDMStacks hW hB (toBaseHomL (schemeOverStack W)) :=
    properDMStack_hom_isProper hW hB hWprop _
  have hcomp : IsProperMorphismDMStacks hQ hB
      (show (StackOver.twoFibreProduct test ι).toOver ⟶ (baseStackL (Spec (.of ℂ))).toOver from
        StackOver.twoFibreProductSnd test ι ≫ toBaseHomL (schemeOverStack W)) :=
    dmStackProperComposition hQ hW hB _ _ hsnd hWbase
  have heq : (show (StackOver.twoFibreProduct test ι).toOver ⟶
        (baseStackL (Spec (.of ℂ))).toOver from
      StackOver.twoFibreProductSnd test ι ≫ toBaseHomL (schemeOverStack W)) =
      toBaseHomL (StackOver.twoFibreProduct test ι) := by
    apply Over.OverMorphism.ext
    dsimp only
    rw [CategoryTheory.Over.comp_left, toBaseHomL_left, toBaseHomL_left]
    apply strongTrans_eq_of_pt
    intro S x
    have hstr_pt : ∀ {B : Scheme.{0}} (𝒳 : StackOver B) {S : Scheme.{0}}
        (x : 𝒳.X.toSchPseudofunctor.obj ⟨op S⟩), 𝒳.str x =
        pt (yoneda.obj B) ((𝒳.toBase.app ⟨op S⟩).toFunctor.obj x) := by
      intro B 𝒳 S x
      rfl
    rw [← hstr_pt (StackOver.twoFibreProduct test ι) x,
      ← (StackOver.twoFibreProductSnd test ι).str_app S x]
    exact (hstr_pt (schemeOverStack W)
      (((StackOver.twoFibreProductSnd test ι).left.app ⟨op S⟩).toFunctor.obj x :
        (schemeOverStack W).X.toSchPseudofunctor.obj ⟨op S⟩)).symm
  rw [heq] at hcomp
  exact isProperStack_of_isProperMorphismDMStacks_toBase hQ hB hcomp (toBaseHomL_left _)

end HodgeAtoms
