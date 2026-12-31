module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.monoidal_stack_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.restriction_pullback_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.local_additivity
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.restriction_comparison_identity
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.restriction_comparison_composition
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.abelianQuotientStack_picardStructure
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.restriction_pullback_comparison.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.restriction_comparison_component.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor.api
import StacksFrontier.CategoryTheory.Monoidal.NatTransIsMonoidalOfTensor
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.pullback_smul
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_functor.api

public noncomputable section

universe w v u

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {A B A' B' : Sheaf J AddCommGrpCat.{w}} (d : A ⟶ B) (d' : A' ⟶ B')

set_option backward.isDefEq.respectTransparency false in
private theorem restrictionPullbackComparison_isMonoidal_left
    (d : A ⟶ B) (d' : A' ⟶ B') (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') {U V : C} (g : V ⟶ U)
    (x y : sliceQuotientObjects J A B d U) (Z : Over V)
    (p0 : ((QuotientObject.pullbackFunctor J A B d g).obj x).torsor.sheaf.obj.obj (op Z))
    (q0 : ((QuotientObject.pullbackFunctor J A B d g).obj y).torsor.sheaf.obj.obj (op Z))
    (ν ν' : (A'.over V).obj.obj (op Z)) :
    letI : MonoidalCategory (sliceQuotientObjects J A B d U) :=
      (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
    letI : MonoidalCategory (sliceQuotientObjects J A B d V) :=
      (Classical.choose (abelianQuotientStack_picardStructure J A B d)) V
    letI : MonoidalCategory (sliceQuotientObjects J A' B' d' U) :=
      (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
    letI : MonoidalCategory (sliceQuotientObjects J A' B' d' V) :=
      (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) V
    letI : SymmetricCategory (sliceQuotientObjects J A B d U) :=
      (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))) U
    letI : SymmetricCategory (sliceQuotientObjects J A B d V) :=
      (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))) V
    letI : SymmetricCategory (sliceQuotientObjects J A' B' d' U) :=
      (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))) U
    letI : SymmetricCategory (sliceQuotientObjects J A' B' d' V) :=
      (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))) V
    letI : (QuotientObject.pullbackFunctor J A B d g).Monoidal :=
      Classical.choose ((Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d)))).2 g)
    letI : (QuotientObject.pullbackFunctor J A' B' d' g).Monoidal :=
      Classical.choose ((Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d')))).2 g)
    letI : (QuotientObject.pushforward (J := J.over V)
        ((J.overPullback AddCommGrpCat V).map φ₀) ((J.overPullback AddCommGrpCat V).map φ₁)
        ((J.overPullback AddCommGrpCat V).map_commSq (CommSq.mk h)).w).Braided :=
      Classical.choose (QuotientObject.pushforward_local_additive (d := d) (d' := d') V
        ((J.overPullback AddCommGrpCat V).map φ₀) 0 ((J.overPullback AddCommGrpCat V).map φ₁) 0
        ((J.overPullback AddCommGrpCat V).map_commSq (CommSq.mk h)).w (by simp)).1
    letI : (QuotientObject.pushforward (J := J.over U)
        ((J.overPullback AddCommGrpCat U).map φ₀) ((J.overPullback AddCommGrpCat U).map φ₁)
        ((J.overPullback AddCommGrpCat U).map_commSq (CommSq.mk h)).w).Braided :=
      Classical.choose (QuotientObject.pushforward_local_additive (d := d) (d' := d') U
        ((J.overPullback AddCommGrpCat U).map φ₀) 0 ((J.overPullback AddCommGrpCat U).map φ₁) 0
        ((J.overPullback AddCommGrpCat U).map_commSq (CommSq.mk h)).w (by simp)).1
    ((QuotientObject.restrictionPullbackComparison φ₀ φ₁ h g).hom.app (x ⊗ y)).toIso.hom.hom.hom.app
          (op Z)
          ((Functor.LaxMonoidal.μ
            (QuotientObject.pullbackFunctor J A B d g ⋙
              QuotientObject.pushforward (J := J.over V)
                ((J.overPullback AddCommGrpCat V).map φ₀) ((J.overPullback AddCommGrpCat V).map φ₁)
                ((J.overPullback AddCommGrpCat V).map_commSq (CommSq.mk h)).w) x y).toIso.hom.hom.hom.app
            (op Z)
            (quotientPicardSection J A' B' d' V _ _ Z
              (abelianSheafToGrpSheafObjEquiv (A'.over V) (op Z) (Multiplicative.ofAdd ν) •
                ((((QuotientObject.pullbackFunctor J A B d g).obj x).torsor.toMap
                  ((abelianSheafToGrpSheaf (J.over V)).map
                    ((J.overPullback AddCommGrpCat V).map φ₀))).hom.app (op Z)
                  p0))
              (abelianSheafToGrpSheafObjEquiv (A'.over V) (op Z) (Multiplicative.ofAdd ν') •
                ((((QuotientObject.pullbackFunctor J A B d g).obj y).torsor.toMap
                  ((abelianSheafToGrpSheaf (J.over V)).map
                    ((J.overPullback AddCommGrpCat V).map φ₀))).hom.app (op Z)
                  q0)))) =
        abelianSheafToGrpSheafObjEquiv (A'.over U) (op ((Over.map g).obj Z))
            (Multiplicative.ofAdd (ν + ν')) •
          (((x ⊗ y).torsor.toMap
            ((abelianSheafToGrpSheaf (J.over U)).map
              ((J.overPullback AddCommGrpCat U).map φ₀))).hom.app (op ((Over.map g).obj Z))
            (quotientPicardSection J A B d U x y ((Over.map g).obj Z)
              p0
              q0)) := by
    letI : MonoidalCategory (sliceQuotientObjects J A B d U) :=
      (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
    letI : MonoidalCategory (sliceQuotientObjects J A B d V) :=
      (Classical.choose (abelianQuotientStack_picardStructure J A B d)) V
    letI : MonoidalCategory (sliceQuotientObjects J A' B' d' U) :=
      (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
    letI : MonoidalCategory (sliceQuotientObjects J A' B' d' V) :=
      (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) V
    letI : SymmetricCategory (sliceQuotientObjects J A B d U) :=
      (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))) U
    letI : SymmetricCategory (sliceQuotientObjects J A B d V) :=
      (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))) V
    letI : SymmetricCategory (sliceQuotientObjects J A' B' d' U) :=
      (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))) U
    letI : SymmetricCategory (sliceQuotientObjects J A' B' d' V) :=
      (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))) V
    letI : (QuotientObject.pullbackFunctor J A B d g).Monoidal :=
      Classical.choose ((Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d)))).2 g)
    letI : (QuotientObject.pullbackFunctor J A' B' d' g).Monoidal :=
      Classical.choose ((Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d')))).2 g)
    letI : (QuotientObject.pushforward (J := J.over V)
        ((J.overPullback AddCommGrpCat V).map φ₀) ((J.overPullback AddCommGrpCat V).map φ₁)
        ((J.overPullback AddCommGrpCat V).map_commSq (CommSq.mk h)).w).Braided :=
      Classical.choose (QuotientObject.pushforward_local_additive (d := d) (d' := d') V
        ((J.overPullback AddCommGrpCat V).map φ₀) 0 ((J.overPullback AddCommGrpCat V).map φ₁) 0
        ((J.overPullback AddCommGrpCat V).map_commSq (CommSq.mk h)).w (by simp)).1
    letI : (QuotientObject.pushforward (J := J.over U)
        ((J.overPullback AddCommGrpCat U).map φ₀) ((J.overPullback AddCommGrpCat U).map φ₁)
        ((J.overPullback AddCommGrpCat U).map_commSq (CommSq.mk h)).w).Braided :=
      Classical.choose (QuotientObject.pushforward_local_additive (d := d) (d' := d') U
        ((J.overPullback AddCommGrpCat U).map φ₀) 0 ((J.overPullback AddCommGrpCat U).map φ₁) 0
        ((J.overPullback AddCommGrpCat U).map_commSq (CommSq.mk h)).w (by simp)).1
    have hcompapp : ∀ {s0 s1 s2 : sliceQuotientObjects J A' B' d' V} (u : s0 ⟶ s1) (v : s1 ⟶ s2)
        (t : s0.torsor.sheaf.obj.obj (op Z)),
        (u ≫ v).toIso.hom.hom.hom.app (op Z) t =
          v.toIso.hom.hom.hom.app (op Z) (u.toIso.hom.hom.hom.app (op Z) t) := fun u v t => rfl
    have hsrμ0 := Classical.choose_spec ((Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d)))).2 g)
    have hsrμ : ∀ (x y : sliceQuotientObjects J A B d U) (W : Over V)
        (p : x.torsor.sheaf.obj.obj (op ((Over.map g).obj W)))
        (q : y.torsor.sheaf.obj.obj (op ((Over.map g).obj W))),
        (Functor.LaxMonoidal.μ (QuotientObject.pullbackFunctor J A B d g) x y).toIso.hom.hom.hom.app
            (op W) (quotientPicardSection J A B d V _ _ W p q) =
          quotientPicardSection J A B d U x y ((Over.map g).obj W) p q := by
      simpa only [quotientPicardSection_eq_choose] using hsrμ0
    have hlocV := Classical.choose_spec (QuotientObject.pushforward_local_additive (d := d) (d' := d') V
      ((J.overPullback AddCommGrpCat V).map φ₀) 0 ((J.overPullback AddCommGrpCat V).map φ₁) 0
      ((J.overPullback AddCommGrpCat V).map_commSq (CommSq.mk h)).w (by simp)).1
    have hθact : ∀ (z : sliceQuotientObjects J A B d U)
        (t : ((QuotientObject.pullbackFunctor J A B d g).obj z).torsor.sheaf.obj.obj (op Z)),
        ((QuotientObject.restrictionPullbackComparison φ₀ φ₁ h g).hom.app z).toIso.hom.hom.hom.app
            (op Z)
            ((((QuotientObject.pullbackFunctor J A B d g).obj z).torsor.toMap
              ((abelianSheafToGrpSheaf (J.over V)).map
                ((J.overPullback AddCommGrpCat V).map φ₀))).hom.app (op Z) t) =
          ((z.torsor.toMap
            ((abelianSheafToGrpSheaf (J.over U)).map
              ((J.overPullback AddCommGrpCat U).map φ₀))).hom.app (op ((Over.map g).obj Z)) t) := by
      intro z t
      have h2 := congrArg (fun k => k.hom.app (op Z) t)
        (QuotientObject.restrictionComparisonComponent_toMap φ₀ φ₁ h g z)
      exact h2
    have hpushact : ∀ {s0 s1 : sliceQuotientObjects J A B d V} (u : s0 ⟶ s1)
        (t : s0.torsor.sheaf.obj.obj (op Z)),
        ((QuotientObject.pushforward (J := J.over V)
          ((J.overPullback AddCommGrpCat V).map φ₀) ((J.overPullback AddCommGrpCat V).map φ₁)
          ((J.overPullback AddCommGrpCat V).map_commSq (CommSq.mk h)).w).map u).toIso.hom.hom.hom.app
            (op Z)
            ((s0.torsor.toMap
              ((abelianSheafToGrpSheaf (J.over V)).map
                ((J.overPullback AddCommGrpCat V).map φ₀))).hom.app (op Z) t) =
          ((s1.torsor.toMap
            ((abelianSheafToGrpSheaf (J.over V)).map
              ((J.overPullback AddCommGrpCat V).map φ₀))).hom.app (op Z)
            (u.toIso.hom.hom.hom.app (op Z) t)) := by
      intro s0 s1 u t
      have h2 := congrArg (fun k => k.hom.app (op Z) t)
        (Sheaf.Torsor.toMap_mapLift _ _ :
          s0.torsor.toMap
              ((abelianSheafToGrpSheaf (J.over V)).map
                ((J.overPullback AddCommGrpCat V).map φ₀)) ≫
            (u.pushforwardCarrierMap ((J.overPullback AddCommGrpCat V).map φ₀)).hom = _)
      exact h2
    rw [Functor.LaxMonoidal.comp_μ, hcompapp]
    have hloc_in := hlocV ((QuotientObject.pullbackFunctor J A B d g).obj x)
      ((QuotientObject.pullbackFunctor J A B d g).obj y) Z p0 q0 ν ν'
    dsimp only at hloc_in
    simp only [Functor.comp_obj]
    have hsr_in := hsrμ x y Z p0 q0
    have hθsmul := ((QuotientObject.restrictionPullbackComparison φ₀ φ₁ h g).hom.app (x ⊗ y)).toIso.hom.map_smul (op Z)
      (abelianSheafToGrpSheafObjEquiv (A'.over V) (op Z) (Multiplicative.ofAdd (ν + ν')))
      ((((QuotientObject.pullbackFunctor J A B d g).obj (x ⊗ y)).torsor.toMap
        ((abelianSheafToGrpSheaf (J.over V)).map
          ((J.overPullback AddCommGrpCat V).map φ₀))).hom.app (op Z)
        (quotientPicardSection J A B d U x y ((Over.map g).obj Z) p0 q0))
    rw [hloc_in,
      ((QuotientObject.pushforward (J := J.over V)
        ((J.overPullback AddCommGrpCat V).map φ₀) ((J.overPullback AddCommGrpCat V).map φ₁)
        ((J.overPullback AddCommGrpCat V).map_commSq (CommSq.mk h)).w).map
        (Functor.LaxMonoidal.μ (QuotientObject.pullbackFunctor J A B d g) x y)).toIso.hom.map_smul,
      hpushact, hsr_in]
    exact hθsmul.trans ((congrArg (fun s : ((QuotientObject.pullbackFunctor J A' B' d' g).obj
        ((QuotientObject.pushforward (J := J.over U) ((J.overPullback AddCommGrpCat U).map φ₀) ((J.overPullback AddCommGrpCat U).map φ₁) ((J.overPullback AddCommGrpCat U).map_commSq (CommSq.mk h)).w).obj (x ⊗ y))).torsor.sheaf.obj.obj (op Z) =>
      abelianSheafToGrpSheafObjEquiv (A'.over V) (op Z) (Multiplicative.ofAdd (ν + ν')) • s)
      (hθact (x ⊗ y) _)).trans
      (Torsor.pullback_smul J A' g ((QuotientObject.pushforward (J := J.over U) ((J.overPullback AddCommGrpCat U).map φ₀) ((J.overPullback AddCommGrpCat U).map φ₁) ((J.overPullback AddCommGrpCat U).map_commSq (CommSq.mk h)).w).obj (x ⊗ y)).torsor Z (ν + ν') _))

set_option backward.isDefEq.respectTransparency false in
private theorem restrictionPullbackComparison_isMonoidal_right
    (d : A ⟶ B) (d' : A' ⟶ B') (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') {U V : C} (g : V ⟶ U)
    (x y : sliceQuotientObjects J A B d U) (Z : Over V)
    (p0 : ((QuotientObject.pullbackFunctor J A B d g).obj x).torsor.sheaf.obj.obj (op Z))
    (q0 : ((QuotientObject.pullbackFunctor J A B d g).obj y).torsor.sheaf.obj.obj (op Z))
    (ν ν' : (A'.over V).obj.obj (op Z)) :
    letI : MonoidalCategory (sliceQuotientObjects J A B d U) :=
      (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
    letI : MonoidalCategory (sliceQuotientObjects J A B d V) :=
      (Classical.choose (abelianQuotientStack_picardStructure J A B d)) V
    letI : MonoidalCategory (sliceQuotientObjects J A' B' d' U) :=
      (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
    letI : MonoidalCategory (sliceQuotientObjects J A' B' d' V) :=
      (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) V
    letI : SymmetricCategory (sliceQuotientObjects J A B d U) :=
      (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))) U
    letI : SymmetricCategory (sliceQuotientObjects J A B d V) :=
      (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))) V
    letI : SymmetricCategory (sliceQuotientObjects J A' B' d' U) :=
      (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))) U
    letI : SymmetricCategory (sliceQuotientObjects J A' B' d' V) :=
      (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))) V
    letI : (QuotientObject.pullbackFunctor J A B d g).Monoidal :=
      Classical.choose ((Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d)))).2 g)
    letI : (QuotientObject.pullbackFunctor J A' B' d' g).Monoidal :=
      Classical.choose ((Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d')))).2 g)
    letI : (QuotientObject.pushforward (J := J.over V)
        ((J.overPullback AddCommGrpCat V).map φ₀) ((J.overPullback AddCommGrpCat V).map φ₁)
        ((J.overPullback AddCommGrpCat V).map_commSq (CommSq.mk h)).w).Braided :=
      Classical.choose (QuotientObject.pushforward_local_additive (d := d) (d' := d') V
        ((J.overPullback AddCommGrpCat V).map φ₀) 0 ((J.overPullback AddCommGrpCat V).map φ₁) 0
        ((J.overPullback AddCommGrpCat V).map_commSq (CommSq.mk h)).w (by simp)).1
    letI : (QuotientObject.pushforward (J := J.over U)
        ((J.overPullback AddCommGrpCat U).map φ₀) ((J.overPullback AddCommGrpCat U).map φ₁)
        ((J.overPullback AddCommGrpCat U).map_commSq (CommSq.mk h)).w).Braided :=
      Classical.choose (QuotientObject.pushforward_local_additive (d := d) (d' := d') U
        ((J.overPullback AddCommGrpCat U).map φ₀) 0 ((J.overPullback AddCommGrpCat U).map φ₁) 0
        ((J.overPullback AddCommGrpCat U).map_commSq (CommSq.mk h)).w (by simp)).1
    (Functor.LaxMonoidal.μ
          (QuotientObject.pushforward (J := J.over U)
              ((J.overPullback AddCommGrpCat U).map φ₀) ((J.overPullback AddCommGrpCat U).map φ₁)
              ((J.overPullback AddCommGrpCat U).map_commSq (CommSq.mk h)).w ⋙
            QuotientObject.pullbackFunctor J A' B' d' g) x y).toIso.hom.hom.hom.app (op Z)
          (((QuotientObject.restrictionPullbackComparison φ₀ φ₁ h g).hom.app x ⊗ₘ
            (QuotientObject.restrictionPullbackComparison φ₀ φ₁ h g).hom.app y).toIso.hom.hom.hom.app
            (op Z)
            (quotientPicardSection J A' B' d' V _ _ Z
              (abelianSheafToGrpSheafObjEquiv (A'.over V) (op Z) (Multiplicative.ofAdd ν) •
                ((((QuotientObject.pullbackFunctor J A B d g).obj x).torsor.toMap
                  ((abelianSheafToGrpSheaf (J.over V)).map
                    ((J.overPullback AddCommGrpCat V).map φ₀))).hom.app (op Z)
                  p0))
              (abelianSheafToGrpSheafObjEquiv (A'.over V) (op Z) (Multiplicative.ofAdd ν') •
                ((((QuotientObject.pullbackFunctor J A B d g).obj y).torsor.toMap
                  ((abelianSheafToGrpSheaf (J.over V)).map
                    ((J.overPullback AddCommGrpCat V).map φ₀))).hom.app (op Z)
                  q0)))) =
        abelianSheafToGrpSheafObjEquiv (A'.over U) (op ((Over.map g).obj Z))
            (Multiplicative.ofAdd (ν + ν')) •
          (((x ⊗ y).torsor.toMap
            ((abelianSheafToGrpSheaf (J.over U)).map
              ((J.overPullback AddCommGrpCat U).map φ₀))).hom.app (op ((Over.map g).obj Z))
            (quotientPicardSection J A B d U x y ((Over.map g).obj Z)
              p0
              q0)) := by
    letI : MonoidalCategory (sliceQuotientObjects J A B d U) :=
      (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
    letI : MonoidalCategory (sliceQuotientObjects J A B d V) :=
      (Classical.choose (abelianQuotientStack_picardStructure J A B d)) V
    letI : MonoidalCategory (sliceQuotientObjects J A' B' d' U) :=
      (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
    letI : MonoidalCategory (sliceQuotientObjects J A' B' d' V) :=
      (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) V
    letI : SymmetricCategory (sliceQuotientObjects J A B d U) :=
      (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))) U
    letI : SymmetricCategory (sliceQuotientObjects J A B d V) :=
      (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))) V
    letI : SymmetricCategory (sliceQuotientObjects J A' B' d' U) :=
      (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))) U
    letI : SymmetricCategory (sliceQuotientObjects J A' B' d' V) :=
      (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))) V
    letI : (QuotientObject.pullbackFunctor J A B d g).Monoidal :=
      Classical.choose ((Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d)))).2 g)
    letI : (QuotientObject.pullbackFunctor J A' B' d' g).Monoidal :=
      Classical.choose ((Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d')))).2 g)
    letI : (QuotientObject.pushforward (J := J.over V)
        ((J.overPullback AddCommGrpCat V).map φ₀) ((J.overPullback AddCommGrpCat V).map φ₁)
        ((J.overPullback AddCommGrpCat V).map_commSq (CommSq.mk h)).w).Braided :=
      Classical.choose (QuotientObject.pushforward_local_additive (d := d) (d' := d') V
        ((J.overPullback AddCommGrpCat V).map φ₀) 0 ((J.overPullback AddCommGrpCat V).map φ₁) 0
        ((J.overPullback AddCommGrpCat V).map_commSq (CommSq.mk h)).w (by simp)).1
    letI : (QuotientObject.pushforward (J := J.over U)
        ((J.overPullback AddCommGrpCat U).map φ₀) ((J.overPullback AddCommGrpCat U).map φ₁)
        ((J.overPullback AddCommGrpCat U).map_commSq (CommSq.mk h)).w).Braided :=
      Classical.choose (QuotientObject.pushforward_local_additive (d := d) (d' := d') U
        ((J.overPullback AddCommGrpCat U).map φ₀) 0 ((J.overPullback AddCommGrpCat U).map φ₁) 0
        ((J.overPullback AddCommGrpCat U).map_commSq (CommSq.mk h)).w (by simp)).1
    have hcompapp : ∀ {s0 s1 s2 : sliceQuotientObjects J A' B' d' V} (u : s0 ⟶ s1) (v : s1 ⟶ s2)
        (t : s0.torsor.sheaf.obj.obj (op Z)),
        (u ≫ v).toIso.hom.hom.hom.app (op Z) t =
          v.toIso.hom.hom.hom.app (op Z) (u.toIso.hom.hom.hom.app (op Z) t) := fun u v t => rfl
    obtain ⟨hfT, -⟩ := quotientPicardSection_spec (J := J) (A := A') (B := B') (d := d')
    obtain ⟨-, -, -, -, -, -, -, -, hμTten⟩ := hfT V
    have htrμ0 := Classical.choose_spec ((Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d')))).2 g)
    have htrμ : ∀ (x y : sliceQuotientObjects J A' B' d' U) (W : Over V)
        (p : x.torsor.sheaf.obj.obj (op ((Over.map g).obj W)))
        (q : y.torsor.sheaf.obj.obj (op ((Over.map g).obj W))),
        (Functor.LaxMonoidal.μ (QuotientObject.pullbackFunctor J A' B' d' g) x y).toIso.hom.hom.hom.app
            (op W) (quotientPicardSection J A' B' d' V _ _ W p q) =
          quotientPicardSection J A' B' d' U x y ((Over.map g).obj W) p q := by
      simpa only [quotientPicardSection_eq_choose] using htrμ0
    have hlocU := Classical.choose_spec (QuotientObject.pushforward_local_additive (d := d) (d' := d') U
      ((J.overPullback AddCommGrpCat U).map φ₀) 0 ((J.overPullback AddCommGrpCat U).map φ₁) 0
      ((J.overPullback AddCommGrpCat U).map_commSq (CommSq.mk h)).w (by simp)).1
    have hθact : ∀ (z : sliceQuotientObjects J A B d U)
        (t : ((QuotientObject.pullbackFunctor J A B d g).obj z).torsor.sheaf.obj.obj (op Z)),
        ((QuotientObject.restrictionPullbackComparison φ₀ φ₁ h g).hom.app z).toIso.hom.hom.hom.app
            (op Z)
            ((((QuotientObject.pullbackFunctor J A B d g).obj z).torsor.toMap
              ((abelianSheafToGrpSheaf (J.over V)).map
                ((J.overPullback AddCommGrpCat V).map φ₀))).hom.app (op Z) t) =
          ((z.torsor.toMap
            ((abelianSheafToGrpSheaf (J.over U)).map
              ((J.overPullback AddCommGrpCat U).map φ₀))).hom.app (op ((Over.map g).obj Z)) t) := by
      intro z t
      have h2 := congrArg (fun k => k.hom.app (op Z) t)
        (QuotientObject.restrictionComparisonComponent_toMap φ₀ φ₁ h g z)
      exact h2
    have hpullact : ∀ {s0 s1 : sliceQuotientObjects J A' B' d' U} (u : s0 ⟶ s1)
        (t : s0.torsor.sheaf.obj.obj (op ((Over.map g).obj Z))),
        ((QuotientObject.pullbackFunctor J A' B' d' g).map u).toIso.hom.hom.hom.app (op Z) t =
          u.toIso.hom.hom.hom.app (op ((Over.map g).obj Z)) t := by
      intro s0 s1 u t
      have h2 := congrArg (fun k => k.hom.app (op Z) t)
        (QuotientObject.pullbackFunctor_map_hom J A' B' d' g u)
      exact h2
    rw [hμTten _ _ Z _ _,
      ((QuotientObject.restrictionPullbackComparison φ₀ φ₁ h g).hom.app x).toIso.hom.map_smul,
      ((QuotientObject.restrictionPullbackComparison φ₀ φ₁ h g).hom.app y).toIso.hom.map_smul,
      hθact x _, hθact y _, Functor.LaxMonoidal.comp_μ, hcompapp]
    dsimp only
    simp only [Functor.comp_obj]
    rw [htrμ]
    simp only [Torsor.pullback_smul J A' g _ Z ν _, Torsor.pullback_smul J A' g _ Z ν' _, hpullact]
    have hloc_in := hlocU x y ((Over.map g).obj Z) p0 q0 ν ν'
    dsimp only at hloc_in
    rw [hloc_in]

set_option backward.isDefEq.respectTransparency false in
private theorem restrictionPullbackComparison_isMonoidal
    (d : A ⟶ B) (d' : A' ⟶ B') (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') {U V : C} (g : V ⟶ U) :
    letI : MonoidalCategory (sliceQuotientObjects J A B d U) :=
      (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
    letI : MonoidalCategory (sliceQuotientObjects J A B d V) :=
      (Classical.choose (abelianQuotientStack_picardStructure J A B d)) V
    letI : MonoidalCategory (sliceQuotientObjects J A' B' d' U) :=
      (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
    letI : MonoidalCategory (sliceQuotientObjects J A' B' d' V) :=
      (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) V
    letI : SymmetricCategory (sliceQuotientObjects J A B d U) :=
      (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))) U
    letI : SymmetricCategory (sliceQuotientObjects J A B d V) :=
      (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))) V
    letI : SymmetricCategory (sliceQuotientObjects J A' B' d' U) :=
      (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))) U
    letI : SymmetricCategory (sliceQuotientObjects J A' B' d' V) :=
      (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))) V
    letI : (QuotientObject.pullbackFunctor J A B d g).Monoidal :=
      Classical.choose ((Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d)))).2 g)
    letI : (QuotientObject.pullbackFunctor J A' B' d' g).Monoidal :=
      Classical.choose ((Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d')))).2 g)
    letI : (QuotientObject.pushforward (J := J.over V)
        ((J.overPullback AddCommGrpCat V).map φ₀) ((J.overPullback AddCommGrpCat V).map φ₁)
        ((J.overPullback AddCommGrpCat V).map_commSq (CommSq.mk h)).w).Braided :=
      Classical.choose (QuotientObject.pushforward_local_additive (d := d) (d' := d') V
        ((J.overPullback AddCommGrpCat V).map φ₀) 0 ((J.overPullback AddCommGrpCat V).map φ₁) 0
        ((J.overPullback AddCommGrpCat V).map_commSq (CommSq.mk h)).w (by simp)).1
    letI : (QuotientObject.pushforward (J := J.over U)
        ((J.overPullback AddCommGrpCat U).map φ₀) ((J.overPullback AddCommGrpCat U).map φ₁)
        ((J.overPullback AddCommGrpCat U).map_commSq (CommSq.mk h)).w).Braided :=
      Classical.choose (QuotientObject.pushforward_local_additive (d := d) (d' := d') U
        ((J.overPullback AddCommGrpCat U).map φ₀) 0 ((J.overPullback AddCommGrpCat U).map φ₁) 0
        ((J.overPullback AddCommGrpCat U).map_commSq (CommSq.mk h)).w (by simp)).1
    NatTrans.IsMonoidal (QuotientObject.restrictionPullbackComparison φ₀ φ₁ h g).hom := by
    letI : MonoidalCategory (sliceQuotientObjects J A B d U) :=
      (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
    letI : MonoidalCategory (sliceQuotientObjects J A B d V) :=
      (Classical.choose (abelianQuotientStack_picardStructure J A B d)) V
    letI : MonoidalCategory (sliceQuotientObjects J A' B' d' U) :=
      (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
    letI : MonoidalCategory (sliceQuotientObjects J A' B' d' V) :=
      (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) V
    letI : SymmetricCategory (sliceQuotientObjects J A B d U) :=
      (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))) U
    letI : SymmetricCategory (sliceQuotientObjects J A B d V) :=
      (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))) V
    letI : SymmetricCategory (sliceQuotientObjects J A' B' d' U) :=
      (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))) U
    letI : SymmetricCategory (sliceQuotientObjects J A' B' d' V) :=
      (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))) V
    letI : (QuotientObject.pullbackFunctor J A B d g).Monoidal :=
      Classical.choose ((Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d)))).2 g)
    letI : (QuotientObject.pullbackFunctor J A' B' d' g).Monoidal :=
      Classical.choose ((Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d')))).2 g)
    letI : (QuotientObject.pushforward (J := J.over V)
        ((J.overPullback AddCommGrpCat V).map φ₀) ((J.overPullback AddCommGrpCat V).map φ₁)
        ((J.overPullback AddCommGrpCat V).map_commSq (CommSq.mk h)).w).Braided :=
      Classical.choose (QuotientObject.pushforward_local_additive (d := d) (d' := d') V
        ((J.overPullback AddCommGrpCat V).map φ₀) 0 ((J.overPullback AddCommGrpCat V).map φ₁) 0
        ((J.overPullback AddCommGrpCat V).map_commSq (CommSq.mk h)).w (by simp)).1
    letI : (QuotientObject.pushforward (J := J.over U)
        ((J.overPullback AddCommGrpCat U).map φ₀) ((J.overPullback AddCommGrpCat U).map φ₁)
        ((J.overPullback AddCommGrpCat U).map_commSq (CommSq.mk h)).w).Braided :=
      Classical.choose (QuotientObject.pushforward_local_additive (d := d) (d' := d') U
        ((J.overPullback AddCommGrpCat U).map φ₀) 0 ((J.overPullback AddCommGrpCat U).map φ₁) 0
        ((J.overPullback AddCommGrpCat U).map_commSq (CommSq.mk h)).w (by simp)).1
    show NatTrans.IsMonoidal (QuotientObject.restrictionPullbackComparison φ₀ φ₁ h g).hom
    refine Stacks.CategoryTheory.NatTrans.isMonoidal_of_tensor _ ?_
    intro x y
    obtain ⟨hfT, -⟩ := quotientPicardSection_spec (J := J) (A := A') (B := B') (d := d')
    obtain ⟨hμTnat, -, -, -, -, -, -, -, hμTten⟩ := hfT V
    have tensor_ext : ∀ (x y z : sliceQuotientObjects J A' B' d' V) {φ ψ : x ⊗ y ⟶ z},
        (∀ (W : Over V) (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
          φ.toIso.hom.hom.hom.app (op W) (quotientPicardSection J A' B' d' V x y W p q) =
            ψ.toIso.hom.hom.hom.app (op W) (quotientPicardSection J A' B' d' V x y W p q)) →
        φ = ψ := by
      intro x y z φ ψ htest
      apply QuotientIso.ext (Iso.ext (Sheaf.Torsor.hom_ext ?_))
      ext X r
      have hS := (J.over V).intersection_covering (x.torsor.coversTop X.unop)
        (y.torsor.coversTop X.unop)
      apply (z.torsor.sheaf.property.isSheafFor _ hS).isSeparatedFor.ext
      rintro Z k ⟨⟨⟨X', ⟨p⟩⟩, ⟨i⟩⟩, ⟨⟨Y', ⟨q⟩⟩, ⟨j⟩⟩⟩
      change z.torsor.sheaf.obj.map k.op (φ.toIso.hom.hom.hom.app X r) =
        z.torsor.sheaf.obj.map k.op (ψ.toIso.hom.hom.hom.app X r)
      rw [← φ.toIso.hom.hom.hom.naturality_apply, ← ψ.toIso.hom.hom.hom.naturality_apply]
      let p' := x.torsor.sheaf.obj.map i.op p
      let q' := y.torsor.sheaf.obj.map j.op q
      obtain ⟨g1, hg1⟩ := MulAction.exists_smul_eq
        (((abelianSheafToGrpSheaf (J.over V)).obj (A'.over V)).obj.obj (op Z))
        (quotientPicardSection J A' B' d' V x y Z p' q') ((x ⊗ y).torsor.sheaf.obj.map k.op r)
      rw [← hg1, φ.toIso.hom.map_smul, ψ.toIso.hom.map_smul]
      exact congrArg (g1 • ·) (htest Z p' q')
    apply tensor_ext
    intro W a b
    have hcompapp : ∀ {s0 s1 s2 : sliceQuotientObjects J A' B' d' V} (u : s0 ⟶ s1) (v : s1 ⟶ s2)
        (t : s0.torsor.sheaf.obj.obj (op W)),
        (u ≫ v).toIso.hom.hom.hom.app (op W) t =
          v.toIso.hom.hom.hom.app (op W) (u.toIso.hom.hom.hom.app (op W) t) := fun u v t => rfl
    rw [hcompapp, hcompapp]
    have sep_ext : ∀ (z : sliceQuotientObjects J A' B' d' V) (W : Over V)
        (r1 r2 : z.torsor.sheaf.obj.obj (op W)) (S : Sieve W), S ∈ (J.over V) W →
        (∀ (Z : Over V) (f : Z ⟶ W), S f →
          z.torsor.sheaf.obj.map f.op r1 = z.torsor.sheaf.obj.map f.op r2) → r1 = r2 := by
      intro z W r1 r2 S hS h
      exact (z.torsor.sheaf.property.isSheafFor _ hS).isSeparatedFor.ext h
    have hS := (J.over V).intersection_covering
      (((QuotientObject.pullbackFunctor J A B d g).obj x).torsor.coversTop W)
      (((QuotientObject.pullbackFunctor J A B d g).obj y).torsor.coversTop W)
    apply sep_ext _ _ _ _ _ hS
    rintro Z f ⟨⟨⟨X', ⟨pX⟩⟩, ⟨i⟩⟩, ⟨⟨Y', ⟨qY⟩⟩, ⟨j⟩⟩⟩
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply,
      ← NatTrans.naturality_apply, ← NatTrans.naturality_apply, hμTnat]
    obtain ⟨g1, hg1⟩ := MulAction.exists_smul_eq
      (((abelianSheafToGrpSheaf (J.over V)).obj (A'.over V)).obj.obj (op Z))
      ((((QuotientObject.pullbackFunctor J A B d g).obj x).torsor.toMap
        ((abelianSheafToGrpSheaf (J.over V)).map
          ((J.overPullback AddCommGrpCat V).map φ₀))).hom.app (op Z)
        (((QuotientObject.pullbackFunctor J A B d g).obj x).torsor.sheaf.obj.map i.op pX))
      (((QuotientObject.pullbackFunctor J A B d g ⋙ (let restrict := J.overPullback AddCommGrpCat V; QuotientObject.pushforward (J := J.over V) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk h)).w)).obj x).torsor.sheaf.obj.map f.op a)
    obtain ⟨ν1m, hν1m⟩ := (abelianSheafToGrpSheafObjEquiv (A'.over V) (op Z)).surjective g1
    have ha : (((QuotientObject.pullbackFunctor J A B d g ⋙ (let restrict := J.overPullback AddCommGrpCat V; QuotientObject.pushforward (J := J.over V) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk h)).w)).obj x).torsor.sheaf.obj.map f.op a) =
        abelianSheafToGrpSheafObjEquiv (A'.over V) (op Z) (Multiplicative.ofAdd ν1m.toAdd) •
          ((((QuotientObject.pullbackFunctor J A B d g).obj x).torsor.toMap
            ((abelianSheafToGrpSheaf (J.over V)).map
              ((J.overPullback AddCommGrpCat V).map φ₀))).hom.app (op Z)
            (((QuotientObject.pullbackFunctor J A B d g).obj x).torsor.sheaf.obj.map i.op pX)) := by
      rw [← hg1, ← hν1m, ofAdd_toAdd]
    obtain ⟨g2, hg2⟩ := MulAction.exists_smul_eq
      (((abelianSheafToGrpSheaf (J.over V)).obj (A'.over V)).obj.obj (op Z))
      ((((QuotientObject.pullbackFunctor J A B d g).obj y).torsor.toMap
        ((abelianSheafToGrpSheaf (J.over V)).map
          ((J.overPullback AddCommGrpCat V).map φ₀))).hom.app (op Z)
        (((QuotientObject.pullbackFunctor J A B d g).obj y).torsor.sheaf.obj.map j.op qY))
      (((QuotientObject.pullbackFunctor J A B d g ⋙ (let restrict := J.overPullback AddCommGrpCat V; QuotientObject.pushforward (J := J.over V) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk h)).w)).obj y).torsor.sheaf.obj.map f.op b)
    obtain ⟨ν2m, hν2m⟩ := (abelianSheafToGrpSheafObjEquiv (A'.over V) (op Z)).surjective g2
    have hb : (((QuotientObject.pullbackFunctor J A B d g ⋙ (let restrict := J.overPullback AddCommGrpCat V; QuotientObject.pushforward (J := J.over V) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk h)).w)).obj y).torsor.sheaf.obj.map f.op b) =
        abelianSheafToGrpSheafObjEquiv (A'.over V) (op Z) (Multiplicative.ofAdd ν2m.toAdd) •
          ((((QuotientObject.pullbackFunctor J A B d g).obj y).torsor.toMap
            ((abelianSheafToGrpSheaf (J.over V)).map
              ((J.overPullback AddCommGrpCat V).map φ₀))).hom.app (op Z)
            (((QuotientObject.pullbackFunctor J A B d g).obj y).torsor.sheaf.obj.map j.op qY)) := by
      rw [← hg2, ← hν2m, ofAdd_toAdd]
    rw [ha, hb]
    exact (restrictionPullbackComparison_isMonoidal_left d d' φ₀ φ₁ h g x y Z (((QuotientObject.pullbackFunctor J A B d g).obj x).torsor.sheaf.obj.map i.op pX) (((QuotientObject.pullbackFunctor J A B d g).obj y).torsor.sheaf.obj.map j.op qY) ν1m.toAdd ν2m.toAdd).trans
      (restrictionPullbackComparison_isMonoidal_right d d' φ₀ φ₁ h g x y Z (((QuotientObject.pullbackFunctor J A B d g).obj x).torsor.sheaf.obj.map i.op pX) (((QuotientObject.pullbackFunctor J A B d g).obj y).torsor.sheaf.obj.map j.op qY) ν1m.toAdd ν2m.toAdd).symm

set_option backward.isDefEq.respectTransparency false in
/-- The chain-map pushforwards admit strong transformations between the quotient stacks
`[B/A]` and `[B'/A']` with the slice pushforwards as components and the canonical
restriction comparisons as naturality isomorphisms, together with fibre braided
structures, monoidal restriction structures, and monoidality of the naturality isomorphisms. -/
@[blueprint "def.stack_layer.users.normal_cone.joint_monoidal_assignment.base_data.sum_fields_trans"]
theorem QuotientObject.MonoidalStackMorphism.exists_trans_sum_fields :
    ∃ (η : ∀ (φ₀ : A ⟶ A') (φ₁ : B ⟶ B'), d ≫ φ₁ = φ₀ ≫ d' →
        Pseudofunctor.StrongTrans (abelianQuotientStack J A B d) (abelianQuotientStack J A' B' d'))
      (happ : ∀ (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (U : C),
        (η φ₀ φ₁ h).app ⟨op U⟩ =
          (QuotientObject.pushforward (J := J.over U) ((J.overPullback AddCommGrpCat U).map φ₀)
            ((J.overPullback AddCommGrpCat U).map φ₁)
            (by rw [← Functor.map_comp, ← Functor.map_comp, h])).toCatHom)
      (hnat : ∀ (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') {U V : C} (g : V ⟶ U),
        (η φ₀ φ₁ h).naturality g.op.toLoc =
          eqToIso (congrArg (fun F => (abelianQuotientStack J A B d).map g.op.toLoc ≫ F)
            (happ φ₀ φ₁ h V)) ≪≫
          Cat.Hom.isoMk (QuotientObject.restrictionPullbackComparison φ₀ φ₁ h g) ≪≫
          eqToIso (congrArg (fun F => F ≫ (abelianQuotientStack J A' B' d').map g.op.toLoc)
            (happ φ₀ φ₁ h U).symm))
      (b : ∀ (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (U : C),
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
        letI : SymmetricCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))) U
        letI : SymmetricCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))) U
        ((η φ₀ φ₁ h).app ⟨op U⟩).toFunctor.Braided)
      (hB : ∀ (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (U : C),
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
        letI : SymmetricCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))) U
        letI : SymmetricCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))) U
        let restrict := J.overPullback AddCommGrpCat U
        HEq (b φ₀ φ₁ h U)
          (Classical.choose (QuotientObject.pushforward_local_additive (d := d) (d' := d') U
            (restrict.map φ₀) 0 (restrict.map φ₁) 0
            (restrict.map_commSq (CommSq.mk h)).w (by simp)).1))
      (sr : ∀ {U V : C} (g : V ⟶ U),
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op V⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A B d)) V
        ((abelianQuotientStack J A B d).map g.op.toLoc).toFunctor.Monoidal)
      (tr : ∀ {U V : C} (g : V ⟶ U),
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op V⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) V
        ((abelianQuotientStack J A' B' d').map g.op.toLoc).toFunctor.Monoidal)
      (hsr : ∀ {U V : C} (g : V ⟶ U),
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op V⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A B d)) V
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op V⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) V
        sr g = Classical.choose ((Classical.choose_spec (Classical.choose_spec
          (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d)))).2 g))
      (htr : ∀ {U V : C} (g : V ⟶ U),
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op V⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A B d)) V
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op V⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) V
        tr g = Classical.choose ((Classical.choose_spec (Classical.choose_spec
          (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d')))).2 g)),
      ∀ (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') {U V : C} (g : V ⟶ U),
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op V⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A B d)) V
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op V⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) V
        letI : SymmetricCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))) U
        letI : SymmetricCategory ((abelianQuotientStack J A B d).obj ⟨op V⟩) :=
          (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))) V
        letI : SymmetricCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))) U
        letI : SymmetricCategory ((abelianQuotientStack J A' B' d').obj ⟨op V⟩) :=
          (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))) V
        letI := b φ₀ φ₁ h U
        letI := b φ₀ φ₁ h V
        letI := sr g
        letI := tr g
        letI : ((abelianQuotientStack J A B d).map g.op.toLoc ≫ (η φ₀ φ₁ h).app ⟨op V⟩).toFunctor.LaxMonoidal :=
          inferInstanceAs (((abelianQuotientStack J A B d).map g.op.toLoc).toFunctor ⋙ ((η φ₀ φ₁ h).app ⟨op V⟩).toFunctor).LaxMonoidal
        letI : ((η φ₀ φ₁ h).app ⟨op U⟩ ≫ (abelianQuotientStack J A' B' d').map g.op.toLoc).toFunctor.LaxMonoidal :=
          inferInstanceAs (((η φ₀ φ₁ h).app ⟨op U⟩).toFunctor ⋙ ((abelianQuotientStack J A' B' d').map g.op.toLoc).toFunctor).LaxMonoidal
        NatTrans.IsMonoidal ((η φ₀ φ₁ h).naturality g.op.toLoc).hom.toNatTrans := by
  refine ⟨fun φ₀ φ₁ h =>
    { app := fun a =>
        (let restrict := J.overPullback AddCommGrpCat a.as.unop
         QuotientObject.pushforward (J := J.over a.as.unop) (restrict.map φ₀)
           (restrict.map φ₁) (restrict.map_commSq (CommSq.mk h)).w).toCatHom
      naturality := fun {a b} f =>
        Cat.Hom.isoMk (QuotientObject.restrictionPullbackComparison φ₀ φ₁ h f.as.unop)
      naturality_naturality := by
        intro ⟨op U⟩ ⟨op V⟩ f g θ
        obtain rfl := LocallyDiscrete.eq_of_hom θ
        obtain rfl := Subsingleton.elim θ (𝟙 f)
        cat_disch
      naturality_id := by
        intro a
        cases a
        rename_i as'
        dsimp only [abelianQuotientStack, LocallyDiscrete.mkPseudofunctor,
          CategoryTheory.pseudofunctorOfIsLocallyDiscrete]
        ext x
        simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_toNatTrans, Cat.whiskerRight_toNatTrans,
          Cat.Hom.isoMk_hom, Cat.leftUnitor_hom_app, Cat.rightUnitor_inv_app,
          Functor.whiskerLeft_app, Functor.whiskerRight_app,
          NatTrans.toCatHom₂_toNatTrans, Functor.toCatHom_toFunctor,
          LocallyDiscrete.id_as, unop_id, eqToHom_refl, Category.comp_id]
        have hid := congrArg (fun τ => τ.hom.app x)
          (QuotientObject.restrictionComparison_identity φ₀ φ₁ h as'.unop)
        simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
          Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
          Functor.leftUnitor_hom_app, Iso.symm_hom, Functor.rightUnitor_inv_app,
          Category.id_comp] at hid
        rw [hid, Category.assoc]
        simp
      naturality_comp := by
        intro a b c f g
        cases a
        rename_i as'
        cases b
        rename_i bs'
        cases c
        rename_i cs'
        obtain ⟨f⟩ := f
        obtain ⟨g⟩ := g
        dsimp only [abelianQuotientStack, LocallyDiscrete.mkPseudofunctor,
          CategoryTheory.pseudofunctorOfIsLocallyDiscrete]
        ext x
        simp only [Cat.whiskerLeft_toNatTrans, Cat.whiskerRight_toNatTrans,
          Cat.Hom.isoMk_hom, Cat.associator_hom_toNatTrans,
          Cat.associator_inv_toNatTrans, Cat.Hom.toNatTrans_comp,
          Functor.whiskerLeft_app, Functor.whiskerRight_app,
          Functor.associator_hom_app, Functor.associator_inv_app,
          NatTrans.comp_app, NatTrans.toCatHom₂_toNatTrans, Functor.toCatHom_toFunctor,
          Functor.comp_obj, Cat.Hom.comp_toFunctor,
          LocallyDiscrete.comp_as, unop_comp,
          Category.comp_id, Category.id_comp]
        have hcomp := congrArg (fun τ => τ.hom.app x)
          (QuotientObject.restrictionComparison_composition φ₀ φ₁ h g.unop f.unop)
        simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
          Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
          Functor.associator_hom_app, Iso.symm_hom, Functor.associator_inv_app,
          Category.comp_id, Category.id_comp] at hcomp
        exact hcomp }, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro φ₀ φ₁ h U
    rfl
  · intro φ₀ φ₁ h U V g
    dsimp only
    simp only [eqToIso_refl]
    rfl
  · intro φ₀ φ₁ h U
    exact Classical.choose (QuotientObject.pushforward_local_additive (d := d) (d' := d') U
      ((J.overPullback AddCommGrpCat U).map φ₀) 0 ((J.overPullback AddCommGrpCat U).map φ₁) 0
      ((J.overPullback AddCommGrpCat U).map_commSq (CommSq.mk h)).w (by simp)).1
  · intro φ₀ φ₁ h U
    exact HEq.rfl
  · intro U V g
    exact Classical.choose ((Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d)))).2 g)
  · intro U V g
    exact Classical.choose ((Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d')))).2 g)
  · intro U V g
    rfl
  · intro U V g
    rfl
  · intro φ₀ φ₁ h U V g
    letI : MonoidalCategory (sliceQuotientObjects J A B d U) :=
      (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
    letI : MonoidalCategory (sliceQuotientObjects J A B d V) :=
      (Classical.choose (abelianQuotientStack_picardStructure J A B d)) V
    letI : MonoidalCategory (sliceQuotientObjects J A' B' d' U) :=
      (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
    letI : MonoidalCategory (sliceQuotientObjects J A' B' d' V) :=
      (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) V
    letI : SymmetricCategory (sliceQuotientObjects J A B d U) :=
      (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))) U
    letI : SymmetricCategory (sliceQuotientObjects J A B d V) :=
      (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))) V
    letI : SymmetricCategory (sliceQuotientObjects J A' B' d' U) :=
      (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))) U
    letI : SymmetricCategory (sliceQuotientObjects J A' B' d' V) :=
      (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))) V
    letI : (QuotientObject.pullbackFunctor J A B d g).Monoidal :=
      Classical.choose ((Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d)))).2 g)
    letI : (QuotientObject.pullbackFunctor J A' B' d' g).Monoidal :=
      Classical.choose ((Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d')))).2 g)
    letI : (QuotientObject.pushforward (J := J.over V)
        ((J.overPullback AddCommGrpCat V).map φ₀) ((J.overPullback AddCommGrpCat V).map φ₁)
        ((J.overPullback AddCommGrpCat V).map_commSq (CommSq.mk h)).w).Braided :=
      Classical.choose (QuotientObject.pushforward_local_additive (d := d) (d' := d') V
        ((J.overPullback AddCommGrpCat V).map φ₀) 0 ((J.overPullback AddCommGrpCat V).map φ₁) 0
        ((J.overPullback AddCommGrpCat V).map_commSq (CommSq.mk h)).w (by simp)).1
    letI : (QuotientObject.pushforward (J := J.over U)
        ((J.overPullback AddCommGrpCat U).map φ₀) ((J.overPullback AddCommGrpCat U).map φ₁)
        ((J.overPullback AddCommGrpCat U).map_commSq (CommSq.mk h)).w).Braided :=
      Classical.choose (QuotientObject.pushforward_local_additive (d := d) (d' := d') U
        ((J.overPullback AddCommGrpCat U).map φ₀) 0 ((J.overPullback AddCommGrpCat U).map φ₁) 0
        ((J.overPullback AddCommGrpCat U).map_commSq (CommSq.mk h)).w (by simp)).1
    show NatTrans.IsMonoidal (QuotientObject.restrictionPullbackComparison φ₀ φ₁ h g).hom
    exact restrictionPullbackComparison_isMonoidal d d' φ₀ φ₁ h g

end HodgeAtoms.Stack
