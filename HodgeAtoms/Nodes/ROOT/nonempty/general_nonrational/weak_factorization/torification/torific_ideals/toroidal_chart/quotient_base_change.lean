module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Action
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.good_quotient_factorization.c.global_invariants
import HodgeAtoms.Nodes.«def».gm_weight_function.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.weight_grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.induced_quotient_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.toroidal_chart.degree_zero_base_change
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LocalAcyclicity.BaseChange

/-!
# Quotients and base change from the quotient

If an equivariant morphism `V → X` of affine schemes with an action of the multiplicative group is
the base change of a morphism `A₀ → R₀` along an invariant morphism `X → R₀`, then the morphism of
the quotients is a base change of `A₀ → R₀` as well, and `V` is the pullback of `X` along the
morphism of the quotients.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj

universe u

namespace HodgeAtoms

/-- A square of affine schemes is cartesian if the square of global functions is a pushout. -/
private theorem isPullback_of_isPushout_appTop {P X Y Z : Scheme.{u}} [IsAffine P] [IsAffine X]
    [IsAffine Y] [IsAffine Z] {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPushout f.appTop g.appTop fst.appTop snd.appTop) : IsPullback fst snd f g :=
  (isPullback_SpecMap_of_isPushout _ _ _ _ h).of_iso P.isoSpec.symm X.isoSpec.symm Y.isoSpec.symm
    Z.isoSpec.symm (Scheme.isoSpec_inv_naturality fst) (Scheme.isoSpec_inv_naturality snd)
    (Scheme.isoSpec_inv_naturality f) (Scheme.isoSpec_inv_naturality g)

/-- A pushout square of rings makes the map from the tensor product bijective. -/
private theorem productMap_bijective_of_isPushout {R S R' S' : Type u} [CommRing R] [CommRing S]
    [CommRing R'] [CommRing S'] [Algebra R S] [Algebra R R'] [Algebra R S'] [Algebra S S']
    [Algebra R' S'] [IsScalarTower R S S'] [IsScalarTower R R' S'] [Algebra.IsPushout R S R' S'] :
    Function.Bijective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom R S S')
      (IsScalarTower.toAlgHom R R' S')) := by
  have h : ⇑(Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom R S S')
      (IsScalarTower.toAlgHom R R' S')) = Algebra.IsPushout.equiv R S R' S' := by
    funext t
    induction t with
    | tmul a b =>
      rw [Algebra.TensorProduct.productMap_apply_tmul, Algebra.IsPushout.equiv_tmul]
      rfl
    | add s t hs ht => rw [map_add, map_add, hs, ht]
  rw [h]
  exact (Algebra.IsPushout.equiv R S R' S').bijective

/-- Let `V` and `X` be affine schemes with actions of the multiplicative group and affine good
quotients `QV` and `QX`, and let `θ : V → X` be equivariant. If `V` is the pullback of `X` along a
morphism `e : A₀ → R₀` of affine schemes, by an invariant morphism `X → QX → R₀` and an invariant
morphism `V → QV → A₀`, then `θ` induces a morphism `g : QV → QX`, which is the base change of `e`,
and `V` is the pullback of `X` along `g`. -/
theorem exists_quotient_base_change (K : Type u) [Field K]
    (V X QV QX : Over (Spec (CommRingCat.of K))) [IsAffine V.left] [IsAffine X.left]
    [IsAffine QV.left] [IsAffine QX.left] [actV : ModObj (multiplicativeGroupScheme K).X V]
    [actX : ModObj (multiplicativeGroupScheme K).X X] (qV : V ⟶ QV)
    (hqV : actV.smul ≫ qV = snd (multiplicativeGroupScheme K).X V ≫ qV)
    (hgoodV : affineGoodQuotient (multiplicativeGroupScheme K).X V QV actV qV hqV) (qX : X ⟶ QX)
    (hqX : actX.smul ≫ qX = snd (multiplicativeGroupScheme K).X X ≫ qX)
    (hgoodX : affineGoodQuotient (multiplicativeGroupScheme K).X X QX actX qX hqX) (θ : V ⟶ X)
    [hη : IsModHom (multiplicativeGroupScheme K).X θ] {A₀ R₀ : Scheme.{u}} [IsAffine A₀]
    [IsAffine R₀] (e : A₀ ⟶ R₀) (a : QV.left ⟶ A₀) (r : QX.left ⟶ R₀)
    (hP : IsPullback θ.left (qV.left ≫ a) (qX.left ≫ r) e) :
    ∃ g : QV ⟶ QX, qV ≫ g = θ ≫ qX ∧ IsPullback g.left a r e ∧
      IsPullback θ.left qV.left qX.left g.left := by
  have hf : actV.smul ≫ (θ ≫ qX) = snd (multiplicativeGroupScheme K).X V ≫ (θ ≫ qX) := by
    have h1 : actV.smul ≫ θ = (multiplicativeGroupScheme K).X ◁ θ ≫ actX.smul := hη.smul_hom
    rw [← Category.assoc, h1, Category.assoc, hqX, ← Category.assoc, whiskerLeft_snd,
      Category.assoc]
  obtain ⟨g, hg, -⟩ := lunaInducedQuotientMorphism K (multiplicativeGroupScheme K).X V QV QX actV qV
    hqV hgoodV (θ ≫ qX) hf
  have hg' : qV.left ≫ g.left = θ.left ≫ qX.left := congrArg CommaMorphism.left hg
  have hinjV : Function.Injective qV.left.appTop :=
    (goodQuotientGlobalInvariants _ V QV actV qV hqV hgoodV).1
  have hinjX : Function.Injective qX.left.appTop :=
    (goodQuotientGlobalInvariants _ X QX actX qX hqX hgoodX).1
  have hsq : a ≫ e = g.left ≫ r := by
    refine ext_of_isAffine (ConcreteCategory.hom_ext _ _ fun x => hinjV ?_)
    have h1 : qV.left ≫ a ≫ e = qV.left ≫ g.left ≫ r := by
      rw [← Category.assoc, ← hP.w, reassoc_of% hg']
    have h2 := ConcreteCategory.congr_hom (congrArg Scheme.Hom.appTop h1) x
    rw [Scheme.Hom.comp_appTop qV.left (a ≫ e), Scheme.Hom.comp_appTop qV.left (g.left ≫ r),
      ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h2
    exact h2
  -- the six rings of functions as algebras over each other
  let algRA : Algebra Γ(R₀, ⊤) Γ(A₀, ⊤) := e.appTop.hom.toAlgebra
  let algRN₀ : Algebra Γ(R₀, ⊤) Γ(QX.left, ⊤) := r.appTop.hom.toAlgebra
  let algRN : Algebra Γ(R₀, ⊤) Γ(X.left, ⊤) := (qX.left ≫ r).appTop.hom.toAlgebra
  let algRC₀ : Algebra Γ(R₀, ⊤) Γ(QV.left, ⊤) := (a ≫ e).appTop.hom.toAlgebra
  let algRC : Algebra Γ(R₀, ⊤) Γ(V.left, ⊤) := ((qV.left ≫ a) ≫ e).appTop.hom.toAlgebra
  let algN₀N : Algebra Γ(QX.left, ⊤) Γ(X.left, ⊤) := qX.left.appTop.hom.toAlgebra
  let algC₀C : Algebra Γ(QV.left, ⊤) Γ(V.left, ⊤) := qV.left.appTop.hom.toAlgebra
  let algAC₀ : Algebra Γ(A₀, ⊤) Γ(QV.left, ⊤) := a.appTop.hom.toAlgebra
  let algAC : Algebra Γ(A₀, ⊤) Γ(V.left, ⊤) := (qV.left ≫ a).appTop.hom.toAlgebra
  let algN₀C₀ : Algebra Γ(QX.left, ⊤) Γ(QV.left, ⊤) := g.left.appTop.hom.toAlgebra
  let algNC : Algebra Γ(X.left, ⊤) Γ(V.left, ⊤) := θ.left.appTop.hom.toAlgebra
  have t1 : IsScalarTower Γ(R₀, ⊤) Γ(QX.left, ⊤) Γ(X.left, ⊤) := .of_algebraMap_eq' <|
    congrArg CommRingCat.Hom.hom (Scheme.Hom.comp_appTop qX.left r)
  have t2 : IsScalarTower Γ(R₀, ⊤) Γ(A₀, ⊤) Γ(QV.left, ⊤) := .of_algebraMap_eq' <|
    congrArg CommRingCat.Hom.hom (Scheme.Hom.comp_appTop a e)
  have t3 : IsScalarTower Γ(R₀, ⊤) Γ(QX.left, ⊤) Γ(QV.left, ⊤) := .of_algebraMap_eq' <|
    congrArg CommRingCat.Hom.hom ((congrArg Scheme.Hom.appTop hsq).trans
      (Scheme.Hom.comp_appTop g.left r))
  have t4 : IsScalarTower Γ(R₀, ⊤) Γ(A₀, ⊤) Γ(V.left, ⊤) := .of_algebraMap_eq' <|
    congrArg CommRingCat.Hom.hom (Scheme.Hom.comp_appTop (qV.left ≫ a) e)
  have t5 : IsScalarTower Γ(R₀, ⊤) Γ(X.left, ⊤) Γ(V.left, ⊤) := .of_algebraMap_eq' <|
    congrArg CommRingCat.Hom.hom ((congrArg Scheme.Hom.appTop hP.w.symm).trans
      (Scheme.Hom.comp_appTop θ.left (qX.left ≫ r)))
  have t6 : IsScalarTower Γ(A₀, ⊤) Γ(QV.left, ⊤) Γ(V.left, ⊤) := .of_algebraMap_eq' <|
    congrArg CommRingCat.Hom.hom (Scheme.Hom.comp_appTop qV.left a)
  have t7 : IsScalarTower Γ(R₀, ⊤) Γ(QV.left, ⊤) Γ(V.left, ⊤) := .of_algebraMap_eq' <|
    congrArg CommRingCat.Hom.hom ((congrArg Scheme.Hom.appTop (Category.assoc qV.left a e)).trans
      (Scheme.Hom.comp_appTop qV.left (a ≫ e)))
  have hcomm : ∀ x : Γ(QX.left, ⊤), algebraMap Γ(X.left, ⊤) Γ(V.left, ⊤)
      (algebraMap Γ(QX.left, ⊤) Γ(X.left, ⊤) x) = algebraMap Γ(QV.left, ⊤) Γ(V.left, ⊤)
        (algebraMap Γ(QX.left, ⊤) Γ(QV.left, ⊤) x) := fun x =>
    ConcreteCategory.congr_hom (((Scheme.Hom.comp_appTop θ.left qX.left).symm.trans
      (congrArg Scheme.Hom.appTop hg'.symm)).trans (Scheme.Hom.comp_appTop qV.left g.left)) x
  have hpush : Algebra.IsPushout Γ(R₀, ⊤) Γ(A₀, ⊤) Γ(X.left, ⊤) Γ(V.left, ⊤) :=
    CommRingCat.isPushout_iff_isPushout.mp (isPushout_appTop_of_isPullback hP).flip
  obtain ⟨𝒩, h𝒩, h𝒩₀, h𝒩w⟩ := exists_weight_grading K X QX qX (congrArg CommaMorphism.left hqX)
    hgoodX fun _ => rfl
  obtain ⟨𝒞, h𝒞, h𝒞₀, h𝒞w⟩ := exists_weight_grading K V QV qV (congrArg CommaMorphism.left hqV)
    hgoodV fun _ => rfl
  have hbij := productMap_bijective_degree_zero (R₀ := Γ(R₀, ⊤)) (A₀ := Γ(A₀, ⊤)) hcomm 𝒩 hinjX h𝒩₀
    𝒞 hinjV h𝒞₀ (fun d x hx => (h𝒞w d _).mpr (((h𝒩w d x).mp hx).pullback θ))
    (productMap_bijective_of_isPushout (R := Γ(R₀, ⊤)) (S := Γ(A₀, ⊤)) (R' := Γ(X.left, ⊤))
      (S' := Γ(V.left, ⊤)))
  have hpush₀ : Algebra.IsPushout Γ(R₀, ⊤) Γ(A₀, ⊤) Γ(QX.left, ⊤) Γ(QV.left, ⊤) :=
    Stacks.Algebra.IsPushout.of_bijective_tensorProduct_lift hbij
  have hP₀ : IsPullback g.left a r e :=
    isPullback_of_isPushout_appTop (CommRingCat.isPushout_iff_isPushout.mpr hpush₀).flip
  exact ⟨g, hg, hP₀, (IsPullback.of_right hP.flip hg' hP₀.flip).flip⟩

end HodgeAtoms
