module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.LinearMap
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.CategoryTheory.Monoidal.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Scaling
import TauCeti.AlgebraicGeometry.Gluing.Pushout
import TauCeti.AlgebraicGeometry.Scheme.LocallyDirected
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec
import TauCeti.AlgebraicGeometry.AffineGroupScheme.Image
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.Algebra.Polynomial.Laurent

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open scoped MonObj AlgebraicGeometry Polynomial

namespace HodgeAtoms.SeidelVarietyHelpers

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "A1Over" => Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[X])))

private def torusUnit : (MonoidAlgebra ℂ (Multiplicative (ULift.{0} (Fin 1) →₀ ℤ)))ˣ where
  val := MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single ⟨0⟩ 1)) 1
  inv := MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single ⟨0⟩ (-1))) 1
  val_inv := by
    rw [MonoidAlgebra.single_mul_single, ← ofAdd_add, ← Finsupp.single_add, add_neg_cancel,
      Finsupp.single_zero, ofAdd_zero, mul_one]
    rfl
  inv_val := by
    rw [MonoidAlgebra.single_mul_single, ← ofAdd_add, ← Finsupp.single_add, neg_add_cancel,
      Finsupp.single_zero, ofAdd_zero, mul_one]
    rfl

private lemma torusUnit_zpow (n : ℤ) :
    (torusUnit ^ n).val =
      MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) n)) 1 := by
  induction n using Int.induction_on with
  | zero => simp; rfl
  | succ k hk =>
    rw [zpow_add, Units.val_mul, hk, zpow_one]
    simp only [torusUnit, MonoidAlgebra.single_mul_single, ← ofAdd_add, ← Finsupp.single_add, mul_one]
  | pred k hk =>
    have hinv : (torusUnit ^ (-1 : ℤ)).val = torusUnit.inv := by rw [zpow_neg_one]; rfl
    rw [sub_eq_add_neg, zpow_add, Units.val_mul, hk, hinv]
    dsimp [torusUnit]
    rw [MonoidAlgebra.single_mul_single, ← ofAdd_add, ← Finsupp.single_add, mul_one,
      ← sub_eq_add_neg]

private def torusToLaurentAlgEquiv :
    MonoidAlgebra ℂ (Multiplicative (ULift.{0} (Fin 1) →₀ ℤ)) ≃ₐ[ℂ] LaurentPolynomial ℂ :=
  let toFun : MonoidAlgebra ℂ (Multiplicative (ULift.{0} (Fin 1) →₀ ℤ)) →ₐ[ℂ]
      LaurentPolynomial ℂ :=
    MonoidAlgebra.lift ℂ (LaurentPolynomial ℂ) (Multiplicative (ULift.{0} (Fin 1) →₀ ℤ))
      { toFun := fun m => LaurentPolynomial.T (Multiplicative.toAdd m ⟨0⟩)
        map_one' := by simp only [toAdd_one, Finsupp.coe_zero, Pi.zero_apply, LaurentPolynomial.T_zero]
        map_mul' := fun a b => by
          simp only [toAdd_mul, Finsupp.coe_add, Pi.add_apply]
          exact LaurentPolynomial.T_add _ _ }
  let invFun : LaurentPolynomial ℂ →ₐ[ℂ]
      MonoidAlgebra ℂ (Multiplicative (ULift.{0} (Fin 1) →₀ ℤ)) :=
    AddMonoidAlgebra.lift ℂ (MonoidAlgebra ℂ (Multiplicative (ULift.{0} (Fin 1) →₀ ℤ))) ℤ
      { toFun := fun m => (torusUnit ^ Multiplicative.toAdd m).val
        map_one' := by simp only [toAdd_one, zpow_zero, Units.val_one]
        map_mul' := fun a b => by simp only [toAdd_mul, zpow_add, Units.val_mul] }
  AlgEquiv.ofAlgHom toFun invFun
    (by
      apply AlgHom.toRingHom_injective
      apply AddMonoidAlgebra.ringHom_ext
      · intro c
        change toFun (invFun (AddMonoidAlgebra.single 0 c)) = AddMonoidAlgebra.single 0 c
        have h0 : AddMonoidAlgebra.single (0 : ℤ) c = algebraMap ℂ (LaurentPolynomial ℂ) c := by
          rw [Algebra.algebraMap_eq_smul_one]
          change _ = c • AddMonoidAlgebra.single (0 : ℤ) (1 : ℂ)
          rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        rw [h0, AlgHom.commutes, AlgHom.commutes]
      · intro n
        change toFun (invFun (AddMonoidAlgebra.single n 1)) = AddMonoidAlgebra.single n 1
        rw [AddMonoidAlgebra.lift_single, one_smul]
        change toFun (torusUnit ^ n).val = LaurentPolynomial.T n
        rw [torusUnit_zpow n]
        dsimp [toFun]
        rw [MonoidAlgebra.lift_single, one_smul]
        change LaurentPolynomial.T
          ((Multiplicative.toAdd (Multiplicative.ofAdd (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) n))) ⟨0⟩) = _
        rw [toAdd_ofAdd, Finsupp.single_eq_same])
    (by
      apply AlgHom.toRingHom_injective
      apply MonoidAlgebra.ringHom_ext
      · intro c
        change invFun (toFun (MonoidAlgebra.single 1 c)) = MonoidAlgebra.single 1 c
        have h0 : MonoidAlgebra.single (1 : Multiplicative (ULift.{0} (Fin 1) →₀ ℤ)) c =
            algebraMap ℂ (MonoidAlgebra ℂ _) c := by
          rw [Algebra.algebraMap_eq_smul_one]
          change _ = c • MonoidAlgebra.single (1 : Multiplicative _) (1 : ℂ)
          rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        rw [h0, AlgHom.commutes, AlgHom.commutes]
      · intro m
        change invFun (toFun (MonoidAlgebra.single m 1)) = MonoidAlgebra.single m 1
        simp only [toFun, MonoidAlgebra.lift_single, one_smul]
        change invFun (AddMonoidAlgebra.single (Multiplicative.toAdd m ⟨0⟩) 1) = _
        rw [AddMonoidAlgebra.lift_single, one_smul]
        change (torusUnit ^ Multiplicative.toAdd m ⟨0⟩).val = MonoidAlgebra.single m 1
        rw [torusUnit_zpow]
        congr 1
        apply Multiplicative.toAdd.injective
        apply Finsupp.ext
        intro j
        rcases j with ⟨j⟩
        fin_cases j
        simp)

private lemma torusToLaurentAlgEquiv_symm_T1 :
    torusToLaurentAlgEquiv.symm (LaurentPolynomial.T 1) = torusUnit.val := by
  change AddMonoidAlgebra.lift ℂ _ ℤ _ (AddMonoidAlgebra.single (1 : ℤ) 1) = torusUnit.val
  rw [AddMonoidAlgebra.lift_single, one_smul]
  change (torusUnit ^ Multiplicative.toAdd (Multiplicative.ofAdd (1 : ℤ))).val = _
  rw [toAdd_ofAdd, zpow_one]

private lemma splitTorus_hom_eq :
    let e0 : (T₁).X.left ≅
        Spec (.of (MonoidAlgebra ℂ (Multiplicative (ULift.{0} (Fin 1) →₀ ℤ)))) :=
      eqToIso (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ _)
    (T₁).X.hom = e0.hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ
        (MonoidAlgebra ℂ (Multiplicative (ULift.{0} (Fin 1) →₀ ℤ))))) := by
  intro e0
  let G := TauCeti.SplitTorus.characterGroup (ULift.{0} (Fin 1))
  let H := (AlgebraicGeometry.hopfSpec (.of ℂ)).obj
    (Opposite.op (TauCeti.DiagonalizableGroup.coordinateRing ℂ G).obj)
  have hTdef : T₁ = H := TauCeti.DiagonalizableGroup.groupScheme_def ℂ G
  have hX : (T₁).X = H.X := congrArg Grp.X hTdef
  have hw : ((eqToIso hX).hom : (T₁).X ⟶ H.X).left ≫ H.X.hom = (T₁).X.hom :=
    ((eqToIso hX).hom : (T₁).X ⟶ H.X).w
  have hleft : ((eqToIso hX).hom : (T₁).X ⟶ H.X).left = eqToHom (congrArg Over.left hX) :=
    Over.eqToHom_left hX
  rw [← hw, hleft, TauCeti.hopfSpec_obj_X_hom, ← Category.assoc, eqToHom_trans]
  rfl

private def torusIsoScalingBase :
    (T₁).X ≅ Over.mk (TauCeti.AlgebraicGeometry.projectiveLine.scalingToBase ℂ) :=
  let e0 : (T₁).X.left ≅
      Spec (.of (MonoidAlgebra ℂ (Multiplicative (ULift.{0} (Fin 1) →₀ ℤ)))) :=
    eqToIso (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ _)
  let iso : Spec (.of (MonoidAlgebra ℂ (Multiplicative (ULift.{0} (Fin 1) →₀ ℤ)))) ≅
      Spec (.of (LaurentPolynomial ℂ)) :=
    Scheme.Spec.mapIso torusToLaurentAlgEquiv.symm.toRingEquiv.toCommRingCatIso.op
  let e : (T₁).X.left ≅ Spec (.of (LaurentPolynomial ℂ)) := e0 ≪≫ iso
  Over.isoMk e (by
    have hcomp : iso.hom ≫ TauCeti.AlgebraicGeometry.projectiveLine.scalingToBase ℂ =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ
          (MonoidAlgebra ℂ (Multiplicative (ULift.{0} (Fin 1) →₀ ℤ))))) := by
      change (Scheme.Spec.mapIso
        torusToLaurentAlgEquiv.symm.toRingEquiv.toCommRingCatIso.op).hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (LaurentPolynomial ℂ))) = _
      rw [Scheme.Spec.mapIso_hom]
      change Spec.map (CommRingCat.ofHom torusToLaurentAlgEquiv.symm.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (LaurentPolynomial ℂ))) = _
      rw [← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro c
      change torusToLaurentAlgEquiv.symm (algebraMap ℂ (LaurentPolynomial ℂ) c) = algebraMap ℂ _ c
      exact torusToLaurentAlgEquiv.symm.commutes c
    rw [splitTorus_hom_eq]
    change (e0.hom ≫ iso.hom) ≫ TauCeti.AlgebraicGeometry.projectiveLine.scalingToBase ℂ = _
    rw [Category.assoc, hcomp])

private lemma isOpenImmersion_toLaurent :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (Polynomial.toLaurent (R := ℂ)))) :=
  IsOpenImmersion.of_isLocalization Polynomial.X

/-- The open immersion of the rank-one split torus `𝔾_m` into `𝔸¹_ℂ = Spec ℂ[X]`. -/
def jT : (T₁).X ⟶ A1Over :=
  Over.homMk
    (torusIsoScalingBase.hom.left ≫ Spec.map (CommRingCat.ofHom (Polynomial.toLaurent (R := ℂ))))
    (by
      change (torusIsoScalingBase.hom.left ≫
          Spec.map (CommRingCat.ofHom (Polynomial.toLaurent (R := ℂ)))) ≫
          Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[X])) = (T₁).X.hom
      rw [Category.assoc, ← Spec.map_comp]
      have hcomm : CommRingCat.ofHom (algebraMap ℂ ℂ[X]) ≫
          CommRingCat.ofHom (Polynomial.toLaurent (R := ℂ)) =
          CommRingCat.ofHom (algebraMap ℂ (LaurentPolynomial ℂ)) := by
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro c
        change Polynomial.toLaurent (algebraMap ℂ ℂ[X] c) = algebraMap ℂ (LaurentPolynomial ℂ) c
        rw [← Polynomial.C_eq_algebraMap, Polynomial.toLaurent_C,
          LaurentPolynomial.C_eq_algebraMap]
      rw [hcomm]
      exact torusIsoScalingBase.hom.w)

lemma isOpenImmersion_jT : IsOpenImmersion jT.left := by
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (Polynomial.toLaurent (R := ℂ)))) :=
    isOpenImmersion_toLaurent
  have : IsIso torusIsoScalingBase.hom.left :=
    (Over.forget Sℂ).map_isIso torusIsoScalingBase.hom
  change IsOpenImmersion (torusIsoScalingBase.hom.left ≫
    Spec.map (CommRingCat.ofHom (Polynomial.toLaurent (R := ℂ))))
  infer_instance

private lemma jT_left_eq_eval₂ :
    jT.left =
      eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ _) ≫
        Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (algebraMap ℂ _) torusUnit.val)) := by
  change torusIsoScalingBase.hom.left ≫ Spec.map (CommRingCat.ofHom (Polynomial.toLaurent (R := ℂ))) = _
  let e0 : (T₁).X.left ≅
      Spec (.of (MonoidAlgebra ℂ (Multiplicative (ULift.{0} (Fin 1) →₀ ℤ)))) :=
    eqToIso (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ _)
  let iso : Spec (.of (MonoidAlgebra ℂ (Multiplicative (ULift.{0} (Fin 1) →₀ ℤ)))) ≅
      Spec (.of (LaurentPolynomial ℂ)) :=
    Scheme.Spec.mapIso torusToLaurentAlgEquiv.symm.toRingEquiv.toCommRingCatIso.op
  change (e0.hom ≫ iso.hom) ≫ Spec.map (CommRingCat.ofHom (Polynomial.toLaurent (R := ℂ))) = _
  rw [Category.assoc]
  dsimp only [iso]
  rw [Scheme.Spec.mapIso_hom]
  change e0.hom ≫ Spec.map (CommRingCat.ofHom torusToLaurentAlgEquiv.symm.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Polynomial.toLaurent (R := ℂ))) = _
  rw [← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro c
    change torusToLaurentAlgEquiv.symm (Polynomial.toLaurent (Polynomial.C c)) =
      Polynomial.eval₂ (algebraMap ℂ _) torusUnit.val (Polynomial.C c)
    rw [Polynomial.toLaurent_C, LaurentPolynomial.C_eq_algebraMap, Polynomial.eval₂_C]
    exact torusToLaurentAlgEquiv.symm.commutes c
  · simp [Polynomial.toLaurent_X, torusToLaurentAlgEquiv_symm_T1]

/-- On a complex point of the torus, `jT` evaluates the coordinate. -/
lemma jT_left_of_point (p : (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℂ)) ⟶ (T₁).X) :
    p.left ≫ jT.left = Spec.map (CommRingCat.ofHom (Polynomial.aeval
      ((TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift.{0} (Fin 1))
        p ⟨0⟩ : ℂˣ) : ℂ)).toRingHom) := by
  rw [jT_left_eq_eval₂]
  erw [← Category.assoc,
    TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv_apply_left_comp]
  change Spec.map (CommRingCat.ofHom
      ((TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv (R := ℂ) (A := ℂ)
        (TauCeti.SplitTorus.characterGroup (ULift.{0} (Fin 1))) p).ofConv :
          MonoidAlgebra ℂ (Multiplicative (ULift.{0} (Fin 1) →₀ ℤ)) →+* ℂ)) ≫
    Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (algebraMap ℂ _) torusUnit.val)) = _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro c
    change (TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv (R := ℂ) (A := ℂ)
        (TauCeti.SplitTorus.characterGroup (ULift.{0} (Fin 1))) p).ofConv
        (Polynomial.eval₂ (algebraMap ℂ _) torusUnit.val (Polynomial.C c)) =
      Polynomial.aeval _ (Polynomial.C c)
    rw [Polynomial.eval₂_C, Polynomial.aeval_C]
    exact AlgHom.commutes _ c
  · change (TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv (R := ℂ) (A := ℂ)
        (TauCeti.SplitTorus.characterGroup (ULift.{0} (Fin 1))) p).ofConv
        (Polynomial.eval₂ (algebraMap ℂ _) torusUnit.val Polynomial.X) =
      Polynomial.aeval _ Polynomial.X
    rw [Polynomial.eval₂_X, Polynomial.aeval_X]
    exact (TauCeti.SplitTorus.schemePointsMulEquiv_apply_coe p ⟨0⟩).symm

lemma range_jT_left :
    Set.range jT.left =
      ((PrimeSpectrum.basicOpen (Polynomial.X : ℂ[X]) : TopologicalSpace.Opens (PrimeSpectrum ℂ[X])) :
        Set (PrimeSpectrum ℂ[X])) := by
  change Set.range (torusIsoScalingBase.hom.left ≫
      Spec.map (CommRingCat.ofHom (Polynomial.toLaurent (R := ℂ)))) = _
  have : IsIso torusIsoScalingBase.hom.left :=
    (Over.forget Sℂ).map_isIso torusIsoScalingBase.hom
  have hsurj : Function.Surjective torusIsoScalingBase.hom.left :=
    (TopCat.epi_iff_surjective _).mp inferInstance
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, hsurj.range_eq, Set.image_univ]
  exact PrimeSpectrum.localization_away_comap_range (LaurentPolynomial ℂ) (Polynomial.X : ℂ[X])

private lemma powEnd_neg_one_eq_inv :
    (TauCeti.SplitTorus.powEnd ℂ (ULift (Fin 1)) (-1)).hom.hom = ι[(T₁).X] := by
  let A := MonoidAlgebra ℂ (Multiplicative (ULift.{0} (Fin 1) →₀ ℤ))
  let e0 : (T₁).X.left ≅ Spec (.of A) :=
    eqToIso (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ _)
  let p0Iso : (Spec (.of A)).asOver Sℂ ≅ (T₁).X :=
    Over.isoMk e0.symm (by
      erw [Iso.inv_comp_eq]
      exact splitTorus_hom_eq)
  let p0 : (Spec (.of A)).asOver Sℂ ⟶ (T₁).X := p0Iso.hom
  have heq : p0 ≫ (TauCeti.SplitTorus.powEnd ℂ (ULift (Fin 1)) (-1)).hom.hom =
      p0 ≫ ι[(T₁).X] := by
    apply (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := A) (sigma := ULift (Fin 1))).injective
    funext i
    rw [TauCeti.SplitTorus.schemePointsMulEquiv_powEnd, zpow_neg_one]
    have hinv : p0 ≫ ι[(T₁).X] = p0⁻¹ := (Hom.inv_def p0).symm
    rw [hinv, map_inv]
    rfl
  exact (cancel_epi p0).mp heq

private lemma grp_inv_left_of_eq {K₁ K₂ : Grp (Over Sℂ)} (h : K₁ = K₂) :
    ι[K₁.X].left = eqToHom (congrArg (fun K => K.X.left) h) ≫ ι[K₂.X].left ≫
      eqToHom (congrArg (fun K => K.X.left) h).symm := by
  subst h; simp

private lemma powEnd_neg_one_left :
    (TauCeti.SplitTorus.powEnd ℂ (ULift (Fin 1)) (-1)).hom.hom.left =
      eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ _) ≫
        Spec.map (CommRingCat.ofHom
          (HopfAlgebra.antipodeAlgHom ℂ
            (MonoidAlgebra ℂ (Multiplicative (ULift.{0} (Fin 1) →₀ ℤ)))).toRingHom) ≫
        eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ _).symm := by
  rw [powEnd_neg_one_eq_inv]
  let G := TauCeti.SplitTorus.characterGroup (ULift.{0} (Fin 1))
  let H := (AlgebraicGeometry.hopfSpec (CommRingCat.of ℂ)).obj
    (Opposite.op (TauCeti.DiagonalizableGroup.coordinateRing ℂ G).obj)
  have hTdef : T₁ = H := TauCeti.DiagonalizableGroup.groupScheme_def ℂ G
  rw [grp_inv_left_of_eq hTdef, TauCeti.hopfSpec_obj_inv_left]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  rfl

private lemma jT_comp_chart0_eq_inv_chart1 :
    jT.left ≫ TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι ℂ 0 =
      (TauCeti.SplitTorus.powEnd ℂ (ULift (Fin 1)) (-1)).hom.hom.left ≫
        jT.left ≫ TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι ℂ 1 := by
  open TauCeti.AlgebraicGeometry in
  rw [jT_left_eq_eval₂, Category.assoc, ← projectiveLine.polynomialPoint_def,
    projectiveLine.polynomialPoint_rev_of_mul_eq_one ℂ (algebraMap ℂ _) 0 torusUnit.val_inv]
  change eqToHom _ ≫ projectiveLine.polynomialPoint ℂ (algebraMap ℂ _) 1 torusUnit.inv = _
  rw [projectiveLine.polynomialPoint_def, powEnd_neg_one_left,
    Category.assoc, Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, ← Spec.map_comp_assoc]
  congr 2
  congr 1
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro c
    change (Polynomial.eval₂RingHom (algebraMap ℂ _) torusUnit.inv) (Polynomial.C c) =
      (HopfAlgebra.antipodeAlgHom ℂ
        (MonoidAlgebra ℂ (Multiplicative (ULift.{0} (Fin 1) →₀ ℤ))))
        ((Polynomial.eval₂RingHom (algebraMap ℂ _) torusUnit.val) (Polynomial.C c))
    rw [Polynomial.coe_eval₂RingHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      Polynomial.eval₂_C, AlgHom.commutes]
  · change (Polynomial.eval₂RingHom (algebraMap ℂ _) torusUnit.inv) Polynomial.X =
      HopfAlgebra.antipode ℂ
        ((Polynomial.eval₂RingHom (algebraMap ℂ _) torusUnit.val) Polynomial.X)
    rw [Polynomial.coe_eval₂RingHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
      Polynomial.eval₂_X]
    change MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (-1 : ℤ))) (1 : ℂ) =
      HopfAlgebra.antipode ℂ
        (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (1 : ℤ))) (1 : ℂ))
    rw [MonoidAlgebra.antipode_single, HopfAlgebra.antipode_one]
    have hinv : (Multiplicative.ofAdd (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (1 : ℤ)))⁻¹ =
        Multiplicative.ofAdd (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (-1 : ℤ)) := by
      rw [← ofAdd_neg, Finsupp.single_neg]
    rw [hinv]

lemma A1Over_iso_affineSpace :
    Nonempty (A1Over ≅ Over.mk (𝔸(ULift.{0} (Fin 1); Sℂ) ↘ Sℂ)) := by
  let toPoly : MvPolynomial (ULift.{0} (Fin 1)) ℂ →ₐ[ℂ] ℂ[X] :=
    MvPolynomial.aeval (fun _ => Polynomial.X)
  let fromPoly : ℂ[X] →ₐ[ℂ] MvPolynomial (ULift.{0} (Fin 1)) ℂ :=
    Polynomial.aeval (MvPolynomial.X ⟨0⟩)
  let eAlg : MvPolynomial (ULift.{0} (Fin 1)) ℂ ≃ₐ[ℂ] ℂ[X] :=
    AlgEquiv.ofAlgHom toPoly fromPoly
      (by
        apply AlgHom.toRingHom_injective
        apply Polynomial.ringHom_ext
        · intro c
          change toPoly (fromPoly (Polynomial.C c)) = Polynomial.C c
          rw [Polynomial.C_eq_algebraMap, AlgHom.commutes, AlgHom.commutes]
        · simp [toPoly, fromPoly])
      (by
        apply AlgHom.toRingHom_injective
        apply MvPolynomial.ringHom_ext
        · intro c
          have h0 : MvPolynomial.C c = algebraMap ℂ (MvPolynomial (ULift.{0} (Fin 1)) ℂ) c := rfl
          change fromPoly (toPoly (MvPolynomial.C c)) = MvPolynomial.C c
          rw [h0, AlgHom.commutes, AlgHom.commutes]
        · intro i
          rcases i with ⟨i⟩
          fin_cases i
          simp [toPoly, fromPoly])
  let iso : Spec (.of (MvPolynomial (ULift.{0} (Fin 1)) ℂ)) ≅ Spec (.of ℂ[X]) :=
    Scheme.Spec.mapIso eAlg.symm.toRingEquiv.toCommRingCatIso.op
  let eSpec : 𝔸(ULift.{0} (Fin 1); Sℂ) ≅ Spec (.of ℂ[X]) :=
    AffineSpace.SpecIso (ULift.{0} (Fin 1)) (.of ℂ) ≪≫ iso
  refine ⟨Over.isoMk eSpec.symm ?_⟩
  change eSpec.inv ≫ (𝔸(ULift.{0} (Fin 1); Sℂ) ↘ Sℂ) = Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[X]))
  dsimp [eSpec]
  rw [Category.assoc, AffineSpace.SpecIso_inv_over]
  change (Scheme.Spec.mapIso eAlg.symm.toRingEquiv.toCommRingCatIso.op).inv ≫ _ = _
  rw [Scheme.Spec.mapIso_inv]
  change Spec.map (CommRingCat.ofHom eAlg.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.C (σ := ULift.{0} (Fin 1)) (R := ℂ))) = _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  change eAlg (MvPolynomial.C (σ := ULift.{0} (Fin 1)) (R := ℂ) c) = Polynomial.C c
  have h0 : MvPolynomial.C (σ := ULift.{0} (Fin 1)) (R := ℂ) c =
      algebraMap ℂ (MvPolynomial (ULift.{0} (Fin 1)) ℂ) c := rfl
  rw [h0, AlgEquiv.commutes]
  rfl

lemma smooth_A1Over : Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[X]))) := by
  obtain ⟨e⟩ := A1Over_iso_affineSpace
  have : Smooth (𝔸(ULift.{0} (Fin 1); Sℂ) ↘ Sℂ) := inferInstance
  have heq : Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[X])) =
      e.hom.left ≫ (𝔸(ULift.{0} (Fin 1); Sℂ) ↘ Sℂ) := (Over.w e.hom).symm
  have : Smooth e.hom.left := inferInstance
  rw [heq]
  infer_instance

private lemma geometricallyIntegral_A1Over :
    GeometricallyIntegral (Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[X]))) := by
  have : Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[X]))) := smooth_A1Over
  have : IsIntegral (Spec (.of ℂ[X])) := inferInstance
  let s : Sℂ ⟶ Spec (.of ℂ[X]) :=
    Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℂ)))
  have hs : s ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[X])) = 𝟙 Sℂ := by
    dsimp [s]
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext c
    simp
  exact TauCeti.AlgebraicGeometry.Smooth.geometricallyIntegral_of_section hs

private lemma isIntegral_prod_A1 (Y : SmoothProjectiveComplexVariety) :
    AlgebraicGeometry.IsIntegral (A1Over ⊗ Y.over).left := by
  have : Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[X]))) := smooth_A1Over
  have : GeometricallyIntegral (Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[X]))) :=
    geometricallyIntegral_A1Over
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[X]))) := inferInstance
  have : UniversallyOpen (Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[X]))) := inferInstance
  have : AlgebraicGeometry.IsIntegral Y.scheme := Y.isIntegral
  have : IsLocallyNoetherian Y.scheme :=
    LocallyOfFiniteType.isLocallyNoetherian Y.structureMap
  exact (inferInstance : AlgebraicGeometry.IsIntegral
    (pullback (Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[X]))) Y.structureMap))

private lemma powEnd_inv_involutive (n : ℤ) (h : n * n = 1) :
    (TauCeti.SplitTorus.powEnd ℂ (ULift (Fin 1)) n).hom.hom ≫
      (TauCeti.SplitTorus.powEnd ℂ (ULift (Fin 1)) n).hom.hom = 𝟙 (T₁).X := by
  have hcomp : TauCeti.SplitTorus.powEnd ℂ (ULift (Fin 1)) n ≫
      TauCeti.SplitTorus.powEnd ℂ (ULift (Fin 1)) n =
      TauCeti.SplitTorus.powEnd ℂ (ULift (Fin 1)) 1 := by
    rw [TauCeti.SplitTorus.powEnd_comp, h]
  have hone : TauCeti.SplitTorus.powEnd ℂ (ULift (Fin 1)) 1 = 𝟙 _ :=
    TauCeti.SplitTorus.powEnd_one
  exact congrArg (fun f => f.hom.hom) (hcomp.trans hone)

private lemma whiskerRight_isOpenImmersion {U V Z : Over Sℂ} (f : U ⟶ V)
    [IsOpenImmersion f.left] : IsOpenImmersion (f ▷ Z).left := by
  let pmap : pullback U.hom Z.hom ⟶ pullback V.hom Z.hom :=
    pullback.map U.hom Z.hom V.hom Z.hom f.left (𝟙 Z.left) (𝟙 Sℂ)
      (by simp) (by simp)
  have : IsOpenImmersion pmap := inferInstance
  have hEq : (f ▷ Z).left = pmap := by
    apply pullback.hom_ext
    · erw [pullback.lift_fst, Category.comp_id]
    · erw [pullback.lift_snd, Category.comp_id]
  rw [hEq]
  infer_instance

private lemma range_whiskerRight_jT (Y : SmoothProjectiveComplexVariety) :
    Set.range (jT ▷ Y.over).left =
      (pullback.fst (A1Over).hom Y.structureMap) ⁻¹' Set.range jT.left := by
  have hpb : IsPullback (jT ▷ Y.over).left (pullback.fst (T₁).X.hom Y.structureMap)
      (pullback.fst (A1Over).hom Y.structureMap) jT.left := by
    refine IsPullback.of_right ?_ ?_ (IsPullback.of_hasPullback (A1Over).hom Y.structureMap).flip
    · have h1 : (jT ▷ Y.over).left ≫ pullback.snd (A1Over).hom Y.structureMap =
          pullback.snd (T₁).X.hom Y.structureMap :=
        congrArg Over.Hom.left (whiskerRight_snd jT Y.over)
      have h2 : jT.left ≫ (A1Over).hom = (T₁).X.hom := Over.w jT
      rw [h1, h2]
      exact (IsPullback.of_hasPullback (T₁).X.hom Y.structureMap).flip
    · exact congrArg Over.Hom.left (whiskerRight_fst jT Y.over)
  let e : ((T₁).X ⊗ Y.over).left ≅
      pullback (pullback.fst (A1Over).hom Y.structureMap) jT.left := hpb.isoPullback
  rw [← show e.hom ≫ pullback.fst (pullback.fst (A1Over).hom Y.structureMap) jT.left =
      (jT ▷ Y.over).left from hpb.isoPullback_hom_fst]
  have : IsOpenImmersion jT.left := isOpenImmersion_jT
  have hsurj : Function.Surjective e.hom :=
    (TopCat.epi_iff_surjective _).mp inferInstance
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, hsurj.range_eq, Set.image_univ]
  exact (AlgebraicGeometry.IsOpenImmersion.range_pullbackFst
    (g := pullback.fst (A1Over).hom Y.structureMap) (f := jT.left)).trans rfl

/-- Glued geometric data for the Seidel variety `E_k(Y)` over `ℙ¹_ℂ`. -/
structure SeidelGluedData (k : ℤ) (Y : SmoothProjectiveComplexVariety)
    [ModObj (T₁).X Y.over] where
  k0 : (T₁).X ⊗ Y.over ⟶ A1Over ⊗ Y.over
  k1 : (T₁).X ⊗ Y.over ⟶ A1Over ⊗ Y.over
  isOpen_k0 : IsOpenImmersion k0.left
  isOpen_k1 : IsOpenImmersion k1.left
  glued : Scheme.{0}
  isGlued : glued = pushout k0.left k1.left
  inl : (A1Over ⊗ Y.over).left ⟶ glued
  inr : (A1Over ⊗ Y.over).left ⟶ glued
  isGlued_inl : inl = pushout.inl k0.left k1.left ≫ eqToHom isGlued.symm
  isGlued_inr : inr = pushout.inr k0.left k1.left ≫ eqToHom isGlued.symm
  isOpen_inl : IsOpenImmersion inl
  isOpen_inr : IsOpenImmersion inr
  isPullback_glue : IsPullback k0.left k1.left inl inr
  range_inl_union_inr : Set.range inl ∪ Set.range inr = Set.univ
  pi : glued ⟶ TauCeti.AlgebraicGeometry.projectiveLine ℂ
  gluedOver : Over Sℂ
  gluedOver_left : gluedOver.left = glued
  pi_over : pi ≫ (TauCeti.AlgebraicGeometry.projectiveLine ℂ ↘ Sℂ) =
    eqToHom gluedOver_left.symm ≫ gluedOver.hom
  k0_fst : k0 ≫ fst A1Over Y.over = fst (T₁).X Y.over ≫ jT
  k1_fst : k1 ≫ fst A1Over Y.over =
    fst (T₁).X Y.over ≫ ((TauCeti.SplitTorus.powEnd ℂ (ULift (Fin 1)) (-1)).hom.hom :
      (T₁).X ⟶ (T₁).X) ≫ jT
  k0_snd : k0 ≫ snd A1Over Y.over = snd (T₁).X Y.over
  k1_snd : k1 ≫ snd A1Over Y.over =
    (((TauCeti.SplitTorus.powEnd ℂ (ULift (Fin 1)) (-k)).hom.hom : (T₁).X ⟶ (T₁).X) ▷ Y.over) ≫
      ModObj.smul (M := (T₁).X) (X := Y.over)
  isIntegral_glued : AlgebraicGeometry.IsIntegral glued
  smooth_glued : Smooth gluedOver.hom
  isProper_pi : IsProper pi
  isProper_glued : IsProper gluedOver.hom
  isPullback_0 : IsPullback (pullback.fst (A1Over).hom Y.structureMap) inl
    (TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι ℂ 0) pi
  isPullback_1 : IsPullback (pullback.fst (A1Over).hom Y.structureMap) inr
    (TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι ℂ 1) pi

private def seidelShear (k : ℤ) (Y : SmoothProjectiveComplexVariety) [ModObj (T₁).X Y.over] :
    (T₁).X ⊗ Y.over ⟶ (T₁).X ⊗ Y.over :=
  let g1 : (T₁).X ⟶ (T₁).X := (TauCeti.SplitTorus.powEnd ℂ (ULift (Fin 1)) (-1)).hom.hom
  let powk : (T₁).X ⟶ (T₁).X := (TauCeti.SplitTorus.powEnd ℂ (ULift (Fin 1)) (-k)).hom.hom
  CartesianMonoidalCategory.lift (fst (T₁).X Y.over ≫ g1)
    ((powk ▷ Y.over) ≫ ModObj.smul (M := (T₁).X) (X := Y.over))

private lemma seidelShear_involutive (k : ℤ) (Y : SmoothProjectiveComplexVariety)
    [ModObj (T₁).X Y.over] :
    seidelShear k Y ≫ seidelShear k Y = 𝟙 ((T₁).X ⊗ Y.over) := by
  let g1 : (T₁).X ⟶ (T₁).X := (TauCeti.SplitTorus.powEnd ℂ (ULift (Fin 1)) (-1)).hom.hom
  let powk : (T₁).X ⟶ (T₁).X := (TauCeti.SplitTorus.powEnd ℂ (ULift (Fin 1)) (-k)).hom.hom
  dsimp [seidelShear]
  apply hom_ext
  · calc (lift (fst (T₁).X Y.over ≫ g1) ((powk ▷ Y.over) ≫ ModObj.smul (M := (T₁).X) (X := Y.over)) ≫
            lift (fst (T₁).X Y.over ≫ g1) ((powk ▷ Y.over) ≫ ModObj.smul (M := (T₁).X) (X := Y.over))) ≫
          fst (T₁).X Y.over
        = lift (fst (T₁).X Y.over ≫ g1) ((powk ▷ Y.over) ≫ ModObj.smul (M := (T₁).X) (X := Y.over)) ≫
            (fst (T₁).X Y.over ≫ g1) := by
          rw [Category.assoc, lift_fst]
      _ = fst (T₁).X Y.over ≫ (g1 ≫ g1) := by
          rw [← Category.assoc, lift_fst, Category.assoc]
      _ = fst (T₁).X Y.over := by
          rw [powEnd_inv_involutive (-1) rfl, Category.comp_id]
      _ = 𝟙 ((T₁).X ⊗ Y.over) ≫ fst (T₁).X Y.over := (Category.id_comp _).symm
  · have h_comm : g1 ≫ powk =
        ((TauCeti.SplitTorus.powEnd ℂ (ULift (Fin 1)) k).hom.hom : (T₁).X ⟶ (T₁).X) := by
      have hc := TauCeti.SplitTorus.powEnd_comp (R := ℂ) (sigma := ULift (Fin 1)) (-1) (-k)
      have hmul : (-1 : ℤ) * (-k) = k := by ring
      rw [hmul] at hc
      exact congrArg (fun f => f.hom.hom) hc
    have h_inv_powk : ((TauCeti.SplitTorus.powEnd ℂ (ULift (Fin 1)) k).hom.hom : (T₁).X ⟶ (T₁).X) =
        ι[(T₁).X] ≫ powk := by
      rw [← h_comm]
      exact congrArg (· ≫ powk) powEnd_neg_one_eq_inv
    have : IsMonHom powk :=
      inferInstanceAs (IsMonHom (TauCeti.SplitTorus.powEnd ℂ (ULift (Fin 1)) (-k)).hom.hom)
    have h_mul_eta : lift (ι[(T₁).X] ≫ powk) powk ≫ μ[(T₁).X] =
        toUnit (T₁).X ≫ η[(T₁).X] :=
      GrpObj.lift_inv_comp_left powk
    have h_whisk : lift (fst (T₁).X Y.over ≫ g1)
          ((powk ▷ Y.over) ≫ ModObj.smul (M := (T₁).X) (X := Y.over)) ≫ (powk ▷ Y.over) =
        lift (fst (T₁).X Y.over ≫ (ι[(T₁).X] ≫ powk))
          ((powk ▷ Y.over) ≫ ModObj.smul (M := (T₁).X) (X := Y.over)) := by
      apply hom_ext
      · rw [Category.assoc, whiskerRight_fst, ← Category.assoc, lift_fst, lift_fst,
          Category.assoc, h_comm, h_inv_powk]
      · rw [Category.assoc, whiskerRight_snd, lift_snd, lift_snd]
    have h_factor : lift (fst (T₁).X Y.over ≫ (ι[(T₁).X] ≫ powk))
          ((powk ▷ Y.over) ≫ ModObj.smul (M := (T₁).X) (X := Y.over)) =
        lift (lift (fst (T₁).X Y.over ≫ (ι[(T₁).X] ≫ powk)) (fst (T₁).X Y.over ≫ powk))
            (snd (T₁).X Y.over) ≫
          (α_ (T₁).X (T₁).X Y.over).hom ≫
          ((T₁).X ◁ ModObj.smul (M := (T₁).X) (X := Y.over)) := by
      apply hom_ext
      · simp
      · have hpw : powk ▷ Y.over = lift (fst (T₁).X Y.over ≫ powk) (snd (T₁).X Y.over) := by
          apply hom_ext <;> simp
        rw [lift_snd, hpw, Category.assoc, Category.assoc]
        simp
    calc (lift (fst (T₁).X Y.over ≫ g1) ((powk ▷ Y.over) ≫ ModObj.smul (M := (T₁).X) (X := Y.over)) ≫
            lift (fst (T₁).X Y.over ≫ g1) ((powk ▷ Y.over) ≫ ModObj.smul (M := (T₁).X) (X := Y.over))) ≫
          snd (T₁).X Y.over
        = lift (fst (T₁).X Y.over ≫ g1) ((powk ▷ Y.over) ≫ ModObj.smul (M := (T₁).X) (X := Y.over)) ≫
            ((powk ▷ Y.over) ≫ ModObj.smul (M := (T₁).X) (X := Y.over)) := by
          rw [Category.assoc, lift_snd]
      _ = (lift (fst (T₁).X Y.over ≫ g1) ((powk ▷ Y.over) ≫ ModObj.smul (M := (T₁).X) (X := Y.over)) ≫
            (powk ▷ Y.over)) ≫ ModObj.smul (M := (T₁).X) (X := Y.over) := (Category.assoc _ _ _).symm
      _ = lift (fst (T₁).X Y.over ≫ (ι[(T₁).X] ≫ powk))
            ((powk ▷ Y.over) ≫ ModObj.smul (M := (T₁).X) (X := Y.over)) ≫
            ModObj.smul (M := (T₁).X) (X := Y.over) := by rw [h_whisk]
      _ = (lift (lift (fst (T₁).X Y.over ≫ (ι[(T₁).X] ≫ powk)) (fst (T₁).X Y.over ≫ powk))
              (snd (T₁).X Y.over) ≫
            (α_ (T₁).X (T₁).X Y.over).hom ≫
            ((T₁).X ◁ ModObj.smul (M := (T₁).X) (X := Y.over))) ≫
            ModObj.smul (M := (T₁).X) (X := Y.over) := by
          rw [h_factor]
      _ = lift (lift (fst (T₁).X Y.over ≫ (ι[(T₁).X] ≫ powk)) (fst (T₁).X Y.over ≫ powk))
            (snd (T₁).X Y.over) ≫
          (μ[(T₁).X] ▷ Y.over) ≫ ModObj.smul (M := (T₁).X) (X := Y.over) := by
          rw [Category.assoc, Category.assoc, ← ModObj.mul_smul_self]
      _ = lift (fst (T₁).X Y.over ≫ (lift (ι[(T₁).X] ≫ powk) powk ≫ μ[(T₁).X]))
            (snd (T₁).X Y.over) ≫
          ModObj.smul (M := (T₁).X) (X := Y.over) := by
          have hcomp : lift (fst (T₁).X Y.over ≫ (ι[(T₁).X] ≫ powk)) (fst (T₁).X Y.over ≫ powk) =
              fst (T₁).X Y.over ≫ lift (ι[(T₁).X] ≫ powk) powk := by
            apply hom_ext
            · rw [lift_fst, Category.assoc, lift_fst]
            · rw [lift_snd, Category.assoc, lift_snd]
          rw [← Category.assoc]
          congr 1
          apply hom_ext
          · rw [Category.assoc, whiskerRight_fst, ← Category.assoc, lift_fst, lift_fst,
              hcomp, Category.assoc]
          · rw [Category.assoc, whiskerRight_snd, lift_snd, lift_snd]
      _ = lift (fst (T₁).X Y.over ≫ (toUnit (T₁).X ≫ η[(T₁).X]))
            (snd (T₁).X Y.over) ≫
          ModObj.smul (M := (T₁).X) (X := Y.over) := by
          rw [h_mul_eta]
      _ = (snd (T₁).X Y.over ≫ ((λ_ Y.over).inv ≫ (η[(T₁).X] ▷ Y.over))) ≫
            ModObj.smul (M := (T₁).X) (X := Y.over) := by
          congr 1
          apply hom_ext
          · simp only [Category.assoc, whiskerRight_fst, lift_fst]
            have htu : fst (T₁).X Y.over ≫ toUnit (T₁).X =
                snd (T₁).X Y.over ≫ (λ_ Y.over).inv ≫ (fst (𝟙_ (Over Sℂ)) Y.over) := by
              have hc : fst (T₁).X Y.over ≫ toUnit (T₁).X = toUnit ((T₁).X ⊗ Y.over) :=
                SemiCartesianMonoidalCategory.toUnit_unique _ _
              have hc2 : snd (T₁).X Y.over ≫ (λ_ Y.over).inv ≫ fst (𝟙_ (Over Sℂ)) Y.over =
                  toUnit ((T₁).X ⊗ Y.over) :=
                SemiCartesianMonoidalCategory.toUnit_unique _ _
              exact hc.trans hc2.symm
            rw [← Category.assoc (fst _ _), ← Category.assoc, htu]
            simp only [Category.assoc]
          · simp
      _ = snd (T₁).X Y.over ≫ (𝟙 Y.over) := by
          rw [Category.assoc, Category.assoc, ModObj.one_smul_self, Iso.inv_hom_id]
      _ = 𝟙 ((T₁).X ⊗ Y.over) ≫ snd (T₁).X Y.over := by simp

private lemma isPullback_of_isOpenImmersion_of_preimage_eq
    {U V X Y : Scheme.{0}} (g : U ⟶ V) (iU : U ⟶ X) (iV : V ⟶ Y) (f : X ⟶ Y)
    [IsOpenImmersion iU] [IsOpenImmersion iV]
    (H : iU ≫ f = g ≫ iV)
    (H' : Set.range iU = f ⁻¹' Set.range iV) :
    IsPullback g iU iV f := by
  refine AlgebraicGeometry.IsOpenImmersion.isPullback g iU iV f H ?_
  ext x
  exact (Set.ext_iff.mp H' x).symm

/-- Construct the glued Seidel scheme `E_k(Y)` over `ℙ¹_ℂ` along with its chart pullbacks,
integrality, smoothness, and properness. -/
def seidelGlued (k : ℤ) (Y : SmoothProjectiveComplexVariety) [ModObj (T₁).X Y.over] :
    SeidelGluedData k Y := by
  let k0 : (T₁).X ⊗ Y.over ⟶ A1Over ⊗ Y.over := jT ▷ Y.over
  let k1 : (T₁).X ⊗ Y.over ⟶ A1Over ⊗ Y.over := seidelShear k Y ≫ (jT ▷ Y.over)
  haveI : IsOpenImmersion jT.left := isOpenImmersion_jT
  haveI hk0Open : IsOpenImmersion k0.left := whiskerRight_isOpenImmersion jT
  have hShearIso : IsIso (seidelShear k Y) :=
    ⟨seidelShear k Y, seidelShear_involutive k Y, seidelShear_involutive k Y⟩
  haveI hShearLeftIso : IsIso (seidelShear k Y).left :=
    (Over.forget Sℂ).map_isIso (seidelShear k Y)
  haveI hk1Open : IsOpenImmersion k1.left := by
    change IsOpenImmersion ((seidelShear k Y).left ≫ (jT ▷ Y.over).left)
    infer_instance
  let E : Scheme.{0} := pushout k0.left k1.left
  let inl : (A1Over ⊗ Y.over).left ⟶ E := pushout.inl k0.left k1.left
  let inr : (A1Over ⊗ Y.over).left ⟶ E := pushout.inr k0.left k1.left
  haveI hinlOpen : IsOpenImmersion inl := inferInstance
  haveI hinrOpen : IsOpenImmersion inr := inferInstance
  have hpbGlue : IsPullback k0.left k1.left inl inr :=
    AlgebraicGeometry.Scheme.isPullback_pushout_of_isOpenImmersion k0.left k1.left
  let 𝒰 := AlgebraicGeometry.Scheme.pushoutOpenCover k0.left k1.left
  have hk0_over : k0.left ≫ (A1Over ⊗ Y.over).hom = ((T₁).X ⊗ Y.over).hom := Over.w k0
  have hk1_over : k1.left ≫ (A1Over ⊗ Y.over).hom = ((T₁).X ⊗ Y.over).hom := Over.w k1
  let pE : E ⟶ Sℂ := pushout.desc (A1Over ⊗ Y.over).hom (A1Over ⊗ Y.over).hom
    (by rw [hk0_over, hk1_over])
  let EOver : Over Sℂ := Over.mk pE
  let chart0 : (A1Over ⊗ Y.over).left ⟶ TauCeti.AlgebraicGeometry.projectiveLine ℂ :=
    pullback.fst (A1Over).hom Y.structureMap ≫
      TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι ℂ 0
  let chart1 : (A1Over ⊗ Y.over).left ⟶ TauCeti.AlgebraicGeometry.projectiveLine ℂ :=
    pullback.fst (A1Over).hom Y.structureMap ≫
      TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι ℂ 1
  have hk0_fst : k0 ≫ fst A1Over Y.over = fst (T₁).X Y.over ≫ jT :=
    whiskerRight_fst jT Y.over
  have hk1_fst : k1 ≫ fst A1Over Y.over =
      fst (T₁).X Y.over ≫ ((TauCeti.SplitTorus.powEnd ℂ (ULift (Fin 1)) (-1)).hom.hom :
        (T₁).X ⟶ (T₁).X) ≫ jT := by
    dsimp only [k1, seidelShear]
    rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, Category.assoc]
  have hk0_fst_left : k0.left ≫ pullback.fst (A1Over).hom Y.structureMap =
      pullback.fst (T₁).X.hom Y.structureMap ≫ jT.left :=
    congrArg Over.Hom.left hk0_fst
  have hk1_fst_left : k1.left ≫ pullback.fst (A1Over).hom Y.structureMap =
      pullback.fst (T₁).X.hom Y.structureMap ≫
        (TauCeti.SplitTorus.powEnd ℂ (ULift (Fin 1)) (-1)).hom.hom.left ≫ jT.left :=
    congrArg Over.Hom.left hk1_fst
  have hcompat : k0.left ≫ chart0 = k1.left ≫ chart1 := by
    dsimp only [chart0, chart1]
    rw [reassoc_of% hk0_fst_left, reassoc_of% hk1_fst_left, jT_comp_chart0_eq_inv_chart1]
  let pi : E ⟶ TauCeti.AlgebraicGeometry.projectiveLine ℂ :=
    pushout.desc chart0 chart1 hcompat
  have hpi_over : pi ≫ (TauCeti.AlgebraicGeometry.projectiveLine ℂ ↘ Sℂ) = pE := by
    apply pushout.hom_ext
    · rw [pushout.inl_desc_assoc, pushout.inl_desc]
      dsimp only [chart0]
      rw [Category.assoc, TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι_over]
      exact (Over.w (fst A1Over Y.over)).symm
    · rw [pushout.inr_desc_assoc, pushout.inr_desc]
      dsimp only [chart1]
      rw [Category.assoc, TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι_over]
      exact (Over.w (fst A1Over Y.over)).symm
  have hIntA1Y : AlgebraicGeometry.IsIntegral (A1Over ⊗ Y.over).left := isIntegral_prod_A1 Y
  have hNonemptyT1Y : Nonempty ((T₁).X ⊗ Y.over).left :=
    Nonempty.map ((λ_ Y.over).inv ≫ (η[(T₁).X] ▷ Y.over)).left Y.isIntegral.nonempty
  have hRange_k0 : Set.range k0.left =
      (pullback.fst (A1Over).hom Y.structureMap) ⁻¹' Set.range jT.left :=
    range_whiskerRight_jT Y
  have hRange_k1 : Set.range k1.left =
      (pullback.fst (A1Over).hom Y.structureMap) ⁻¹' Set.range jT.left := by
    dsimp only [k1]
    rw [Over.comp_left]
    have hsurj : Function.Surjective (seidelShear k Y).left :=
      (TopCat.epi_iff_surjective _).mp inferInstance
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, hsurj.range_eq, Set.image_univ]
    exact range_whiskerRight_jT Y
  have hpre0 : Set.range inl =
      pi ⁻¹' Set.range (TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι ℂ 0) := by
    ext e
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨pullback.fst (A1Over).hom Y.structureMap x, ?_⟩
      exact (congrArg (fun f : (A1Over ⊗ Y.over).left ⟶ _ => f x)
        (pushout.inl_desc chart0 chart1 hcompat)).symm
    · intro he
      rcases (Set.ext_iff.mp (AlgebraicGeometry.Scheme.range_pushout_inl_union_range_pushout_inr
        k0.left k1.left) e).mpr trivial with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · exact ⟨x, rfl⟩
      · have hmem : TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι ℂ 1
            (pullback.fst (A1Over).hom Y.structureMap x) ∈
            Set.range (TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι ℂ 0) := by
          have h1 : pi (inr x) = TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι ℂ 1
              (pullback.fst (A1Over).hom Y.structureMap x) :=
            congrArg (fun f : (A1Over ⊗ Y.over).left ⟶ _ => f x)
              (pushout.inr_desc chart0 chart1 hcompat)
          rw [Set.mem_preimage, h1] at he
          exact he
        have hX : Polynomial.X ∉ (pullback.fst (A1Over).hom Y.structureMap x).asIdeal :=
          (TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι_mem_range_iff ℂ 1 _).mp hmem
        have hInJ : pullback.fst (A1Over).hom Y.structureMap x ∈ Set.range jT.left := by
          rw [range_jT_left]
          exact hX
        have hInK1 : x ∈ Set.range k1.left := by
          rw [hRange_k1]
          exact hInJ
        rcases hInK1 with ⟨z, rfl⟩
        exact ⟨k0.left z, congrArg (fun f : ((T₁).X ⊗ Y.over).left ⟶ E => f z)
          pushout.condition⟩
  have hpre1 : Set.range inr =
      pi ⁻¹' Set.range (TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι ℂ 1) := by
    ext e
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨pullback.fst (A1Over).hom Y.structureMap x, ?_⟩
      exact (congrArg (fun f : (A1Over ⊗ Y.over).left ⟶ _ => f x)
        (pushout.inr_desc chart0 chart1 hcompat)).symm
    · intro he
      rcases (Set.ext_iff.mp (AlgebraicGeometry.Scheme.range_pushout_inl_union_range_pushout_inr
        k0.left k1.left) e).mpr trivial with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · have hmem : TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι ℂ 0
            (pullback.fst (A1Over).hom Y.structureMap x) ∈
            Set.range (TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι ℂ 1) := by
          have h0 : pi (inl x) = TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι ℂ 0
              (pullback.fst (A1Over).hom Y.structureMap x) :=
            congrArg (fun f : (A1Over ⊗ Y.over).left ⟶ _ => f x)
              (pushout.inl_desc chart0 chart1 hcompat)
          rw [Set.mem_preimage, h0] at he
          exact he
        have hX : Polynomial.X ∉ (pullback.fst (A1Over).hom Y.structureMap x).asIdeal :=
          (TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι_mem_range_iff ℂ 0 _).mp hmem
        have hInJ : pullback.fst (A1Over).hom Y.structureMap x ∈ Set.range jT.left := by
          rw [range_jT_left]
          exact hX
        have hInK0 : x ∈ Set.range k0.left := by
          rw [hRange_k0]
          exact hInJ
        rcases hInK0 with ⟨z, rfl⟩
        exact ⟨k1.left z, congrArg (fun f : ((T₁).X ⊗ Y.over).left ⟶ E => f z)
          pushout.condition.symm⟩
      · exact ⟨x, rfl⟩
  have hpb0 : IsPullback (pullback.fst (A1Over).hom Y.structureMap) inl
      (TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι ℂ 0) pi :=
    isPullback_of_isOpenImmersion_of_preimage_eq _ inl _ pi
      (pushout.inl_desc chart0 chart1 hcompat) hpre0
  have hpb1 : IsPullback (pullback.fst (A1Over).hom Y.structureMap) inr
      (TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι ℂ 1) pi :=
    isPullback_of_isOpenImmersion_of_preimage_eq _ inr _ pi
      (pushout.inr_desc chart0 chart1 hcompat) hpre1
  have hProperY : IsProper Y.structureMap := have := Y.projective; inferInstance
  have hProperFst : IsProper (pullback.fst (A1Over).hom Y.structureMap) := inferInstance
  have hProperPi : IsProper pi := by
    apply IsZariskiLocalAtTarget.of_openCover
      (TauCeti.AlgebraicGeometry.projectiveLine.polynomialCover ℂ)
    intro i
    change IsProper (pullback.snd pi ((TauCeti.AlgebraicGeometry.projectiveLine.polynomialCover ℂ).f i))
    have hi : ∃ j : Fin 2,
        (TauCeti.AlgebraicGeometry.projectiveLine.polynomialCover ℂ).f i =
          TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι ℂ j := by
      refine ⟨i, TauCeti.AlgebraicGeometry.projectiveLine.polynomialCover_f ℂ i⟩
    rcases hi with ⟨j, hj⟩
    rw [hj]
    fin_cases j
    · change IsProper (pullback.snd pi (TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι ℂ 0))
      let e0 : (A1Over ⊗ Y.over).left ≅
          pullback pi (TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι ℂ 0) :=
        (hpb0.flip).isoPullback
      have he0 : pullback.snd pi
            (TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι ℂ 0) =
          e0.inv ≫ pullback.fst (A1Over).hom Y.structureMap := by
        rw [Iso.eq_inv_comp]
        exact (hpb0.flip).isoPullback_hom_snd
      rw [he0]
      have : IsProper e0.inv := inferInstance
      have : IsProper (pullback.fst (A1Over).hom Y.structureMap) := hProperFst
      infer_instance
    · change IsProper (pullback.snd pi (TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι ℂ 1))
      let e1 : (A1Over ⊗ Y.over).left ≅
          pullback pi (TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι ℂ 1) :=
        (hpb1.flip).isoPullback
      have he1 : pullback.snd pi
            (TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι ℂ 1) =
          e1.inv ≫ pullback.fst (A1Over).hom Y.structureMap := by
        rw [Iso.eq_inv_comp]
        exact (hpb1.flip).isoPullback_hom_snd
      rw [he1]
      have : IsProper e1.inv := inferInstance
      have : IsProper (pullback.fst (A1Over).hom Y.structureMap) := hProperFst
      infer_instance
  exact {
    k0 := k0
    k1 := k1
    isOpen_k0 := hk0Open
    isOpen_k1 := hk1Open
    glued := E
    isGlued := rfl
    inl := inl
    inr := inr
    isGlued_inl := rfl
    isGlued_inr := rfl
    isOpen_inl := hinlOpen
    isOpen_inr := hinrOpen
    isPullback_glue := hpbGlue
    range_inl_union_inr := AlgebraicGeometry.Scheme.range_pushout_inl_union_range_pushout_inr
      k0.left k1.left
    pi := pi
    gluedOver := EOver
    gluedOver_left := rfl
    pi_over := by
      rw [hpi_over, eqToHom_refl, Category.id_comp]
      rfl
    k0_fst := hk0_fst
    k1_fst := hk1_fst
    k0_snd := by dsimp only [k0]; rw [whiskerRight_snd]
    k1_snd := by dsimp only [k1, seidelShear]; rw [Category.assoc, whiskerRight_snd, lift_snd]
    isIntegral_glued := @AlgebraicGeometry.Scheme.isIntegral_pushout _ _ _
      k0.left k1.left hk0Open hk1Open hIntA1Y hIntA1Y hNonemptyT1Y
    smooth_glued := by
      have : Smooth (A1Over ⊗ Y.over).hom := by
        have h1 : (A1Over ⊗ Y.over).hom =
            pullback.fst (A1Over).hom Y.structureMap ≫ (A1Over).hom :=
          (Over.w (fst A1Over Y.over)).symm
        have : Smooth (A1Over).hom := smooth_A1Over
        have : Smooth Y.structureMap := Y.smooth
        have : Smooth (pullback.fst (A1Over).hom Y.structureMap) := inferInstance
        rw [h1]
        infer_instance
      have : IsZariskiLocalAtSource (@Smooth.{0}) :=
        HasRingHomProperty.instIsZariskiLocalAtSource
      refine IsZariskiLocalAtSource.of_openCover 𝒰 (fun b => ?_)
      cases b
      · change Smooth (inl ≫ pE)
        rw [pushout.inl_desc]
        infer_instance
      · change Smooth (inr ≫ pE)
        rw [pushout.inr_desc]
        infer_instance
    isProper_pi := hProperPi
    isProper_glued := by
      have hcomp : EOver.hom = pi ≫ (TauCeti.AlgebraicGeometry.projectiveLine ℂ ↘ Sℂ) :=
        hpi_over.symm
      rw [hcomp]
      have : IsProper pi := hProperPi
      have : IsProper (TauCeti.AlgebraicGeometry.projectiveLine ℂ ↘ Sℂ) := inferInstance
      infer_instance
    isPullback_0 := hpb0
    isPullback_1 := hpb1 }

end HodgeAtoms.SeidelVarietyHelpers
