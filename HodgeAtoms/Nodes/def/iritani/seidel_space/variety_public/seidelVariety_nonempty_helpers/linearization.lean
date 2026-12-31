module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import HodgeAtoms.Nodes.«def».geometry.ample_invertible_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.projective_to_grothendieck_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.projective_has_ample_invertible_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.invertible_sheaf_stacks_is_invertible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
import Mathlib.AlgebraicGeometry.AffineSpace
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected
import Other.AlgebraicGeometry.Smooth.RegularLocal
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleCompare
import StacksFrontier.AlgebraicGeometry.Morphisms.GlobalSectionsTensorQcqs
import StacksFrontier.AlgebraicGeometry.Morphisms.PseudoCoherentFrom
import Oka.AlgebraicGeometry.Modules.Coherent
import StacksFrontier.AlgebraicGeometry.PicardGroup.RationalEquivalenceNormalVariety
import StacksFrontier.AlgebraicGeometry.ProperSectionsGeom.ReducedConnected
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Boundedness.RegularLocalRingRational
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.Reduced
import TauCeti.Algebra.Group.UniqueProds.TorsionFree
import TauCeti.Algebra.MonoidAlgebra.Units
import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec
import TauCeti.AlgebraicGeometry.Geometrically.Connected
import TauCeti.AlgebraicGeometry.LineBundle.Endomorphisms
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open scoped MonObj AlgebraicGeometry TensorProduct

namespace HodgeAtoms.SeidelVarietyHelpers

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

private lemma charUnit_val_inv :
    MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (1 : ℤ)))
        (1 : ℂ) *
      MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (-1 : ℤ)))
        (1 : ℂ) = 1 := by
  rw [MonoidAlgebra.single_mul_single, ← ofAdd_add, ← Finsupp.single_add, add_neg_cancel,
    Finsupp.single_zero, ofAdd_zero, mul_one]
  rfl

private lemma charUnit_inv_val :
    MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (-1 : ℤ)))
        (1 : ℂ) *
      MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (1 : ℤ)))
        (1 : ℂ) = 1 := by
  rw [MonoidAlgebra.single_mul_single, ← ofAdd_add, ← Finsupp.single_add, neg_add_cancel,
    Finsupp.single_zero, ofAdd_zero, mul_one]
  rfl

private def charUnit : (MonoidAlgebra ℂ (Multiplicative (ULift.{0} (Fin 1) →₀ ℤ)))ˣ :=
  { val := MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single ⟨0⟩ 1)) 1
    inv := MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single ⟨0⟩ (-1))) 1
    val_inv := charUnit_val_inv
    inv_val := charUnit_inv_val }

private lemma charUnit_zpow_val (n : ℤ) :
    ((charUnit ^ n : (MonoidAlgebra ℂ (Multiplicative (ULift.{0} (Fin 1) →₀ ℤ)))ˣ).val) =
      MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) n)) 1 := by
  induction n using Int.induction_on with
  | zero =>
    simp [MonoidAlgebra.one_def]
  | succ k ih =>
    rw [zpow_add, zpow_one, Units.val_mul, ih]
    change _ * charUnit.val = _
    rw [show charUnit.val = MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single ⟨0⟩ 1)) 1
        from rfl, MonoidAlgebra.single_mul_single, ← ofAdd_add, ← Finsupp.single_add, mul_one]
  | pred k ih =>
    rw [Int.sub_eq_add_neg, zpow_add, zpow_neg_one, Units.val_mul,
      show ((charUnit⁻¹ : (MonoidAlgebra ℂ (Multiplicative (ULift.{0} (Fin 1) →₀ ℤ)))ˣ).val) =
        charUnit.inv from rfl, ih]
    change _ * charUnit.inv = _
    rw [show charUnit.inv = MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single ⟨0⟩ (-1))) 1
        from rfl, MonoidAlgebra.single_mul_single, ← ofAdd_add, ← Finsupp.single_add, mul_one]

private lemma base_self_over : (Sℂ ↘ Sℂ) = 𝟙 Sℂ := by
  change Spec.map (𝟙 _) = 𝟙 _
  exact Spec.map_id _

private noncomputable def polyX0 : MvPolynomial (ULift.{0} (Fin 1)) ℂ := MvPolynomial.X ⟨0⟩

private noncomputable def awayCharUnit :
    (Localization.Away polyX0)ˣ :=
  (IsLocalization.Away.algebraMap_isUnit
    (S := Localization.Away polyX0) polyX0).unit

private lemma awayCharUnit_val :
    awayCharUnit.val = algebraMap (MvPolynomial (ULift.{0} (Fin 1)) ℂ)
      (Localization.Away polyX0) polyX0 :=
  IsUnit.unit_spec (IsLocalization.Away.algebraMap_isUnit
    (S := Localization.Away polyX0) polyX0)

private noncomputable def laurentToAway :
    MonoidAlgebra ℂ (Multiplicative (ULift.{0} (Fin 1) →₀ ℤ)) →ₐ[ℂ]
      Localization.Away polyX0 :=
  let fChar : Multiplicative (ULift.{0} (Fin 1) →₀ ℤ) →* Localization.Away polyX0 :=
    { toFun := fun m =>
        (awayCharUnit ^ (Multiplicative.toAdd m ⟨0⟩) : (Localization.Away polyX0)ˣ).val
      map_one' := by simp
      map_mul' := fun a b => by
        simp only [toAdd_mul, Finsupp.add_apply, zpow_add, Units.val_mul] }
  MonoidAlgebra.lift ℂ (Localization.Away polyX0) (Multiplicative (ULift.{0} (Fin 1) →₀ ℤ)) fChar

private lemma laurentToAway_single (m : Multiplicative (ULift.{0} (Fin 1) →₀ ℤ)) :
    laurentToAway (MonoidAlgebra.single m (1 : ℂ)) =
      (awayCharUnit ^ (Multiplicative.toAdd m ⟨0⟩) : (Localization.Away polyX0)ˣ).val := by
  dsimp [laurentToAway]
  rw [MonoidAlgebra.lift_single, one_smul]
  rfl

private noncomputable def polyToLaurent :
    MvPolynomial (ULift.{0} (Fin 1)) ℂ →ₐ[ℂ]
      MonoidAlgebra ℂ (Multiplicative (ULift.{0} (Fin 1) →₀ ℤ)) :=
  MvPolynomial.aeval (fun _ => charUnit.val)

private lemma polyToLaurent_X :
    polyToLaurent polyX0 = charUnit.val :=
  MvPolynomial.aeval_X _ _

private lemma isUnit_polyToLaurent_X :
    IsUnit (polyToLaurent polyX0) := by
  rw [polyToLaurent_X]
  exact charUnit.isUnit

private noncomputable def awayToLaurent :
    Localization.Away polyX0 →ₐ[ℂ]
      MonoidAlgebra ℂ (Multiplicative (ULift.{0} (Fin 1) →₀ ℤ)) :=
  { IsLocalization.Away.lift polyX0 isUnit_polyToLaurent_X with
    commutes' := fun c => by
      change IsLocalization.Away.lift polyX0 isUnit_polyToLaurent_X
        (algebraMap (MvPolynomial (ULift.{0} (Fin 1)) ℂ) _ (algebraMap ℂ _ c)) = algebraMap ℂ _ c
      rw [IsLocalization.Away.lift_eq]
      exact polyToLaurent.commutes c }

private lemma awayToLaurent_algebraMap (x : MvPolynomial (ULift.{0} (Fin 1)) ℂ) :
    awayToLaurent (algebraMap _ _ x) = polyToLaurent x :=
  IsLocalization.Away.lift_eq polyX0 isUnit_polyToLaurent_X x

private def laurentAlgEquivAway :
    MonoidAlgebra ℂ (Multiplicative (ULift.{0} (Fin 1) →₀ ℤ)) ≃ₐ[ℂ]
      Localization.Away polyX0 := by
  refine AlgEquiv.ofAlgHom laurentToAway awayToLaurent ?_ ?_
  · apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers polyX0)
    apply MvPolynomial.ringHom_ext
    · intro c
      change laurentToAway (awayToLaurent (algebraMap _ _ (MvPolynomial.C c))) = _
      rw [← MvPolynomial.algebraMap_eq]
      change laurentToAway (awayToLaurent (algebraMap ℂ (Localization.Away polyX0) c)) =
        algebraMap ℂ (Localization.Away polyX0) c
      rw [awayToLaurent.commutes c, laurentToAway.commutes c]
    · intro i
      obtain ⟨i0⟩ := i
      fin_cases i0
      change laurentToAway (awayToLaurent (algebraMap _ _ polyX0)) = algebraMap _ _ polyX0
      rw [awayToLaurent_algebraMap, polyToLaurent_X]
      change laurentToAway (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single ⟨0⟩ 1)) 1) = _
      rw [laurentToAway_single, toAdd_ofAdd, Finsupp.single_eq_same, zpow_one, awayCharUnit_val]
  · apply AlgHom.ext
    intro x
    induction x using MonoidAlgebra.induction_on with
    | of m =>
      have hm : m = Multiplicative.ofAdd (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1))
          (Multiplicative.toAdd m ⟨0⟩)) := by
        apply Multiplicative.toAdd.injective
        apply Finsupp.ext
        intro ⟨i⟩
        fin_cases i
        simp
      change awayToLaurent (laurentToAway (MonoidAlgebra.of ℂ _ m)) = MonoidAlgebra.of ℂ _ m
      rw [MonoidAlgebra.of_apply, laurentToAway_single]
      have hu : Units.map awayToLaurent.toMonoidHom awayCharUnit = charUnit := by
        apply Units.ext
        rw [Units.coe_map]
        change awayToLaurent awayCharUnit.val = charUnit.val
        rw [awayCharUnit_val, awayToLaurent_algebraMap, polyToLaurent_X]
      change (Units.map awayToLaurent.toMonoidHom
        (awayCharUnit ^ (Multiplicative.toAdd m ⟨0⟩))).val = _
      rw [map_zpow, hu, charUnit_zpow_val, ← hm]
    | add a b iha ihb =>
      change awayToLaurent (laurentToAway (a + b)) = a + b
      rw [map_add, map_add]
      exact congrArg₂ (· + ·) iha ihb
    | smul c a ih =>
      change awayToLaurent (laurentToAway (c • a)) = c • a
      rw [map_smul, map_smul]
      exact congrArg (c • ·) ih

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

private noncomputable def torusOpenAffineU :
    (𝔸(ULift.{0} (Fin 1); Sℂ)).Opens :=
  (𝔸(ULift.{0} (Fin 1); Sℂ)).basicOpen (AffineSpace.coord Sℂ (⟨0⟩ : ULift.{0} (Fin 1)))

private def torusOverIsoOpenAffine :
    (T₁).X ≅ Over.mk (Stacks.PicardGroup.openAffineSpaceOver ℂ torusOpenAffineU) := by
  let x₀ : MvPolynomial (ULift.{0} (Fin 1)) ℂ := polyX0
  let Rpoly : CommRingCat.{0} := CommRingCat.of (MvPolynomial (ULift.{0} (Fin 1)) ℂ)
  let x₀R : Rpoly := x₀
  let V : (Spec Rpoly).Opens := PrimeSpectrum.basicOpen x₀R
  have hVeq : V = (Spec Rpoly).basicOpen ((Scheme.ΓSpecIso Rpoly).inv x₀R) :=
    (AlgebraicGeometry.basicOpen_eq_of_affine (R := Rpoly) x₀R).symm
  have hU : (AffineSpace.SpecIso (ULift.{0} (Fin 1)) (.of ℂ)).inv ⁻¹ᵁ torusOpenAffineU = V := by
    rw [torusOpenAffineU, Scheme.Hom.preimage_basicOpen]
    change (Spec Rpoly).basicOpen ((AffineSpace.SpecIso (ULift.{0} (Fin 1)) (.of ℂ)).inv.appTop
      (AffineSpace.coord Sℂ ⟨0⟩)) = V
    rw [AffineSpace.SpecIso_inv_appTop_coord]
    exact hVeq.symm
  let e0 : (T₁).X.left ≅ Spec (.of (MonoidAlgebra ℂ (Multiplicative (ULift.{0} (Fin 1) →₀ ℤ)))) :=
    eqToIso (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ _)
  let e1 : Spec (.of (MonoidAlgebra ℂ (Multiplicative (ULift.{0} (Fin 1) →₀ ℤ)))) ≅
      Spec (.of (Localization.Away polyX0)) :=
    Scheme.Spec.mapIso laurentAlgEquivAway.symm.toRingEquiv.toCommRingCatIso.op
  let e2 : Spec (.of (Localization.Away polyX0)) ≅ V.toScheme :=
    (AlgebraicGeometry.basicOpenIsoSpecAway (R := Rpoly) x₀R).symm
  let e3 : V.toScheme ≅ torusOpenAffineU.toScheme :=
    ((Spec Rpoly).isoOfEq hU).symm ≪≫
      (AffineSpace.SpecIso (ULift.{0} (Fin 1)) (.of ℂ)).inv.preimageIso torusOpenAffineU
  let eLeft : (T₁).X.left ≅ torusOpenAffineU.toScheme := e0 ≪≫ e1 ≪≫ e2 ≪≫ e3
  refine Over.isoMk eLeft ?_
  dsimp [eLeft]
  rw [splitTorus_hom_eq]
  simp only [Category.assoc]
  congr 1
  dsimp [e1, e2, e3, Stacks.PicardGroup.openAffineSpaceOver]
  simp only [Category.assoc]
  have hι : ((AffineSpace.SpecIso (ULift.{0} (Fin 1)) (.of ℂ)).inv.preimageIso
      torusOpenAffineU).hom ≫ torusOpenAffineU.ι =
      ((AffineSpace.SpecIso (ULift.{0} (Fin 1)) (.of ℂ)).inv ⁻¹ᵁ torusOpenAffineU).ι ≫
        (AffineSpace.SpecIso (ULift.{0} (Fin 1)) (.of ℂ)).inv :=
    Scheme.Hom.preimageIso_hom_ι _ _
  rw [reassoc_of% hι, AffineSpace.SpecIso_inv_over]
  have hisoEq : ((Spec Rpoly).isoOfEq hU).inv ≫
      ((AffineSpace.SpecIso (ULift.{0} (Fin 1)) (.of ℂ)).inv ⁻¹ᵁ torusOpenAffineU).ι = V.ι :=
    Scheme.isoOfEq_inv_ι _ hU
  rw [reassoc_of% hisoEq]
  have haway : (AlgebraicGeometry.basicOpenIsoSpecAway (R := Rpoly) x₀R).inv ≫ V.ι =
      Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (ULift.{0} (Fin 1)) ℂ)
        (Localization.Away polyX0))) := by
    rw [Iso.inv_comp_eq]
    exact (AlgebraicGeometry.basicOpenIsoSpecAway_hom_SpecMap (R := Rpoly) x₀R).symm
  rw [reassoc_of% haway, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  refine RingHom.ext fun c => ?_
  dsimp [e1]
  change laurentAlgEquivAway.symm (algebraMap (MvPolynomial (ULift.{0} (Fin 1)) ℂ)
    (Localization.Away polyX0) (MvPolynomial.C c)) = algebraMap ℂ _ c
  rw [← MvPolynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply ℂ (MvPolynomial (ULift.{0} (Fin 1)) ℂ)
      (Localization.Away polyX0), AlgEquiv.commutes]

private def overTensorIsoPullback (A B : Over Sℂ) :
    (A ⊗ B) ≅ Over.mk (Limits.pullback.fst A.hom B.hom ≫ A.hom) where
  hom := Over.homMk (Limits.pullback.lift (fst A B).left (snd A B).left
    ((fst A B).w.trans (snd A B).w.symm)) (by simp)
  inv := CartesianMonoidalCategory.lift
    (Over.homMk (Limits.pullback.fst A.hom B.hom) rfl :
      Over.mk (Limits.pullback.fst A.hom B.hom ≫ A.hom) ⟶ A)
    (Over.homMk (Limits.pullback.snd A.hom B.hom) Limits.pullback.condition.symm :
      Over.mk (Limits.pullback.fst A.hom B.hom ≫ A.hom) ⟶ B)
  hom_inv_id := by
    apply hom_ext
    · apply Over.OverMorphism.ext
      simp only [Category.assoc, lift_fst, Category.id_comp, Over.comp_left, Over.homMk_left]
      exact Limits.pullback.lift_fst _ _ _
    · apply Over.OverMorphism.ext
      simp only [Category.assoc, lift_snd, Category.id_comp, Over.comp_left, Over.homMk_left]
      exact Limits.pullback.lift_snd _ _ _
  inv_hom_id := by
    apply Over.OverMorphism.ext
    apply Limits.pullback.hom_ext
    · simp only [Category.assoc, Over.comp_left, Over.homMk_left, Limits.pullback.lift_fst,
        Over.id_left, Category.id_comp]
      change (CartesianMonoidalCategory.lift _ _ ≫ fst A B).left = _
      rw [lift_fst]
      rfl
    · simp only [Category.assoc, Over.comp_left, Over.homMk_left, Limits.pullback.lift_snd,
        Over.id_left, Category.id_comp]
      change (CartesianMonoidalCategory.lift _ _ ≫ snd A B).left = _
      rw [lift_snd]
      rfl

private def overTensorLeftIsoPullback (A B : Over Sℂ) :
    (A ⊗ B).left ≅ Limits.pullback A.hom B.hom :=
  (Over.forget Sℂ).mapIso (overTensorIsoPullback A B)

@[reassoc (attr := simp)]
private lemma overTensorLeftIsoPullback_hom_fst (A B : Over Sℂ) :
    (overTensorLeftIsoPullback A B).hom ≫ Limits.pullback.fst A.hom B.hom = (fst A B).left :=
  Limits.pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
private lemma overTensorLeftIsoPullback_hom_snd (A B : Over Sℂ) :
    (overTensorLeftIsoPullback A B).hom ≫ Limits.pullback.snd A.hom B.hom = (snd A B).left :=
  Limits.pullback.lift_snd _ _ _

private def overIsoToPullback {A₁ B₁ A₂ B₂ : Scheme.{0}}
    {f₁ : A₁ ⟶ Sℂ} {g₁ : B₁ ⟶ Sℂ} {f₂ : A₂ ⟶ Sℂ} {g₂ : B₂ ⟶ Sℂ}
    (eA : Over.mk f₁ ≅ Over.mk f₂) (eB : Over.mk g₁ ≅ Over.mk g₂) :
    Limits.pullback f₁ g₁ ≅ Limits.pullback f₂ g₂ where
  hom := Limits.pullback.lift (Limits.pullback.fst f₁ g₁ ≫ eA.hom.left)
    (Limits.pullback.snd f₁ g₁ ≫ eB.hom.left) (by
      have hA : eA.hom.left ≫ f₂ = f₁ := eA.hom.w
      have hB : eB.hom.left ≫ g₂ = g₁ := eB.hom.w
      rw [Category.assoc, hA, Category.assoc, hB, Limits.pullback.condition])
  inv := Limits.pullback.lift (Limits.pullback.fst f₂ g₂ ≫ eA.inv.left)
    (Limits.pullback.snd f₂ g₂ ≫ eB.inv.left) (by
      have hA : eA.inv.left ≫ f₁ = f₂ := eA.inv.w
      have hB : eB.inv.left ≫ g₁ = g₂ := eB.inv.w
      rw [Category.assoc, hA, Category.assoc, hB, Limits.pullback.condition])
  hom_inv_id := by
    have hA : eA.hom.left ≫ eA.inv.left = 𝟙 A₁ := congrArg (Over.forget Sℂ).map eA.hom_inv_id
    have hB : eB.hom.left ≫ eB.inv.left = 𝟙 B₁ := congrArg (Over.forget Sℂ).map eB.hom_inv_id
    apply Limits.pullback.hom_ext
    · simp only [Category.assoc, Limits.pullback.lift_fst, Category.id_comp]
      rw [Limits.pullback.lift_fst_assoc, Category.assoc, hA, Category.comp_id]
    · simp only [Category.assoc, Limits.pullback.lift_snd, Category.id_comp]
      rw [Limits.pullback.lift_snd_assoc, Category.assoc, hB, Category.comp_id]
  inv_hom_id := by
    have hA : eA.inv.left ≫ eA.hom.left = 𝟙 A₂ := congrArg (Over.forget Sℂ).map eA.inv_hom_id
    have hB : eB.inv.left ≫ eB.hom.left = 𝟙 B₂ := congrArg (Over.forget Sℂ).map eB.inv_hom_id
    apply Limits.pullback.hom_ext
    · simp only [Category.assoc, Limits.pullback.lift_fst, Category.id_comp]
      rw [Limits.pullback.lift_fst_assoc, Category.assoc, hA, Category.comp_id]
    · simp only [Category.assoc, Limits.pullback.lift_snd, Category.id_comp]
      rw [Limits.pullback.lift_snd_assoc, Category.assoc, hB, Category.comp_id]

@[reassoc (attr := simp)]
private lemma overIsoToPullback_hom_fst {A₁ B₁ A₂ B₂ : Scheme.{0}}
    {f₁ : A₁ ⟶ Sℂ} {g₁ : B₁ ⟶ Sℂ} {f₂ : A₂ ⟶ Sℂ} {g₂ : B₂ ⟶ Sℂ}
    (eA : Over.mk f₁ ≅ Over.mk f₂) (eB : Over.mk g₁ ≅ Over.mk g₂) :
    (overIsoToPullback eA eB).hom ≫ Limits.pullback.fst f₂ g₂ =
      Limits.pullback.fst f₁ g₁ ≫ eA.hom.left :=
  Limits.pullback.lift_fst _ _ _

private lemma nonempty_iso_action_pullback_projection (Y : SmoothProjectiveComplexVariety)
    [ModObj (T₁).X Y.over] (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme) :
    let a := (Over.forget Sℂ).map (ModObj.smul (M := (T₁).X) (X := Y.over))
    let q := (Over.forget Sℂ).map (snd (T₁).X Y.over)
    Nonempty ((Scheme.Modules.pullback a).obj L.obj ≅ (Scheme.Modules.pullback q).obj L.obj) := by
  intro a q
  let _ : Y.scheme.Over Sℂ := ⟨Y.structureMap⟩
  have hProper : IsProper Y.structureMap := inferInstance
  have hSep : IsSeparated Y.structureMap := inferInstance
  have hQC : QuasiCompact Y.structureMap := inferInstance
  have hLFT : LocallyOfFiniteType Y.structureMap := inferInstance
  have hLN : IsLocallyNoetherian Y.scheme := LocallyOfFiniteType.isLocallyNoetherian Y.structureMap
  have hVar : Stacks.AlgebraicGeometry.IsVariety ℂ Y.structureMap := ⟨⟩
  have hNorm : Stacks.AlgebraicGeometry.IsNormal Y.scheme :=
    Stacks.AlgebraicGeometry.isNormal_of_forall_isRegularLocalRing
      (AlgebraicGeometry.Smooth.isRegularLocalRing_stalk_complex (f := Y.structureMap))
  let gU := Stacks.PicardGroup.openAffineSpaceOver ℂ torusOpenAffineU
  let eProd : ((T₁).X ⊗ Y.over).left ≅ Limits.pullback Y.structureMap gU :=
    overTensorLeftIsoPullback (T₁).X Y.over ≪≫
      Limits.pullbackSymmetry (T₁).X.hom Y.structureMap ≪≫
      overIsoToPullback (Iso.refl Y.over) torusOverIsoOpenAffine
  let L₁ : (Limits.pullback Y.structureMap gU).Modules :=
    (Scheme.Modules.pullback eProd.inv).obj ((Scheme.Modules.pullback a).obj L.obj)
  let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible
      ((T₁).X ⊗ Y.over).left ((Scheme.Modules.pullback a).obj L.obj) :=
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback a L.obj
  let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible
      (Limits.pullback Y.structureMap gU) L₁ :=
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback eProd.inv _
  have hL₁_stacks : Stacks.SheafOfModules.IsInvertible (Limits.pullback Y.structureMap gU).presheaf
      (Limits.pullback Y.structureMap gU).ringCatSheaf.property L₁ :=
    HodgeAtoms.BlowupCoefficientRings.invertibleSheafStacksIsInvertible ⟨L₁, inferInstance⟩
  have hL₁ := Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _ hL₁_stacks
  let pOver : (Spec (.of ℂ)).asOver Sℂ ⟶ Over.mk gU :=
    (ClosedPointAction.baseIso (R := ℂ)).hom ≫ η[(T₁).X] ≫ torusOverIsoOpenAffine.hom
  let p : Sℂ ⟶ torusOpenAffineU.toScheme := pOver.left
  have hp : p ≫ gU = 𝟙 Sℂ := by
    have hp0 : p ≫ gU = (Sℂ ↘ Sℂ) := pOver.w
    rw [base_self_over] at hp0
    exact hp0
  have hflat : Flat gU := by
    dsimp [gU, Stacks.PicardGroup.openAffineSpaceOver]
    have := Stacks.AlgebraicGeometry.flat_affineSpace (ULift.{0} (Fin 1)) Sℂ
    infer_instance
  have hlft : LocallyOfFiniteType gU := by
    dsimp [gU, Stacks.PicardGroup.openAffineSpaceOver]
    infer_instance
  have hgen : Stacks.SheafOfModules.IsTrivial _ _
      ((Scheme.Modules.pullback ((Limits.pullback.fst Y.structureMap gU).fiberι
        (genericPoint Y.scheme))).obj L₁) :=
    Stacks.PicardGroup.isTrivial_of_subsingleton
      (Stacks.PicardGroup.subsingleton_picardGroup_fiber_fst ℂ Y.structureMap torusOpenAffineU
        (genericPoint Y.scheme)) _
      (Stacks.Modules.isInvertible_pullback _ L₁)
  obtain ⟨N, -, ⟨hN⟩⟩ :=
    Stacks.InvertiblePullback.exists_isInvertible_pullback_iso_of_isTrivial_genericFiber_of_flat
      (Limits.pullback.fst Y.structureMap gU) L₁ hL₁
      (Stacks.PicardGroup.isIntegral_fiber_fst ℂ Y.structureMap torusOpenAffineU p hp)
      (Or.inr inferInstance) hgen
  have hfq : eProd.hom ≫ Limits.pullback.fst Y.structureMap gU = q := by
    dsimp [eProd, q]
    rw [Category.assoc, Category.assoc, overIsoToPullback_hom_fst, Iso.refl_hom, Over.id_left,
      Limits.pullbackSymmetry_hom_comp_fst_assoc]
    erw [Category.comp_id]
    exact overTensorLeftIsoPullback_hom_snd (T₁).X Y.over
  let eqa : (Scheme.Modules.pullback q).obj N ≅ (Scheme.Modules.pullback a).obj L.obj :=
    (Scheme.Modules.pullbackCongr hfq.symm).app N ≪≫
      ((Scheme.Modules.pullbackComp eProd.hom (Limits.pullback.fst Y.structureMap gU)).symm.app N) ≪≫
      (Scheme.Modules.pullback eProd.hom).mapIso hN ≪≫
      ((Scheme.Modules.pullbackComp eProd.hom eProd.inv).app _) ≪≫
      ((Scheme.Modules.pullbackCongr eProd.hom_inv_id).app _) ≪≫
      ((Scheme.Modules.pullbackId _).app _)
  let u : Y.scheme ⟶ ((T₁).X ⊗ Y.over).left :=
    (Over.forget Sℂ).map ((λ_ Y.over).inv ≫ (η[(T₁).X] ▷ Y.over))
  have hua : u ≫ a = 𝟙 Y.scheme := by
    change ((((λ_ Y.over).inv ≫ (η[(T₁).X] ▷ Y.over)) ≫
        ModObj.smul (M := (T₁).X) (X := Y.over)).left) = 𝟙 Y.scheme
    rw [Category.assoc, ModObj.one_smul_self, Iso.inv_hom_id]
    rfl
  have huq : u ≫ q = 𝟙 Y.scheme := by
    change ((((λ_ Y.over).inv ≫ (η[(T₁).X] ▷ Y.over)) ≫ snd (T₁).X Y.over).left) = 𝟙 Y.scheme
    rw [Category.assoc, whiskerRight_snd, leftUnitor_inv_snd]
    rfl
  let eNL : N ≅ L.obj :=
    ((Scheme.Modules.pullbackId Y.scheme).symm.app N) ≪≫
      ((Scheme.Modules.pullbackCongr huq.symm).app N) ≪≫
      ((Scheme.Modules.pullbackComp u q).symm.app N) ≪≫
      (Scheme.Modules.pullback u).mapIso eqa ≪≫
      ((Scheme.Modules.pullbackComp u a).app L.obj) ≪≫
      ((Scheme.Modules.pullbackCongr hua).app L.obj) ≪≫
      ((Scheme.Modules.pullbackId Y.scheme).app L.obj)
  exact ⟨eqa.symm ≪≫ (Scheme.Modules.pullback q).mapIso eNL⟩

private lemma twoUniqueProds_charGroup :
    TwoUniqueProds (Multiplicative (ULift.{0} (Fin 1) →₀ ℤ)) := by
  let f : Multiplicative (ULift.{0} (Fin 1) →₀ ℤ) →* Multiplicative ℤ :=
    { toFun := fun x => Multiplicative.ofAdd (Multiplicative.toAdd x ⟨0⟩)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hf : Function.Injective f := by
    intro a b hab
    apply Multiplicative.toAdd.injective
    apply Finsupp.ext
    intro ⟨i⟩
    fin_cases i
    exact congrArg Multiplicative.toAdd hab
  exact TwoUniqueProds.of_injective_mulHom f.toMulHom hf inferInstance

private def monoidAlgebraTensorEquivProd {M N : Type*} [CommGroup M] [CommGroup N] :
    MonoidAlgebra ℂ M ⊗[ℂ] MonoidAlgebra ℂ N ≃ₐ[ℂ] MonoidAlgebra ℂ (M × N) := by
  let uM : M →* MonoidAlgebra ℂ (M × N) :=
    { toFun := fun m => MonoidAlgebra.single (m, (1 : N)) 1
      map_one' := rfl
      map_mul' := fun m₁ m₂ => by simp [MonoidAlgebra.single_mul_single, mul_one] }
  let uN : N →* MonoidAlgebra ℂ (M × N) :=
    { toFun := fun n => MonoidAlgebra.single ((1 : M), n) 1
      map_one' := rfl
      map_mul' := fun n₁ n₂ => by simp [MonoidAlgebra.single_mul_single, mul_one] }
  let fL : MonoidAlgebra ℂ M →ₐ[ℂ] MonoidAlgebra ℂ (M × N) :=
    MonoidAlgebra.lift ℂ (MonoidAlgebra ℂ (M × N)) M uM
  let fR : MonoidAlgebra ℂ N →ₐ[ℂ] MonoidAlgebra ℂ (M × N) :=
    MonoidAlgebra.lift ℂ (MonoidAlgebra ℂ (M × N)) N uN
  let toFun : MonoidAlgebra ℂ M ⊗[ℂ] MonoidAlgebra ℂ N →ₐ[ℂ] MonoidAlgebra ℂ (M × N) :=
    Algebra.TensorProduct.productMap fL fR
  let uMN : (M × N) →* (MonoidAlgebra ℂ M ⊗[ℂ] MonoidAlgebra ℂ N) :=
    { toFun := fun p => MonoidAlgebra.single p.1 (1 : ℂ) ⊗ₜ[ℂ] MonoidAlgebra.single p.2 (1 : ℂ)
      map_one' := rfl
      map_mul' := fun p q => by
        simp [Algebra.TensorProduct.tmul_mul_tmul, MonoidAlgebra.single_mul_single] }
  let invFun : MonoidAlgebra ℂ (M × N) →ₐ[ℂ] MonoidAlgebra ℂ M ⊗[ℂ] MonoidAlgebra ℂ N :=
    MonoidAlgebra.lift ℂ (MonoidAlgebra ℂ M ⊗[ℂ] MonoidAlgebra ℂ N) (M × N) uMN
  refine AlgEquiv.ofAlgHom toFun invFun ?_ ?_
  · apply AlgHom.ext
    intro x
    induction x using MonoidAlgebra.induction_on with
    | of p =>
      change toFun (invFun (MonoidAlgebra.of ℂ _ p)) = MonoidAlgebra.of ℂ _ p
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.lift_single, one_smul]
      change Algebra.TensorProduct.productMap fL fR
        (MonoidAlgebra.single p.1 (1 : ℂ) ⊗ₜ[ℂ] MonoidAlgebra.single p.2 (1 : ℂ)) = _
      simp [fL, fR, uM, uN, MonoidAlgebra.lift_single, MonoidAlgebra.single_mul_single]
    | add a b iha ihb =>
      change toFun (invFun (a + b)) = a + b
      rw [map_add, map_add]
      exact congrArg₂ (· + ·) iha ihb
    | smul c a ih =>
      change toFun (invFun (c • a)) = c • a
      rw [map_smul, map_smul]
      exact congrArg (c • ·) ih
  · apply Algebra.TensorProduct.ext'
    intro a b
    induction a using MonoidAlgebra.induction_on with
    | of m =>
      induction b using MonoidAlgebra.induction_on with
      | of n =>
        change invFun (toFun ((MonoidAlgebra.of ℂ _ m) ⊗ₜ[ℂ] (MonoidAlgebra.of ℂ _ n))) =
          (MonoidAlgebra.of ℂ _ m) ⊗ₜ[ℂ] (MonoidAlgebra.of ℂ _ n)
        rw [MonoidAlgebra.of_apply, MonoidAlgebra.of_apply]
        change invFun (Algebra.TensorProduct.productMap fL fR
          (MonoidAlgebra.single m (1 : ℂ) ⊗ₜ[ℂ] MonoidAlgebra.single n (1 : ℂ))) = _
        simp [fL, fR, uM, uN, uMN, invFun, MonoidAlgebra.lift_single,
          MonoidAlgebra.single_mul_single]
      | add _ _ ih₁ ih₂ => simp only [TensorProduct.tmul_add, map_add, ih₁, ih₂]
      | smul r _ ih =>
        rw [TensorProduct.tmul_smul, map_smul, map_smul, ih]
    | add _ _ ih₁ ih₂ => simp only [TensorProduct.add_tmul, map_add, ih₁, ih₂]
    | smul r _ ih =>
      rw [TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_smul, map_smul, ih]

private lemma monoidAlgebraTensorEquivProd_symm_single {M N : Type*} [CommGroup M] [CommGroup N]
    (a : M) (b : N) (r : ℂ) :
    (monoidAlgebraTensorEquivProd (M := M) (N := N)).symm (MonoidAlgebra.single (a, b) r) =
      (MonoidAlgebra.single a r) ⊗ₜ[ℂ] (MonoidAlgebra.single b (1 : ℂ)) := by
  apply (monoidAlgebraTensorEquivProd (M := M) (N := N)).injective
  rw [AlgEquiv.apply_symm_apply]
  dsimp only [monoidAlgebraTensorEquivProd]
  rw [AlgEquiv.ofAlgHom_apply, Algebra.TensorProduct.productMap_apply_tmul,
    show (MonoidAlgebra.single a r : MonoidAlgebra ℂ M) = r • MonoidAlgebra.single a 1 by
      simp [MonoidAlgebra.smul_single],
    map_smul, MonoidAlgebra.lift_single, MonoidAlgebra.lift_single]
  simp [MonoidAlgebra.single_mul_single, MonoidAlgebra.smul_single]

private lemma globalSections_first_proj_isIso {P Q : Scheme.{0}}
    (pP : P ⟶ Sℂ) (pQ : Q ⟶ Sℂ)
    [CompactSpace P] [QuasiSeparatedSpace P]
    [CompactSpace Q] [QuasiSeparatedSpace Q]
    (hQ : IsIso ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ pQ.appTop)) :
    IsIso (Limits.pullback.fst pP pQ).appTop := by
  let algP : Algebra ℂ Γ(P, ⊤) := ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ pP.appTop).hom.toAlgebra
  let algQ : Algebra ℂ Γ(Q, ⊤) := ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ pQ.appTop).hom.toAlgebra
  let eQ : CommRingCat.of ℂ ≅ Γ(Q, ⊤) := asIso ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ pQ.appTop)
  let eQAlg : ℂ ≃ₐ[ℂ] Γ(Q, ⊤) :=
    { eQ.commRingCatIsoToRingEquiv with
      map_smul' := fun c r => by
        change eQ.hom (c * r) = c • eQ.hom r
        rw [map_mul, Algebra.smul_def]
        rfl }
  let eTensor : Γ(P, ⊤) ≃ₐ[ℂ] Γ(P, ⊤) ⊗[ℂ] Γ(Q, ⊤) :=
    (Algebra.TensorProduct.rid ℂ ℂ Γ(P, ⊤)).symm.trans
      (Algebra.TensorProduct.congr AlgEquiv.refl eQAlg)
  let desc := Stacks.AlgebraicGeometry.globalSectionsTensorDesc pP pQ rfl rfl
  have hdesc : IsIso desc :=
    Stacks.AlgebraicGeometry.isIso_globalSectionsTensorDesc pP pQ rfl rfl
  let eComp : Γ(P, ⊤) ≅ Γ(Limits.pullback pP pQ, ⊤) :=
    eTensor.toRingEquiv.toCommRingCatIso ≪≫ asIso desc
  have heq : (Limits.pullback.fst pP pQ).appTop = eComp.hom := by
    ext x
    change (Limits.pullback.fst pP pQ).appTop x = desc (eTensor x)
    have hxt : eTensor x = x ⊗ₜ[ℂ] (1 : Γ(Q, ⊤)) := by
      dsimp [eTensor]
      simp
    rw [hxt, Stacks.AlgebraicGeometry.globalSectionsTensorDesc_tmul, map_one, mul_one]
  rw [heq]
  infer_instance

private lemma pullback_projection_appTop_isIso (Y : SmoothProjectiveComplexVariety)
    {P : Scheme.{0}} (pP : P ⟶ Sℂ) [CompactSpace P] [QuasiSeparatedSpace P] :
    let qP := (Over.forget Sℂ).map (fst (Over.mk pP) Y.over)
    IsIso qP.appTop := by
  intro qP
  obtain ⟨y₀⟩ := AlgebraicGeometry.ComplexPoint.instNonemptyComplexPoint Y.over
  let yOver : (Spec (.of ℂ)).asOver Sℂ ⟶ Y.over :=
    (ClosedPointAction.baseIso (R := ℂ)).hom ≫ y₀
  let sY : Sℂ ⟶ Y.scheme := yOver.left
  have hsY : sY ≫ Y.structureMap = 𝟙 Sℂ := by
    have h0 : sY ≫ Y.structureMap = (Sℂ ↘ Sℂ) := yOver.w
    rw [base_self_over] at h0
    exact h0
  have : ConnectedSpace Y.scheme := inferInstance
  have hConn : AlgebraicGeometry.GeometricallyConnected Y.structureMap :=
    TauCeti.geometricallyConnected_of_section hsY
  have hRed : GeometricallyReduced Y.structureMap :=
    Stacks.AlgebraicGeometry.geometricallyReduced_of_isReduced Y.structureMap
  have hProp : IsProper Y.structureMap := inferInstance
  have hYiso : IsIso ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ Y.structureMap.appTop) :=
    Stacks.AlgebraicGeometry.ProperSectionsGeom.isIso_globalSections_of_isProper ℂ Y.structureMap
  have : CompactSpace Y.scheme := inferInstance
  have : QuasiSeparatedSpace Y.scheme := inferInstance
  have hfst : IsIso (Limits.pullback.fst pP Y.structureMap).appTop :=
    globalSections_first_proj_isIso pP Y.structureMap hYiso
  let eProd := overTensorLeftIsoPullback (Over.mk pP) Y.over
  have hqP : qP = eProd.hom ≫ Limits.pullback.fst pP Y.structureMap :=
    (overTensorLeftIsoPullback_hom_fst (Over.mk pP) Y.over).symm
  have : IsIso eProd.hom.appTop :=
    ⟨⟨eProd.inv.appTop, by rw [← Scheme.Hom.comp_appTop, eProd.inv_hom_id]; simp,
      by rw [← Scheme.Hom.comp_appTop, eProd.hom_inv_id]; simp⟩⟩
  rw [hqP, Scheme.Hom.comp_appTop]
  infer_instance

private lemma globalSections_torusProd_unit_eq_one_of_sections
    {w : Γ(((T₁).X ⊗ (T₁).X).left, ⊤)ˣ}
    (hw1 : (((ρ_ (T₁).X).inv ≫ ((T₁).X ◁ η[(T₁).X])).left).appTop w.val = 1)
    (hw2 : (((λ_ (T₁).X).inv ≫ (η[(T₁).X] ▷ (T₁).X)).left).appTop w.val = 1) :
    w = 1 := by
  let G := Multiplicative (ULift.{0} (Fin 1) →₀ ℤ)
  have : TwoUniqueProds (G × G) := by
    have := twoUniqueProds_charGroup
    infer_instance
  let algT : Algebra ℂ Γ((T₁).X.left, ⊤) :=
    ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (T₁).X.hom.appTop).hom.toAlgebra
  have hLeftEq : (T₁).X.left = Spec (.of (MonoidAlgebra ℂ G)) :=
    TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ _
  let isoLeft : Spec (.of (MonoidAlgebra ℂ G)) ≅ (T₁).X.left := eqToIso hLeftEq.symm
  let appTopIsoLeftInv : Γ(Spec (.of (MonoidAlgebra ℂ G)), ⊤) ≅ Γ((T₁).X.left, ⊤) :=
    { hom := isoLeft.inv.appTop
      inv := isoLeft.hom.appTop
      hom_inv_id := by
        rw [← Scheme.Hom.comp_appTop, isoLeft.hom_inv_id]
        simp
      inv_hom_id := by
        rw [← Scheme.Hom.comp_appTop, isoLeft.inv_hom_id]
        simp }
  let eRingT : CommRingCat.of (MonoidAlgebra ℂ G) ≅ Γ((T₁).X.left, ⊤) :=
    (Scheme.ΓSpecIso (.of (MonoidAlgebra ℂ G))).symm ≪≫ appTopIsoLeftInv
  have heRingT_smul : ∀ (c : ℂ) (x : MonoidAlgebra ℂ G),
      eRingT.hom (c • x) = c • eRingT.hom x := by
    intro c x
    rw [Algebra.smul_def, map_mul, Algebra.smul_def]
    congr 1
    dsimp [eRingT, appTopIsoLeftInv]
    change isoLeft.inv.appTop ((Scheme.ΓSpecIso _).inv (algebraMap ℂ (MonoidAlgebra ℂ G) c)) =
      (T₁).X.hom.appTop ((Scheme.ΓSpecIso (.of ℂ)).inv c)
    rw [splitTorus_hom_eq]
    have hspec : (Spec.map (CommRingCat.ofHom (algebraMap ℂ (MonoidAlgebra ℂ G)))).appTop
        ((Scheme.ΓSpecIso (.of ℂ)).inv c) =
        (Scheme.ΓSpecIso (.of (MonoidAlgebra ℂ G))).inv (algebraMap ℂ (MonoidAlgebra ℂ G) c) := by
      rw [← ConcreteCategory.comp_apply, ← Scheme.ΓSpecIso_inv_naturality]
      rfl
    rw [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply, hspec]
    rfl
  let eT : MonoidAlgebra ℂ G ≃ₐ[ℂ] Γ((T₁).X.left, ⊤) :=
    { eRingT.commRingCatIsoToRingEquiv with
      map_smul' := heRingT_smul }
  let eProd := overTensorLeftIsoPullback (T₁).X (T₁).X
  let appTopEProd : Γ(Limits.pullback (T₁).X.hom (T₁).X.hom, ⊤) ≅ Γ(((T₁).X ⊗ (T₁).X).left, ⊤) :=
    { hom := eProd.hom.appTop
      inv := eProd.inv.appTop
      hom_inv_id := by rw [← Scheme.Hom.comp_appTop, eProd.inv_hom_id]; simp
      inv_hom_id := by rw [← Scheme.Hom.comp_appTop, eProd.hom_inv_id]; simp }
  let descIso : CommRingCat.of (Γ((T₁).X.left, ⊤) ⊗[ℂ] Γ((T₁).X.left, ⊤)) ≅
      Γ(Limits.pullback (T₁).X.hom (T₁).X.hom, ⊤) :=
    asIso (Stacks.AlgebraicGeometry.globalSectionsTensorDesc (T₁).X.hom (T₁).X.hom rfl rfl)
  let _ : Algebra ℂ Γ(((T₁).X ⊗ (T₁).X).left, ⊤) :=
    ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ ((T₁).X ⊗ (T₁).X).hom.appTop).hom.toAlgebra
  let eProdRing : Γ((T₁).X.left, ⊤) ⊗[ℂ] Γ((T₁).X.left, ⊤) ≃ₐ[ℂ]
      Γ(((T₁).X ⊗ (T₁).X).left, ⊤) :=
    { (descIso ≪≫ appTopEProd).commRingCatIsoToRingEquiv with
      map_smul' := fun c x => by
        change (descIso ≪≫ appTopEProd).hom (c • x) = c • (descIso ≪≫ appTopEProd).hom x
        rw [Algebra.smul_def, map_mul, Algebra.smul_def]
        congr 1
        dsimp [descIso, appTopEProd]
        change eProd.hom.appTop ((Stacks.AlgebraicGeometry.globalSectionsTensorDesc _ _ rfl rfl)
          (algebraMap ℂ _ c)) = ((Scheme.ΓSpecIso (.of ℂ)).inv ≫
            ((T₁).X ⊗ (T₁).X).hom.appTop) c
        rw [Algebra.TensorProduct.algebraMap_apply,
          Stacks.AlgebraicGeometry.globalSectionsTensorDesc_tmul, map_one, mul_one]
        change eProd.hom.appTop ((Limits.pullback.fst (T₁).X.hom (T₁).X.hom).appTop
          (((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (T₁).X.hom.appTop) c)) =
          ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ ((T₁).X ⊗ (T₁).X).hom.appTop) c
        rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop,
          overTensorLeftIsoPullback_hom_fst (T₁).X (T₁).X]
        change ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (T₁).X.hom.appTop ≫
          (fst (T₁).X (T₁).X).left.appTop) c = _
        rw [← Scheme.Hom.comp_appTop, (fst (T₁).X (T₁).X).w] }
  let eAll : MonoidAlgebra ℂ (G × G) ≃ₐ[ℂ] Γ(((T₁).X ⊗ (T₁).X).left, ⊤) :=
    (monoidAlgebraTensorEquivProd (M := G) (N := G)).symm.trans
      ((Algebra.TensorProduct.congr eT eT).trans eProdRing)
  let wAlg : MonoidAlgebra ℂ (G × G) := eAll.symm w.val
  have hwAlgUnit : IsUnit wAlg := (Units.isUnit w).map eAll.symm
  obtain ⟨⟨g₁, g₂⟩, c, -, _, hwSingle⟩ :=
    (MonoidAlgebra.isUnit_iff_exists_single wAlg).mp hwAlgUnit
  let sPtOver : (Spec (.of ℂ)).asOver Sℂ ⟶ (T₁).X :=
    (ClosedPointAction.baseIso (R := ℂ)).hom ≫ η[(T₁).X]
  let sPt : Sℂ ⟶ (T₁).X.left := sPtOver.left
  have hsPt : sPt ≫ (T₁).X.hom = 𝟙 Sℂ := by
    have h0 : sPt ≫ (T₁).X.hom = (Sℂ ↘ Sℂ) := sPtOver.w
    rw [base_self_over] at h0
    exact h0
  let ε : Γ((T₁).X.left, ⊤) →ₐ[ℂ] ℂ :=
    { (sPt.appTop ≫ (Scheme.ΓSpecIso (.of ℂ)).hom).hom with
      commutes' := fun r => by
        change (Scheme.ΓSpecIso (.of ℂ)).hom (sPt.appTop ((T₁).X.hom.appTop
          ((Scheme.ΓSpecIso (.of ℂ)).inv r))) = r
        rw [← ConcreteCategory.comp_apply _ sPt.appTop, ← Scheme.Hom.comp_appTop, hsPt]
        simp }
  let k : (T₁).X.left ⟶ Sℂ :=
    (toUnit (T₁).X ≫ (ClosedPointAction.baseIso (R := ℂ)).inv).left
  have hk : k = (T₁).X.hom := by
    have hw : k ≫ (Sℂ ↘ Sℂ) = (T₁).X.hom :=
      (toUnit (T₁).X ≫ (ClosedPointAction.baseIso (R := ℂ)).inv).w
    rw [base_self_over, Category.comp_id] at hw
    exact hw
  have htoUnitBase : (toUnit (T₁).X ≫ η[(T₁).X]).left = (T₁).X.hom ≫ sPt := by
    have hu : toUnit (T₁).X ≫ η[(T₁).X] =
        (toUnit (T₁).X ≫ (ClosedPointAction.baseIso (R := ℂ)).inv) ≫ sPtOver := by
      dsimp [sPtOver]
      rw [Category.assoc (toUnit (T₁).X) (ClosedPointAction.baseIso (R := ℂ)).inv _,
        Iso.inv_hom_id_assoc]
    have huL : (toUnit (T₁).X ≫ η[(T₁).X]).left = k ≫ sPt := congrArg (Over.forget Sℂ).map hu
    rwa [hk] at huL
  let i₁ : (T₁).X ⟶ (T₁).X ⊗ (T₁).X := (ρ_ (T₁).X).inv ≫ ((T₁).X ◁ η[(T₁).X])
  let i₂ : (T₁).X ⟶ (T₁).X ⊗ (T₁).X := (λ_ (T₁).X).inv ≫ (η[(T₁).X] ▷ (T₁).X)
  have hi₁_fst : i₁ ≫ fst (T₁).X (T₁).X = 𝟙 (T₁).X := by dsimp [i₁]; simp
  have hi₁_snd : (i₁ ≫ snd (T₁).X (T₁).X).left = (T₁).X.hom ≫ sPt := by
    dsimp [i₁]
    have h := whiskerLeft_snd (T₁).X (η[(T₁).X])
    have h1 : (ρ_ (T₁).X).inv ≫ snd (T₁).X (𝟙_ (Over Sℂ)) = toUnit (T₁).X :=
      SemiCartesianMonoidalCategory.toUnit_unique _ _
    have hEq : ((ρ_ (T₁).X).inv ≫ ((T₁).X ◁ η[(T₁).X])) ≫ snd (T₁).X (T₁).X =
        toUnit (T₁).X ≫ η[(T₁).X] := by
      rw [Category.assoc, h, ← Category.assoc, h1]
    exact (congrArg (Over.forget Sℂ).map hEq).trans htoUnitBase
  have hi₂_snd : i₂ ≫ snd (T₁).X (T₁).X = 𝟙 (T₁).X := by dsimp [i₂]; simp
  have hi₂_fst : (i₂ ≫ fst (T₁).X (T₁).X).left = (T₁).X.hom ≫ sPt := by
    dsimp [i₂]
    have h := whiskerRight_fst (η[(T₁).X]) (T₁).X
    have h1 : (λ_ (T₁).X).inv ≫ fst (𝟙_ (Over Sℂ)) (T₁).X = toUnit (T₁).X :=
      SemiCartesianMonoidalCategory.toUnit_unique _ _
    have hEq : ((λ_ (T₁).X).inv ≫ (η[(T₁).X] ▷ (T₁).X)) ≫ fst (T₁).X (T₁).X =
        toUnit (T₁).X ≫ η[(T₁).X] := by
      rw [Category.assoc, h, ← Category.assoc, h1]
    exact (congrArg (Over.forget Sℂ).map hEq).trans htoUnitBase
  have hw_eq : w.val = eAll (MonoidAlgebra.single (g₁, g₂) c) := by
    rw [← hwSingle]
    exact (eAll.apply_symm_apply w.val).symm
  have heAll_single (a b : G) (r : ℂ) :
      eAll (MonoidAlgebra.single (a, b) r) =
        ((fst (T₁).X (T₁).X).left).appTop (eT (MonoidAlgebra.single a r)) *
          ((snd (T₁).X (T₁).X).left).appTop (eT (MonoidAlgebra.single b 1)) := by
    dsimp [eAll]
    rw [monoidAlgebraTensorEquivProd_symm_single, Algebra.TensorProduct.map_tmul]
    dsimp [eProdRing, descIso, appTopEProd]
    change eProd.hom.appTop ((Stacks.AlgebraicGeometry.globalSectionsTensorDesc _ _ rfl rfl)
      (eT (MonoidAlgebra.single a r) ⊗ₜ[ℂ] eT (MonoidAlgebra.single b 1))) = _
    rw [Stacks.AlgebraicGeometry.globalSectionsTensorDesc_tmul, map_mul,
      ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop,
      overTensorLeftIsoPullback_hom_fst (T₁).X (T₁).X,
      overTensorLeftIsoPullback_hom_snd (T₁).X (T₁).X]
    rfl
  have h1_calc : eT (MonoidAlgebra.single g₁ (c * ε (eT (MonoidAlgebra.single g₂ 1)))) = 1 := by
    have happ : (i₁.left).appTop w.val = 1 := hw1
    rw [hw_eq, heAll_single, map_mul] at happ
    have hfst_part : (i₁.left).appTop (((fst (T₁).X (T₁).X).left).appTop
        (eT (MonoidAlgebra.single g₁ c))) = eT (MonoidAlgebra.single g₁ c) := by
      rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, ← Over.comp_left, hi₁_fst]
      simp
    have hsnd_part : (i₁.left).appTop (((snd (T₁).X (T₁).X).left).appTop
        (eT (MonoidAlgebra.single g₂ 1))) =
        algebraMap ℂ Γ((T₁).X.left, ⊤) (ε (eT (MonoidAlgebra.single g₂ 1))) := by
      rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, ← Over.comp_left, hi₁_snd,
        Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply]
      have heps : sPt.appTop (eT (MonoidAlgebra.single g₂ 1)) =
          (Scheme.ΓSpecIso (.of ℂ)).inv (ε (eT (MonoidAlgebra.single g₂ 1))) := by
        dsimp [ε]
        change _ = (Scheme.ΓSpecIso (.of ℂ)).inv
          ((Scheme.ΓSpecIso (.of ℂ)).hom (sPt.appTop (eT (MonoidAlgebra.single g₂ 1))))
        rw [← CommRingCat.comp_apply, Iso.hom_inv_id]
        rfl
      rw [heps]
      rfl
    rw [hfst_part, hsnd_part] at happ
    have hscalar : eT (MonoidAlgebra.single g₁ c) *
        algebraMap ℂ Γ((T₁).X.left, ⊤) (ε (eT (MonoidAlgebra.single g₂ 1))) =
        eT (MonoidAlgebra.single g₁ (c * ε (eT (MonoidAlgebra.single g₂ 1)))) := by
      rw [mul_comm, ← Algebra.smul_def, ← map_smul eT, MonoidAlgebra.smul_single, smul_eq_mul,
        mul_comm]
    rwa [← hscalar]
  have h2_calc : eT (MonoidAlgebra.single g₂ (c * ε (eT (MonoidAlgebra.single g₁ 1)))) = 1 := by
    have happ : (i₂.left).appTop w.val = 1 := hw2
    rw [hw_eq, heAll_single, map_mul] at happ
    have hsnd_part : (i₂.left).appTop (((snd (T₁).X (T₁).X).left).appTop
        (eT (MonoidAlgebra.single g₂ 1))) = eT (MonoidAlgebra.single g₂ 1) := by
      rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, ← Over.comp_left, hi₂_snd]
      simp
    have hfst_part : (i₂.left).appTop (((fst (T₁).X (T₁).X).left).appTop
        (eT (MonoidAlgebra.single g₁ c))) =
        algebraMap ℂ Γ((T₁).X.left, ⊤) (ε (eT (MonoidAlgebra.single g₁ c))) := by
      rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, ← Over.comp_left, hi₂_fst,
        Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply]
      have heps : sPt.appTop (eT (MonoidAlgebra.single g₁ c)) =
          (Scheme.ΓSpecIso (.of ℂ)).inv (ε (eT (MonoidAlgebra.single g₁ c))) := by
        dsimp [ε]
        change _ = (Scheme.ΓSpecIso (.of ℂ)).inv
          ((Scheme.ΓSpecIso (.of ℂ)).hom (sPt.appTop (eT (MonoidAlgebra.single g₁ c))))
        rw [← CommRingCat.comp_apply, Iso.hom_inv_id]
        rfl
      rw [heps]
      rfl
    rw [hfst_part, hsnd_part] at happ
    have hc_pull : eT (MonoidAlgebra.single g₁ c) = c • eT (MonoidAlgebra.single g₁ 1) := by
      rw [← map_smul eT, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    have hscalar : algebraMap ℂ Γ((T₁).X.left, ⊤) (ε (eT (MonoidAlgebra.single g₁ c))) *
        eT (MonoidAlgebra.single g₂ 1) =
        eT (MonoidAlgebra.single g₂ (c * ε (eT (MonoidAlgebra.single g₁ 1)))) := by
      rw [hc_pull, map_smul, smul_eq_mul, ← Algebra.smul_def, ← map_smul eT,
        MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rwa [← hscalar]
  have h1_single : MonoidAlgebra.single g₁ (c * ε (eT (MonoidAlgebra.single g₂ 1))) =
      MonoidAlgebra.single (1 : G) (1 : ℂ) := by
    apply eT.injective
    rw [h1_calc, ← MonoidAlgebra.one_def, map_one]
  have h2_single : MonoidAlgebra.single g₂ (c * ε (eT (MonoidAlgebra.single g₁ 1))) =
      MonoidAlgebra.single (1 : G) (1 : ℂ) := by
    apply eT.injective
    rw [h2_calc, ← MonoidAlgebra.one_def, map_one]
  have hg₁ : g₁ = 1 := by
    rcases MonoidAlgebra.single_inj.mp h1_single with ⟨hg, _⟩ | ⟨_, hzero⟩
    · exact hg
    · exact absurd hzero one_ne_zero
  have hg₂ : g₂ = 1 := by
    rcases MonoidAlgebra.single_inj.mp h2_single with ⟨hg, _⟩ | ⟨_, hzero⟩
    · exact hg
    · exact absurd hzero one_ne_zero
  have hc : c = 1 := by
    rcases MonoidAlgebra.single_inj.mp h1_single with ⟨_, hcEq⟩ | ⟨_, hzero⟩
    · rw [hg₂] at hcEq
      have hone : eT (MonoidAlgebra.single (1 : G) (1 : ℂ)) = 1 := eT.map_one
      rw [hone, map_one, mul_one] at hcEq
      exact hcEq
    · exact absurd hzero one_ne_zero
  apply Units.ext
  rw [hw_eq, hg₁, hg₂, hc]
  exact eAll.map_one

private lemma pullbackCongr_hom_app {A B : Scheme.{0}} {f g : A ⟶ B} (h : f = g) (M : B.Modules) :
    (Scheme.Modules.pullbackCongr h).hom.app M = eqToHom (by rw [h]) := by
  subst h
  simp [Scheme.Modules.pullbackCongr]

private lemma pullback_map_eqToHom_comp_pullbackComp_hom_app
    {W Z Y : Scheme.{0}} (f : W ⟶ Z) {g₁ g₂ : Z ⟶ Y} (h : g₁ = g₂) (M : Y.Modules) :
    (Scheme.Modules.pullback f).map (eqToHom (by rw [h] :
        (Scheme.Modules.pullback g₁).obj M = (Scheme.Modules.pullback g₂).obj M)) ≫
      (Scheme.Modules.pullbackComp f g₂).hom.app M =
      (Scheme.Modules.pullbackComp f g₁).hom.app M ≫ eqToHom (by rw [h]) := by
  subst h
  simp

private lemma pullbackComp_inv_app_comp_pullback_map_eqToHom
    {W Z Y : Scheme.{0}} (f : W ⟶ Z) {g₁ g₂ : Z ⟶ Y} (h : g₁ = g₂) (M : Y.Modules) :
    (Scheme.Modules.pullbackComp f g₁).inv.app M ≫
      (Scheme.Modules.pullback f).map (eqToHom (by rw [h] :
        (Scheme.Modules.pullback g₁).obj M = (Scheme.Modules.pullback g₂).obj M)) =
      eqToHom (by rw [h]) ≫ (Scheme.Modules.pullbackComp f g₂).inv.app M := by
  subst h
  simp

private lemma pullback_map_eqToHom_eq
    {W Z Y : Scheme.{0}} (f : W ⟶ Z) {g₁ g₂ : Z ⟶ Y} (h : g₁ = g₂) (M : Y.Modules) :
    (Scheme.Modules.pullback f).map (eqToHom (by rw [h] :
        (Scheme.Modules.pullback g₁).obj M = (Scheme.Modules.pullback g₂).obj M)) =
      (Scheme.Modules.pullbackComp f g₁).hom.app M ≫
        eqToHom (by rw [h]) ≫
        (Scheme.Modules.pullbackComp f g₂).inv.app M := by
  subst h
  simp

private lemma pullback_double_conj {W Z T Y : Scheme.{0}}
    {s : W ⟶ Z} {f : Z ⟶ T} {g g' : T ⟶ Y} {k : W ⟶ T}
    (hk : s ≫ f = k)
    {M : Y.Modules}
    (ψ : (Scheme.Modules.pullback g).obj M ⟶ (Scheme.Modules.pullback g').obj M) :
    (Scheme.Modules.pullbackCongr (by rw [← Category.assoc, hk] : k ≫ g = s ≫ f ≫ g)).hom.app M ≫
      (Scheme.Modules.pullbackComp s (f ≫ g)).inv.app M ≫
      (Scheme.Modules.pullback s).map ((Scheme.Modules.pullbackComp f g).inv.app M ≫
        (Scheme.Modules.pullback f).map ψ ≫ (Scheme.Modules.pullbackComp f g').hom.app M) ≫
      (Scheme.Modules.pullbackComp s (f ≫ g')).hom.app M ≫
      (Scheme.Modules.pullbackCongr (by rw [← Category.assoc, hk] : s ≫ f ≫ g' = k ≫ g')).hom.app M =
    (Scheme.Modules.pullbackComp k g).inv.app M ≫
      (Scheme.Modules.pullback k).map ψ ≫
      (Scheme.Modules.pullbackComp k g').hom.app M := by
  subst hk
  simp only [Functor.map_comp, Category.assoc, pullbackCongr_hom_app]
  have haL := Scheme.Modules.pseudofunctor_associativity_app s f g M
  have h1' : (Scheme.Modules.pullbackComp s (f ≫ g)).inv.app M ≫
      (Scheme.Modules.pullback s).map ((Scheme.Modules.pullbackComp f g).inv.app M) =
      eqToHom (by rw [Category.assoc]) ≫
      (Scheme.Modules.pullbackComp (s ≫ f) g).inv.app M ≫
      (Scheme.Modules.pullbackComp s f).inv.app ((Scheme.Modules.pullback g).obj M) := by
    rw [← cancel_mono ((Scheme.Modules.pullbackComp s f).hom.app ((Scheme.Modules.pullback g).obj M) ≫
      (Scheme.Modules.pullbackComp (s ≫ f) g).hom.app M)]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app, Category.comp_id]
    exact haL
  have h2' : (Scheme.Modules.pullback s).map ((Scheme.Modules.pullbackComp f g').hom.app M) ≫
      (Scheme.Modules.pullbackComp s (f ≫ g')).hom.app M =
      (Scheme.Modules.pullbackComp s f).hom.app ((Scheme.Modules.pullback g').obj M) ≫
      (Scheme.Modules.pullbackComp (s ≫ f) g').hom.app M ≫ eqToHom (by rw [Category.assoc]) := by
    rw [← cancel_epi ((Scheme.Modules.pullbackComp s (f ≫ g')).inv.app M ≫
      (Scheme.Modules.pullback s).map ((Scheme.Modules.pullbackComp f g').inv.app M))]
    have haR := Scheme.Modules.pseudofunctor_associativity_app s f g' M
    calc ((Scheme.Modules.pullbackComp s (f ≫ g')).inv.app M ≫
            (Scheme.Modules.pullback s).map ((Scheme.Modules.pullbackComp f g').inv.app M)) ≫
          ((Scheme.Modules.pullback s).map ((Scheme.Modules.pullbackComp f g').hom.app M) ≫
            (Scheme.Modules.pullbackComp s (f ≫ g')).hom.app M)
        = (Scheme.Modules.pullbackComp s (f ≫ g')).inv.app M ≫
            ((Scheme.Modules.pullback s).map ((Scheme.Modules.pullbackComp f g').inv.app M ≫
              (Scheme.Modules.pullbackComp f g').hom.app M)) ≫
            (Scheme.Modules.pullbackComp s (f ≫ g')).hom.app M := by
          simp only [Functor.map_comp, Category.assoc]
      _ = 𝟙 _ := by
          rw [Iso.inv_hom_id_app, (Scheme.Modules.pullback s).map_id]
          simp
      _ = ((Scheme.Modules.pullbackComp s (f ≫ g')).inv.app M ≫
            (Scheme.Modules.pullback s).map ((Scheme.Modules.pullbackComp f g').inv.app M) ≫
            (Scheme.Modules.pullbackComp s f).hom.app ((Scheme.Modules.pullback g').obj M) ≫
            (Scheme.Modules.pullbackComp (s ≫ f) g').hom.app M) ≫
            eqToHom (by rw [Category.assoc]) := by
          rw [haR, eqToHom_trans, eqToHom_refl]
      _ = ((Scheme.Modules.pullbackComp s (f ≫ g')).inv.app M ≫
            (Scheme.Modules.pullback s).map ((Scheme.Modules.pullbackComp f g').inv.app M)) ≫
            ((Scheme.Modules.pullbackComp s f).hom.app ((Scheme.Modules.pullback g').obj M) ≫
              (Scheme.Modules.pullbackComp (s ≫ f) g').hom.app M ≫
              eqToHom (by rw [Category.assoc])) := by
          simp only [Category.assoc]
  rw [← Category.assoc ((Scheme.Modules.pullbackComp s (f ≫ g)).inv.app M), h1']
  simp only [Category.assoc]
  rw [← Category.assoc ((Scheme.Modules.pullback s).map ((Scheme.Modules.pullbackComp f g').hom.app M)),
    h2']
  have hnat := (Scheme.Modules.pullbackComp s f).inv.naturality ψ
  dsimp only [Functor.comp_map] at hnat
  rw [← Category.assoc ((Scheme.Modules.pullbackComp s f).inv.app _), ← hnat]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, eqToHom_trans_assoc, eqToHom_trans,
    eqToHom_refl, Category.id_comp, Category.comp_id]

private lemma pullback_cancel_id_conj {W Z Y : Scheme.{0}}
    {s : W ⟶ Z} {f : Z ⟶ W} {g g' : W ⟶ Y} (hsf : s ≫ f = 𝟙 W)
    {M : Y.Modules}
    (ψ : (Scheme.Modules.pullback g).obj M ⟶ (Scheme.Modules.pullback g').obj M) :
    (Scheme.Modules.pullbackCongr (by rw [← Category.assoc, hsf, Category.id_comp] :
        g = s ≫ f ≫ g)).hom.app M ≫
      (Scheme.Modules.pullbackComp s (f ≫ g)).inv.app M ≫
      (Scheme.Modules.pullback s).map ((Scheme.Modules.pullbackComp f g).inv.app M ≫
        (Scheme.Modules.pullback f).map ψ ≫ (Scheme.Modules.pullbackComp f g').hom.app M) ≫
      (Scheme.Modules.pullbackComp s (f ≫ g')).hom.app M ≫
      (Scheme.Modules.pullbackCongr (by rw [← Category.assoc, hsf, Category.id_comp] :
        s ≫ f ≫ g' = g')).hom.app M = ψ := by
  have hd := pullback_double_conj hsf ψ
  have hruL : eqToHom (by rw [Category.id_comp] :
        (Scheme.Modules.pullback g).obj M = (Scheme.Modules.pullback (𝟙 W ≫ g)).obj M) ≫
      (Scheme.Modules.pullbackComp (𝟙 W) g).inv.app M =
      (Scheme.Modules.pullbackId W).inv.app ((Scheme.Modules.pullback g).obj M) := by
    have hr := Scheme.Modules.pseudofunctor_right_unitality_app g M
    rw [← cancel_mono ((Scheme.Modules.pullbackId W).hom.app ((Scheme.Modules.pullback g).obj M))]
    simp only [Category.assoc, Iso.inv_hom_id_app, hr, eqToHom_trans, eqToHom_refl]
    rfl
  have hruR : (Scheme.Modules.pullbackComp (𝟙 W) g').hom.app M ≫
      eqToHom (by rw [Category.id_comp] :
        (Scheme.Modules.pullback (𝟙 W ≫ g')).obj M = (Scheme.Modules.pullback g').obj M) =
      (Scheme.Modules.pullbackId W).hom.app ((Scheme.Modules.pullback g').obj M) := by
    have hr := Scheme.Modules.pseudofunctor_right_unitality_app g' M
    rw [← cancel_epi ((Scheme.Modules.pullbackComp (𝟙 W) g').inv.app M)]
    rw [Iso.inv_hom_id_app_assoc, hr]
  simp only [pullbackCongr_hom_app] at hd ⊢
  have heqL : eqToHom (by rw [← Category.assoc, hsf, Category.id_comp] :
      (Scheme.Modules.pullback g).obj M = (Scheme.Modules.pullback (s ≫ f ≫ g)).obj M) =
      eqToHom (by rw [Category.id_comp] :
        (Scheme.Modules.pullback g).obj M = (Scheme.Modules.pullback (𝟙 W ≫ g)).obj M) ≫
      eqToHom (by rw [← Category.assoc, hsf] :
        (Scheme.Modules.pullback (𝟙 W ≫ g)).obj M = (Scheme.Modules.pullback (s ≫ f ≫ g)).obj M) :=
    (eqToHom_trans _ _).symm
  have heqR : eqToHom (by rw [← Category.assoc, hsf, Category.id_comp] :
      (Scheme.Modules.pullback (s ≫ f ≫ g')).obj M = (Scheme.Modules.pullback g').obj M) =
      eqToHom (by rw [← Category.assoc, hsf] :
        (Scheme.Modules.pullback (s ≫ f ≫ g')).obj M = (Scheme.Modules.pullback (𝟙 W ≫ g')).obj M) ≫
      eqToHom (by rw [Category.id_comp] :
        (Scheme.Modules.pullback (𝟙 W ≫ g')).obj M = (Scheme.Modules.pullback g').obj M) :=
    (eqToHom_trans _ _).symm
  rw [heqL, heqR]
  simp only [Category.assoc] at hd ⊢
  rw [reassoc_of% hd, ← Category.assoc _ ((Scheme.Modules.pullbackComp (𝟙 W) g).inv.app M),
    hruL]
  rw [hruR]
  have hnat := (Scheme.Modules.pullbackId W).inv.naturality ψ
  dsimp only [Functor.id_map] at hnat
  rw [← Category.assoc _ ((Scheme.Modules.pullback (𝟙 W)).map ψ), ← hnat, Category.assoc,
    Iso.inv_hom_id_app, Category.comp_id]

private lemma pullback_factor_unit_conj {W Z T Y : Scheme.{0}}
    {s : W ⟶ Z} {f : Z ⟶ T} {a q : T ⟶ Y} {g₀ : W ⟶ Y} {u : Y ⟶ T}
    (hsf : s ≫ f = g₀ ≫ u) (hua : u ≫ a = 𝟙 Y) (huq : u ≫ q = 𝟙 Y)
    {M : Y.Modules}
    (φ : (Scheme.Modules.pullback a).obj M ≅ (Scheme.Modules.pullback q).obj M)
    (hunit :
      (Scheme.Modules.pullbackId Y).inv.app M ≫
        (Scheme.Modules.pullbackCongr hua.symm).hom.app M ≫
        (Scheme.Modules.pullbackComp u a).inv.app M ≫
        (Scheme.Modules.pullback u).map φ.hom ≫
        (Scheme.Modules.pullbackComp u q).hom.app M ≫
        (Scheme.Modules.pullbackCongr huq).hom.app M ≫
        (Scheme.Modules.pullbackId Y).hom.app M = 𝟙 M) :
    (Scheme.Modules.pullbackCongr (by rw [← Category.assoc, hsf, Category.assoc, hua,
        Category.comp_id] : g₀ = s ≫ f ≫ a)).hom.app M ≫
      (Scheme.Modules.pullbackComp s (f ≫ a)).inv.app M ≫
      (Scheme.Modules.pullback s).map ((Scheme.Modules.pullbackComp f a).inv.app M ≫
        (Scheme.Modules.pullback f).map φ.hom ≫ (Scheme.Modules.pullbackComp f q).hom.app M) ≫
      (Scheme.Modules.pullbackComp s (f ≫ q)).hom.app M ≫
      (Scheme.Modules.pullbackCongr (by rw [← Category.assoc, hsf, Category.assoc, huq,
        Category.comp_id] : s ≫ f ≫ q = g₀)).hom.app M = 𝟙 ((Scheme.Modules.pullback g₀).obj M) := by
  have hd1 := pullback_double_conj hsf φ.hom
  have hd2 := pullback_double_conj (s := g₀) (f := u) (g := a) (g' := q) rfl φ.hom
  have hcomb :
      eqToHom (by rw [← Category.assoc, hsf] :
          (Scheme.Modules.pullback ((g₀ ≫ u) ≫ a)).obj M =
          (Scheme.Modules.pullback (s ≫ f ≫ a)).obj M) ≫
        (Scheme.Modules.pullbackComp s (f ≫ a)).inv.app M ≫
        (Scheme.Modules.pullback s).map ((Scheme.Modules.pullbackComp f a).inv.app M ≫
          (Scheme.Modules.pullback f).map φ.hom ≫ (Scheme.Modules.pullbackComp f q).hom.app M) ≫
        (Scheme.Modules.pullbackComp s (f ≫ q)).hom.app M ≫
        eqToHom (by rw [← Category.assoc, hsf] :
          (Scheme.Modules.pullback (s ≫ f ≫ q)).obj M =
          (Scheme.Modules.pullback ((g₀ ≫ u) ≫ q)).obj M) =
      eqToHom (by rw [Category.assoc] :
          (Scheme.Modules.pullback ((g₀ ≫ u) ≫ a)).obj M =
          (Scheme.Modules.pullback (g₀ ≫ u ≫ a)).obj M) ≫
        (Scheme.Modules.pullbackComp g₀ (u ≫ a)).inv.app M ≫
        (Scheme.Modules.pullback g₀).map ((Scheme.Modules.pullbackComp u a).inv.app M ≫
          (Scheme.Modules.pullback u).map φ.hom ≫ (Scheme.Modules.pullbackComp u q).hom.app M) ≫
        (Scheme.Modules.pullbackComp g₀ (u ≫ q)).hom.app M ≫
        eqToHom (by rw [Category.assoc] :
          (Scheme.Modules.pullback (g₀ ≫ u ≫ q)).obj M =
          (Scheme.Modules.pullback ((g₀ ≫ u) ≫ q)).obj M) := by
    simp only [pullbackCongr_hom_app] at hd1 hd2
    rw [hd1, hd2]
  have hmid : (Scheme.Modules.pullbackComp u a).inv.app M ≫
      (Scheme.Modules.pullback u).map φ.hom ≫ (Scheme.Modules.pullbackComp u q).hom.app M =
      eqToHom (by rw [hua] : (Scheme.Modules.pullback (u ≫ a)).obj M =
          (Scheme.Modules.pullback (𝟙 Y)).obj M) ≫
        (Scheme.Modules.pullbackId Y).hom.app M ≫
        (Scheme.Modules.pullbackId Y).inv.app M ≫
        eqToHom (by rw [huq] : (Scheme.Modules.pullback (𝟙 Y)).obj M =
          (Scheme.Modules.pullback (u ≫ q)).obj M) := by
    simp only [pullbackCongr_hom_app] at hunit
    rw [← cancel_epi ((Scheme.Modules.pullbackId Y).inv.app M ≫
        eqToHom (by rw [hua] : (Scheme.Modules.pullback (𝟙 Y)).obj M =
          (Scheme.Modules.pullback (u ≫ a)).obj M)),
      ← cancel_mono (eqToHom (by rw [huq] : (Scheme.Modules.pullback (u ≫ q)).obj M =
          (Scheme.Modules.pullback (𝟙 Y)).obj M) ≫
        (Scheme.Modules.pullbackId Y).hom.app M)]
    simp only [Category.assoc] at hunit ⊢
    rw [hunit]
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Iso.inv_hom_id_app]
    simp
  have hluL : eqToHom (by rw [hua, Category.comp_id] :
        (Scheme.Modules.pullback g₀).obj M = (Scheme.Modules.pullback (g₀ ≫ u ≫ a)).obj M) ≫
      (Scheme.Modules.pullbackComp g₀ (u ≫ a)).inv.app M ≫
      (Scheme.Modules.pullback g₀).map (eqToHom (by rw [hua] :
          (Scheme.Modules.pullback (u ≫ a)).obj M = (Scheme.Modules.pullback (𝟙 Y)).obj M) ≫
        (Scheme.Modules.pullbackId Y).hom.app M) = 𝟙 _ := by
    have hl := Scheme.Modules.pseudofunctor_left_unitality_app g₀ M
    have hnat := pullbackComp_inv_app_comp_pullback_map_eqToHom g₀ hua M
    rw [Functor.map_comp, ← Category.assoc ((Scheme.Modules.pullbackComp g₀ (u ≫ a)).inv.app M),
      hnat, Category.assoc, eqToHom_trans_assoc, hl, eqToHom_trans, eqToHom_refl]
  have hluR : (Scheme.Modules.pullback g₀).map ((Scheme.Modules.pullbackId Y).inv.app M ≫
        eqToHom (by rw [huq] : (Scheme.Modules.pullback (𝟙 Y)).obj M =
          (Scheme.Modules.pullback (u ≫ q)).obj M)) ≫
      (Scheme.Modules.pullbackComp g₀ (u ≫ q)).hom.app M ≫
      eqToHom (by rw [huq, Category.comp_id] :
        (Scheme.Modules.pullback (g₀ ≫ u ≫ q)).obj M = (Scheme.Modules.pullback g₀).obj M) = 𝟙 _ := by
    have hl := Scheme.Modules.pseudofunctor_left_unitality_app g₀ M
    have hinv : (Scheme.Modules.pullback g₀).map ((Scheme.Modules.pullbackId Y).inv.app M) ≫
        (Scheme.Modules.pullbackComp g₀ (𝟙 Y)).hom.app M = eqToHom (by simp) := by
      rw [← cancel_epi ((Scheme.Modules.pullback g₀).map ((Scheme.Modules.pullbackId Y).hom.app M)),
        ← Functor.map_comp_assoc, Iso.hom_inv_id_app,
        (Scheme.Modules.pullback g₀).map_id, Category.id_comp]
      rw [← cancel_epi ((Scheme.Modules.pullbackComp g₀ (𝟙 Y)).inv.app M),
        Iso.inv_hom_id_app, ← Category.assoc, hl, eqToHom_trans]
      simp
    have hnatR := pullback_map_eqToHom_comp_pullbackComp_hom_app g₀ huq.symm M
    rw [Functor.map_comp, Category.assoc, reassoc_of% hnatR, reassoc_of% hinv]
    simp only [eqToHom_trans, eqToHom_refl]
    rfl
  simp only [pullbackCongr_hom_app]
  have heqL : eqToHom (by rw [← Category.assoc, hsf, Category.assoc, hua, Category.comp_id] :
      (Scheme.Modules.pullback g₀).obj M = (Scheme.Modules.pullback (s ≫ f ≫ a)).obj M) =
      eqToHom (by rw [hua, Category.comp_id] :
        (Scheme.Modules.pullback g₀).obj M = (Scheme.Modules.pullback (g₀ ≫ u ≫ a)).obj M) ≫
      eqToHom (by rw [Category.assoc] :
        (Scheme.Modules.pullback (g₀ ≫ u ≫ a)).obj M =
        (Scheme.Modules.pullback ((g₀ ≫ u) ≫ a)).obj M) ≫
      eqToHom (by rw [← Category.assoc, hsf] :
        (Scheme.Modules.pullback ((g₀ ≫ u) ≫ a)).obj M =
        (Scheme.Modules.pullback (s ≫ f ≫ a)).obj M) := by
    simp only [eqToHom_trans]
  have heqR1 : eqToHom (by rw [← Category.assoc, hsf] :
      (Scheme.Modules.pullback (s ≫ f ≫ q)).obj M =
      (Scheme.Modules.pullback ((g₀ ≫ u) ≫ q)).obj M) ≫
      eqToHom (by rw [Category.assoc, huq, Category.comp_id] :
      (Scheme.Modules.pullback ((g₀ ≫ u) ≫ q)).obj M =
      (Scheme.Modules.pullback g₀).obj M) =
      eqToHom (by rw [← Category.assoc, hsf, Category.assoc, huq, Category.comp_id]) :=
    eqToHom_trans _ _
  have heqR2 : eqToHom (by rw [Category.assoc, huq, Category.comp_id] :
      (Scheme.Modules.pullback ((g₀ ≫ u) ≫ q)).obj M =
      (Scheme.Modules.pullback g₀).obj M) =
      eqToHom (by rw [Category.assoc] :
        (Scheme.Modules.pullback ((g₀ ≫ u) ≫ q)).obj M =
        (Scheme.Modules.pullback (g₀ ≫ u ≫ q)).obj M) ≫
      eqToHom (by rw [huq, Category.comp_id] :
        (Scheme.Modules.pullback (g₀ ≫ u ≫ q)).obj M =
        (Scheme.Modules.pullback g₀).obj M) :=
    (eqToHom_trans _ _).symm
  rw [heqL, ← heqR1, heqR2]
  simp only [Category.assoc] at hcomb hluL hluR ⊢
  rw [reassoc_of% hcomb, hmid]
  simp only [Functor.map_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [Functor.map_comp] at hluL
  rw [reassoc_of% hluL]
  rw [Functor.map_comp] at hluR
  simp only [Category.assoc] at hluR
  exact hluR

private lemma cocycle_pullback_s₁ {X₁ X₂ Y : Scheme.{0}}
    {a q : X₁ ⟶ Y} {u : Y ⟶ X₁} {m b r : X₂ ⟶ X₁} {s₁ : X₁ ⟶ X₂}
    (hma : m ≫ a = b ≫ a) (hbq : b ≫ q = r ≫ a) (hmq : m ≫ q = r ≫ q)
    (hua : u ≫ a = 𝟙 Y) (huq : u ≫ q = 𝟙 Y)
    (hs₁_m : s₁ ≫ m = 𝟙 X₁) (hs₁_b : s₁ ≫ b = 𝟙 X₁) (hs₁_r : s₁ ≫ r = q ≫ u)
    {M : Y.Modules}
    (φ : (Scheme.Modules.pullback a).obj M ≅ (Scheme.Modules.pullback q).obj M)
    (hunit :
      (Scheme.Modules.pullbackId Y).inv.app M ≫
        (Scheme.Modules.pullbackCongr hua.symm).hom.app M ≫
        (Scheme.Modules.pullbackComp u a).inv.app M ≫
        (Scheme.Modules.pullback u).map φ.hom ≫
        (Scheme.Modules.pullbackComp u q).hom.app M ≫
        (Scheme.Modules.pullbackCongr huq).hom.app M ≫
        (Scheme.Modules.pullbackId Y).hom.app M = 𝟙 M) :
    let lhsHom := (Scheme.Modules.pullbackComp m a).inv.app M ≫
      (Scheme.Modules.pullback m).map φ.hom ≫
      (Scheme.Modules.pullbackComp m q).hom.app M ≫
      (Scheme.Modules.pullbackCongr hmq).hom.app M
    let rhsHom := (Scheme.Modules.pullbackCongr hma).hom.app M ≫
      (Scheme.Modules.pullbackComp b a).inv.app M ≫
      (Scheme.Modules.pullback b).map φ.hom ≫
      (Scheme.Modules.pullbackComp b q).hom.app M ≫
      (Scheme.Modules.pullbackCongr hbq).hom.app M ≫
      (Scheme.Modules.pullbackComp r a).inv.app M ≫
      (Scheme.Modules.pullback r).map φ.hom ≫
      (Scheme.Modules.pullbackComp r q).hom.app M
    (Scheme.Modules.pullback s₁).map lhsHom = (Scheme.Modules.pullback s₁).map rhsHom := by
  intro lhsHom rhsHom
  have hpre : s₁ ≫ m ≫ a = a := by rw [← Category.assoc, hs₁_m, Category.id_comp]
  have hpost : s₁ ≫ r ≫ q = q := by
    rw [← Category.assoc, hs₁_r, Category.assoc, huq, Category.comp_id]
  rw [← cancel_epi ((Scheme.Modules.pullbackCongr hpre.symm).hom.app M ≫
    (Scheme.Modules.pullbackComp s₁ (m ≫ a)).inv.app M)]
  rw [← cancel_mono ((Scheme.Modules.pullbackComp s₁ (r ≫ q)).hom.app M ≫
    (Scheme.Modules.pullbackCongr hpost).hom.app M)]
  have hL := pullback_cancel_id_conj hs₁_m φ.hom
  have hR1 := pullback_cancel_id_conj hs₁_b φ.hom
  have hR2 := pullback_factor_unit_conj hs₁_r hua huq φ hunit
  have hmq_nat := pullback_map_eqToHom_comp_pullbackComp_hom_app s₁ hmq M
  have hLHS : (Scheme.Modules.pullbackCongr hpre.symm).hom.app M ≫
      (Scheme.Modules.pullbackComp s₁ (m ≫ a)).inv.app M ≫
      (Scheme.Modules.pullback s₁).map lhsHom ≫
      (Scheme.Modules.pullbackComp s₁ (r ≫ q)).hom.app M ≫
      (Scheme.Modules.pullbackCongr hpost).hom.app M = φ.hom := by
    dsimp [lhsHom]
    simp only [Functor.map_comp, Category.assoc, pullbackCongr_hom_app] at hL ⊢
    rw [reassoc_of% hmq_nat]
    simpa only [Category.assoc, eqToHom_trans] using hL
  have hRHS : (Scheme.Modules.pullbackCongr hpre.symm).hom.app M ≫
      (Scheme.Modules.pullbackComp s₁ (m ≫ a)).inv.app M ≫
      (Scheme.Modules.pullback s₁).map rhsHom ≫
      (Scheme.Modules.pullbackComp s₁ (r ≫ q)).hom.app M ≫
      (Scheme.Modules.pullbackCongr hpost).hom.app M = φ.hom := by
    dsimp [rhsHom]
    have hma_nat := pullbackComp_inv_app_comp_pullback_map_eqToHom s₁ hma M
    have hbq_split := pullback_map_eqToHom_eq s₁ hbq M
    have heqSplit : eqToHom (by rw [hbq] :
        (Scheme.Modules.pullback (s₁ ≫ b ≫ q)).obj M =
        (Scheme.Modules.pullback (s₁ ≫ r ≫ a)).obj M) =
        eqToHom (by rw [← Category.assoc, hs₁_b, Category.id_comp]) ≫
        eqToHom (by rw [← Category.assoc, hs₁_r, Category.assoc, hua, Category.comp_id]) :=
      (eqToHom_trans _ _).symm
    simp only [Functor.map_comp, Category.assoc, pullbackCongr_hom_app] at hR1 hR2 ⊢
    rw [reassoc_of% hma_nat, ← Category.assoc (eqToHom _), eqToHom_trans, hbq_split, heqSplit]
    calc _ = (eqToHom (by rw [← Category.assoc, hs₁_b, Category.id_comp]) ≫
            (Scheme.Modules.pullbackComp s₁ (b ≫ a)).inv.app M ≫
            (Scheme.Modules.pullback s₁).map ((Scheme.Modules.pullbackComp b a).inv.app M) ≫
            (Scheme.Modules.pullback s₁).map ((Scheme.Modules.pullback b).map φ.hom) ≫
            (Scheme.Modules.pullback s₁).map ((Scheme.Modules.pullbackComp b q).hom.app M) ≫
            (Scheme.Modules.pullbackComp s₁ (b ≫ q)).hom.app M ≫
            eqToHom (by rw [← Category.assoc, hs₁_b, Category.id_comp])) ≫
          (eqToHom (by rw [← Category.assoc, hs₁_r, Category.assoc, hua, Category.comp_id]) ≫
            (Scheme.Modules.pullbackComp s₁ (r ≫ a)).inv.app M ≫
            (Scheme.Modules.pullback s₁).map ((Scheme.Modules.pullbackComp r a).inv.app M) ≫
            (Scheme.Modules.pullback s₁).map ((Scheme.Modules.pullback r).map φ.hom) ≫
            (Scheme.Modules.pullback s₁).map ((Scheme.Modules.pullbackComp r q).hom.app M) ≫
            (Scheme.Modules.pullbackComp s₁ (r ≫ q)).hom.app M ≫
            eqToHom (by rw [hpost])) := by
          simp only [Category.assoc]
      _ = φ.hom ≫ 𝟙 ((Scheme.Modules.pullback q).obj M) := by rw [hR1, hR2]
      _ = φ.hom := Category.comp_id _
  simpa only [Category.assoc] using hLHS.trans hRHS.symm

private lemma cocycle_pullback_s₂ {X₁ X₂ Y : Scheme.{0}}
    {a q : X₁ ⟶ Y} {u : Y ⟶ X₁} {m b r : X₂ ⟶ X₁} {s₂ : X₁ ⟶ X₂}
    (hma : m ≫ a = b ≫ a) (hbq : b ≫ q = r ≫ a) (hmq : m ≫ q = r ≫ q)
    (hua : u ≫ a = 𝟙 Y) (huq : u ≫ q = 𝟙 Y)
    (hs₂_m : s₂ ≫ m = 𝟙 X₁) (hs₂_b : s₂ ≫ b = a ≫ u) (hs₂_r : s₂ ≫ r = 𝟙 X₁)
    {M : Y.Modules}
    (φ : (Scheme.Modules.pullback a).obj M ≅ (Scheme.Modules.pullback q).obj M)
    (hunit :
      (Scheme.Modules.pullbackId Y).inv.app M ≫
        (Scheme.Modules.pullbackCongr hua.symm).hom.app M ≫
        (Scheme.Modules.pullbackComp u a).inv.app M ≫
        (Scheme.Modules.pullback u).map φ.hom ≫
        (Scheme.Modules.pullbackComp u q).hom.app M ≫
        (Scheme.Modules.pullbackCongr huq).hom.app M ≫
        (Scheme.Modules.pullbackId Y).hom.app M = 𝟙 M) :
    let lhsHom := (Scheme.Modules.pullbackComp m a).inv.app M ≫
      (Scheme.Modules.pullback m).map φ.hom ≫
      (Scheme.Modules.pullbackComp m q).hom.app M ≫
      (Scheme.Modules.pullbackCongr hmq).hom.app M
    let rhsHom := (Scheme.Modules.pullbackCongr hma).hom.app M ≫
      (Scheme.Modules.pullbackComp b a).inv.app M ≫
      (Scheme.Modules.pullback b).map φ.hom ≫
      (Scheme.Modules.pullbackComp b q).hom.app M ≫
      (Scheme.Modules.pullbackCongr hbq).hom.app M ≫
      (Scheme.Modules.pullbackComp r a).inv.app M ≫
      (Scheme.Modules.pullback r).map φ.hom ≫
      (Scheme.Modules.pullbackComp r q).hom.app M
    (Scheme.Modules.pullback s₂).map lhsHom = (Scheme.Modules.pullback s₂).map rhsHom := by
  intro lhsHom rhsHom
  have hpre : s₂ ≫ m ≫ a = a := by rw [← Category.assoc, hs₂_m, Category.id_comp]
  have hpost : s₂ ≫ r ≫ q = q := by rw [← Category.assoc, hs₂_r, Category.id_comp]
  rw [← cancel_epi ((Scheme.Modules.pullbackCongr hpre.symm).hom.app M ≫
    (Scheme.Modules.pullbackComp s₂ (m ≫ a)).inv.app M)]
  rw [← cancel_mono ((Scheme.Modules.pullbackComp s₂ (r ≫ q)).hom.app M ≫
    (Scheme.Modules.pullbackCongr hpost).hom.app M)]
  have hL := pullback_cancel_id_conj hs₂_m φ.hom
  have hR1 := pullback_factor_unit_conj hs₂_b hua huq φ hunit
  have hR2 := pullback_cancel_id_conj hs₂_r φ.hom
  have hmq_nat := pullback_map_eqToHom_comp_pullbackComp_hom_app s₂ hmq M
  have hLHS : (Scheme.Modules.pullbackCongr hpre.symm).hom.app M ≫
      (Scheme.Modules.pullbackComp s₂ (m ≫ a)).inv.app M ≫
      (Scheme.Modules.pullback s₂).map lhsHom ≫
      (Scheme.Modules.pullbackComp s₂ (r ≫ q)).hom.app M ≫
      (Scheme.Modules.pullbackCongr hpost).hom.app M = φ.hom := by
    dsimp [lhsHom]
    simp only [Functor.map_comp, Category.assoc, pullbackCongr_hom_app] at hL ⊢
    rw [reassoc_of% hmq_nat]
    simpa only [Category.assoc, eqToHom_trans] using hL
  have hRHS : (Scheme.Modules.pullbackCongr hpre.symm).hom.app M ≫
      (Scheme.Modules.pullbackComp s₂ (m ≫ a)).inv.app M ≫
      (Scheme.Modules.pullback s₂).map rhsHom ≫
      (Scheme.Modules.pullbackComp s₂ (r ≫ q)).hom.app M ≫
      (Scheme.Modules.pullbackCongr hpost).hom.app M = φ.hom := by
    dsimp [rhsHom]
    have hma_nat := pullbackComp_inv_app_comp_pullback_map_eqToHom s₂ hma M
    have hbq_split := pullback_map_eqToHom_eq s₂ hbq M
    have heqSplit : eqToHom (by rw [hbq] :
        (Scheme.Modules.pullback (s₂ ≫ b ≫ q)).obj M =
        (Scheme.Modules.pullback (s₂ ≫ r ≫ a)).obj M) =
        eqToHom (by rw [← Category.assoc, hs₂_b, Category.assoc, huq, Category.comp_id]) ≫
        eqToHom (by rw [← Category.assoc, hs₂_r, Category.id_comp]) :=
      (eqToHom_trans _ _).symm
    simp only [Functor.map_comp, Category.assoc, pullbackCongr_hom_app] at hR1 hR2 ⊢
    rw [reassoc_of% hma_nat, ← Category.assoc (eqToHom _), eqToHom_trans, hbq_split, heqSplit]
    calc _ = (eqToHom (by rw [← Category.assoc, hs₂_b, Category.assoc, hua, Category.comp_id]) ≫
            (Scheme.Modules.pullbackComp s₂ (b ≫ a)).inv.app M ≫
            (Scheme.Modules.pullback s₂).map ((Scheme.Modules.pullbackComp b a).inv.app M) ≫
            (Scheme.Modules.pullback s₂).map ((Scheme.Modules.pullback b).map φ.hom) ≫
            (Scheme.Modules.pullback s₂).map ((Scheme.Modules.pullbackComp b q).hom.app M) ≫
            (Scheme.Modules.pullbackComp s₂ (b ≫ q)).hom.app M ≫
            eqToHom (by rw [← Category.assoc, hs₂_b, Category.assoc, huq, Category.comp_id])) ≫
          (eqToHom (by rw [← Category.assoc, hs₂_r, Category.id_comp]) ≫
            (Scheme.Modules.pullbackComp s₂ (r ≫ a)).inv.app M ≫
            (Scheme.Modules.pullback s₂).map ((Scheme.Modules.pullbackComp r a).inv.app M) ≫
            (Scheme.Modules.pullback s₂).map ((Scheme.Modules.pullback r).map φ.hom) ≫
            (Scheme.Modules.pullback s₂).map ((Scheme.Modules.pullbackComp r q).hom.app M) ≫
            (Scheme.Modules.pullbackComp s₂ (r ≫ q)).hom.app M ≫
            eqToHom (by rw [hpost])) := by
          simp only [Category.assoc]
      _ = 𝟙 ((Scheme.Modules.pullback a).obj M) ≫ φ.hom := by rw [hR1, hR2]
      _ = φ.hom := Category.id_comp _
  simpa only [Category.assoc] using hLHS.trans hRHS.symm

private noncomputable def unitSectionDefectIso {T Y : Scheme.{0}} {a q : T ⟶ Y} {u : Y ⟶ T}
    (hua : u ≫ a = 𝟙 Y) (huq : u ≫ q = 𝟙 Y) {M : Y.Modules}
    (φ₀ : (Scheme.Modules.pullback a).obj M ≅ (Scheme.Modules.pullback q).obj M) :
    M ≅ M :=
  ((Scheme.Modules.pullbackId Y).symm.app M) ≪≫
    ((Scheme.Modules.pullbackCongr hua.symm).app M) ≪≫
    ((Scheme.Modules.pullbackComp u a).symm.app M) ≪≫
    (Scheme.Modules.pullback u).mapIso φ₀ ≪≫
    ((Scheme.Modules.pullbackComp u q).app M) ≪≫
    ((Scheme.Modules.pullbackCongr huq).app M) ≪≫
    ((Scheme.Modules.pullbackId Y).app M)

private lemma unitSectionDefectIso_hom {T Y : Scheme.{0}} {a q : T ⟶ Y} {u : Y ⟶ T}
    (hua : u ≫ a = 𝟙 Y) (huq : u ≫ q = 𝟙 Y) {M : Y.Modules}
    (φ₀ : (Scheme.Modules.pullback a).obj M ≅ (Scheme.Modules.pullback q).obj M) :
    (unitSectionDefectIso hua huq φ₀).hom =
      (Scheme.Modules.pullbackId Y).inv.app M ≫
        (Scheme.Modules.pullbackCongr hua.symm).hom.app M ≫
        (Scheme.Modules.pullbackComp u a).inv.app M ≫
        (Scheme.Modules.pullback u).map φ₀.hom ≫
        (Scheme.Modules.pullbackComp u q).hom.app M ≫
        (Scheme.Modules.pullbackCongr huq).hom.app M ≫
        (Scheme.Modules.pullbackId Y).hom.app M :=
  rfl

private noncomputable def normalizeUnitIso {T Y : Scheme.{0}} {a q : T ⟶ Y} {u : Y ⟶ T}
    (hua : u ≫ a = 𝟙 Y) (huq : u ≫ q = 𝟙 Y) {M : Y.Modules}
    (φ₀ : (Scheme.Modules.pullback a).obj M ≅ (Scheme.Modules.pullback q).obj M) :
    (Scheme.Modules.pullback a).obj M ≅ (Scheme.Modules.pullback q).obj M :=
  φ₀ ≪≫ (Scheme.Modules.pullback q).mapIso (unitSectionDefectIso hua huq φ₀).symm

private lemma normalizeUnitIso_hom {T Y : Scheme.{0}} {a q : T ⟶ Y} {u : Y ⟶ T}
    (hua : u ≫ a = 𝟙 Y) (huq : u ≫ q = 𝟙 Y) {M : Y.Modules}
    (φ₀ : (Scheme.Modules.pullback a).obj M ≅ (Scheme.Modules.pullback q).obj M) :
    (normalizeUnitIso hua huq φ₀).hom =
      φ₀.hom ≫ (Scheme.Modules.pullback q).map (unitSectionDefectIso hua huq φ₀).inv :=
  rfl

private lemma normalizeUnitIso_unit {T Y : Scheme.{0}} {a q : T ⟶ Y} {u : Y ⟶ T}
    (hua : u ≫ a = 𝟙 Y) (huq : u ≫ q = 𝟙 Y) {M : Y.Modules}
    (φ₀ : (Scheme.Modules.pullback a).obj M ≅ (Scheme.Modules.pullback q).obj M) :
    (Scheme.Modules.pullbackId Y).inv.app M ≫
      (Scheme.Modules.pullbackCongr hua.symm).hom.app M ≫
      (Scheme.Modules.pullbackComp u a).inv.app M ≫
      (Scheme.Modules.pullback u).map (normalizeUnitIso hua huq φ₀).hom ≫
      (Scheme.Modules.pullbackComp u q).hom.app M ≫
      (Scheme.Modules.pullbackCongr huq).hom.app M ≫
      (Scheme.Modules.pullbackId Y).hom.app M = 𝟙 M := by
  let ψ := unitSectionDefectIso hua huq φ₀
  rw [normalizeUnitIso_hom, Functor.map_comp]
  have hnat1 := (Scheme.Modules.pullbackComp u q).hom.naturality ψ.inv
  have hnat2 := (Scheme.Modules.pullbackCongr huq).hom.naturality ψ.inv
  have hnat3 := (Scheme.Modules.pullbackId Y).hom.naturality ψ.inv
  dsimp only [Functor.comp_map, Functor.id_map] at hnat1 hnat2 hnat3
  simp only [Category.assoc]
  rw [← Category.assoc ((Scheme.Modules.pullback u).map ((Scheme.Modules.pullback q).map ψ.inv)),
    hnat1]
  simp only [Category.assoc]
  rw [← Category.assoc ((Scheme.Modules.pullback (u ≫ q)).map ψ.inv), hnat2]
  simp only [Category.assoc, hnat3]
  rw [← Category.assoc _ _ ψ.inv, ← Category.assoc _ _ ψ.inv, ← Category.assoc _ _ ψ.inv,
    ← Category.assoc _ _ ψ.inv, ← Category.assoc _ _ ψ.inv, ← Category.assoc _ _ ψ.inv,
    ← unitSectionDefectIso_hom hua huq φ₀]
  exact ψ.hom_inv_id

private lemma pullback_unit_eq_one_of_map_eq {X₁ X₂ : Scheme.{0}} (s : X₁ ⟶ X₂)
    {M N : X₂.Modules} [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X₂ N]
    (f g : M ≅ N)
    (hmap : (Scheme.Modules.pullback s).map f.hom = (Scheme.Modules.pullback s).map g.hom) :
    s.appTop ((Scheme.Modules.unitsGlobalSectionsMulEquivAut N).symm
      (CategoryTheory.Aut.of (g.symm ≪≫ f))).val = 1 := by
  let aut : Aut N := CategoryTheory.Aut.of (g.symm ≪≫ f)
  let w : Γ(X₂, ⊤)ˣ := (Scheme.Modules.unitsGlobalSectionsMulEquivAut N).symm aut
  have hw_eq : N.globalSectionsSmul w.val = aut.asIso.hom :=
    Scheme.Modules.globalSectionsSmul_unitsGlobalSectionsMulEquivAut_symm N aut
  have hact : ((Scheme.Modules.pullback s).obj N).globalSectionsSmul (s.appTop w.val) = 𝟙 _ := by
    rw [← Scheme.Modules.pullback_map_globalSectionsSmul, hw_eq]
    change (Scheme.Modules.pullback s).map (g.inv ≫ f.hom) = 𝟙 _
    rw [Functor.map_comp, hmap, ← Functor.map_comp, Iso.inv_hom_id,
      (Scheme.Modules.pullback s).map_id]
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X₁
      ((Scheme.Modules.pullback s).obj N) :=
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback s N
  suffices hw1 : Units.map s.appTop.hom.toMonoidHom w = 1 from
    (congrArg Units.val hw1 : (Units.map s.appTop.hom.toMonoidHom w).val = (1 : Γ(X₁, ⊤)ˣ).val)
  apply (Scheme.Modules.unitsGlobalSectionsMulEquivAut
    ((Scheme.Modules.pullback s).obj N)).injective
  apply Aut.ext
  apply Iso.ext
  rw [Scheme.Modules.unitsGlobalSectionsMulEquivAut_apply_hom,
    Scheme.Modules.unitsGlobalSectionsMulEquivAut_apply_hom]
  simpa [Units.coe_map, Scheme.Modules.globalSectionsSmul_one] using hact

private lemma cocycle_eq_of_sections {X₁ X₂ Y : Scheme.{0}}
    {a q : X₁ ⟶ Y} {u : Y ⟶ X₁} {m b r : X₂ ⟶ X₁} {s₁ s₂ : X₁ ⟶ X₂}
    (hma : m ≫ a = b ≫ a) (hbq : b ≫ q = r ≫ a) (hmq : m ≫ q = r ≫ q)
    (hua : u ≫ a = 𝟙 Y) (huq : u ≫ q = 𝟙 Y)
    (hs₁_m : s₁ ≫ m = 𝟙 X₁) (hs₁_b : s₁ ≫ b = 𝟙 X₁) (hs₁_r : s₁ ≫ r = q ≫ u)
    (hs₂_m : s₂ ≫ m = 𝟙 X₁) (hs₂_b : s₂ ≫ b = a ≫ u) (hs₂_r : s₂ ≫ r = 𝟙 X₁)
    {M : Y.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X₂ ((Scheme.Modules.pullback (r ≫ q)).obj M)]
    (φ : (Scheme.Modules.pullback a).obj M ≅ (Scheme.Modules.pullback q).obj M)
    (hunit :
      (Scheme.Modules.pullbackId Y).inv.app M ≫
        (Scheme.Modules.pullbackCongr hua.symm).hom.app M ≫
        (Scheme.Modules.pullbackComp u a).inv.app M ≫
        (Scheme.Modules.pullback u).map φ.hom ≫
        (Scheme.Modules.pullbackComp u q).hom.app M ≫
        (Scheme.Modules.pullbackCongr huq).hom.app M ≫
        (Scheme.Modules.pullbackId Y).hom.app M = 𝟙 M)
    (hkill : ∀ w : Γ(X₂, ⊤)ˣ, s₁.appTop w.val = 1 → s₂.appTop w.val = 1 → w = 1) :
    (Scheme.Modules.pullbackComp m a).inv.app M ≫
      (Scheme.Modules.pullback m).map φ.hom ≫
      (Scheme.Modules.pullbackComp m q).hom.app M ≫
      (Scheme.Modules.pullbackCongr hmq).hom.app M =
    (Scheme.Modules.pullbackCongr hma).hom.app M ≫
      (Scheme.Modules.pullbackComp b a).inv.app M ≫
      (Scheme.Modules.pullback b).map φ.hom ≫
      (Scheme.Modules.pullbackComp b q).hom.app M ≫
      (Scheme.Modules.pullbackCongr hbq).hom.app M ≫
      (Scheme.Modules.pullbackComp r a).inv.app M ≫
      (Scheme.Modules.pullback r).map φ.hom ≫
      (Scheme.Modules.pullbackComp r q).hom.app M := by
  let lhsIso : (Scheme.Modules.pullback (m ≫ a)).obj M ≅
      (Scheme.Modules.pullback (r ≫ q)).obj M :=
    ((Scheme.Modules.pullbackComp m a).symm.app M) ≪≫
      ((Scheme.Modules.pullback m).mapIso φ ≪≫
      (((Scheme.Modules.pullbackComp m q).app M) ≪≫
      ((Scheme.Modules.pullbackCongr hmq).app M)))
  let rhsIso : (Scheme.Modules.pullback (m ≫ a)).obj M ≅
      (Scheme.Modules.pullback (r ≫ q)).obj M :=
    ((Scheme.Modules.pullbackCongr hma).app M) ≪≫
      (((Scheme.Modules.pullbackComp b a).symm.app M) ≪≫
      ((Scheme.Modules.pullback b).mapIso φ ≪≫
      (((Scheme.Modules.pullbackComp b q).app M) ≪≫
      (((Scheme.Modules.pullbackCongr hbq).app M) ≪≫
      (((Scheme.Modules.pullbackComp r a).symm.app M) ≪≫
      ((Scheme.Modules.pullback r).mapIso φ ≪≫
      ((Scheme.Modules.pullbackComp r q).app M)))))))
  let M₂ : X₂.Modules := (Scheme.Modules.pullback (r ≫ q)).obj M
  let aut : Aut M₂ := CategoryTheory.Aut.of (rhsIso.symm ≪≫ lhsIso)
  let w : Γ(X₂, ⊤)ˣ := (Scheme.Modules.unitsGlobalSectionsMulEquivAut M₂).symm aut
  have hw_eq : M₂.globalSectionsSmul w.val = aut.asIso.hom :=
    Scheme.Modules.globalSectionsSmul_unitsGlobalSectionsMulEquivAut_symm M₂ aut
  have hs₁_app : s₁.appTop w.val = 1 :=
    pullback_unit_eq_one_of_map_eq s₁ lhsIso rhsIso
      (cocycle_pullback_s₁ hma hbq hmq hua huq hs₁_m hs₁_b hs₁_r φ hunit)
  have hs₂_app : s₂.appTop w.val = 1 :=
    pullback_unit_eq_one_of_map_eq s₂ lhsIso rhsIso
      (cocycle_pullback_s₂ hma hbq hmq hua huq hs₂_m hs₂_b hs₂_r φ hunit)
  have hw_one : w = 1 := hkill w hs₁_app hs₂_app
  have h1 : M₂.globalSectionsSmul w.val = 𝟙 M₂ := by
    rw [hw_one, Units.val_one, Scheme.Modules.globalSectionsSmul_one]
  rw [hw_eq] at h1
  change rhsIso.inv ≫ lhsIso.hom = 𝟙 M₂ at h1
  calc lhsIso.hom = rhsIso.hom ≫ rhsIso.inv ≫ lhsIso.hom := by simp
    _ = rhsIso.hom ≫ 𝟙 M₂ := by rw [h1]
    _ = rhsIso.hom := Category.comp_id _

private lemma globalSections_torusProd_Y_unit_eq_one (Y : SmoothProjectiveComplexVariety)
    (w : Γ((((T₁).X ⊗ (T₁).X) ⊗ Over.mk Y.structureMap).left, ⊤)ˣ)
    (hw1 : ((((ρ_ (T₁).X).inv ≫ ((T₁).X ◁ η[(T₁).X])) ▷ Over.mk Y.structureMap).left).appTop w.val = 1)
    (hw2 : ((((λ_ (T₁).X).inv ≫ (η[(T₁).X] ▷ (T₁).X)) ▷ Over.mk Y.structureMap).left).appTop w.val = 1) :
    w = 1 := by
  let _ : Y.scheme.Over Sℂ := ⟨Y.structureMap⟩
  have hAffT : IsAffine (T₁).X.left := by
    rw [TauCeti.DiagonalizableGroup.groupScheme_X_left]
    infer_instance
  have hAffTT : IsAffine ((T₁).X ⊗ (T₁).X).left :=
    IsAffine.of_isIso (overTensorLeftIsoPullback (T₁).X (T₁).X).hom
  have : CompactSpace ((T₁).X ⊗ (T₁).X).left := inferInstance
  have : QuasiSeparatedSpace ((T₁).X ⊗ (T₁).X).left := inferInstance
  have : CompactSpace (T₁).X.left := inferInstance
  have : QuasiSeparatedSpace (T₁).X.left := inferInstance
  let i₁ : (T₁).X ⟶ (T₁).X ⊗ (T₁).X := (ρ_ (T₁).X).inv ≫ ((T₁).X ◁ η[(T₁).X])
  let i₂ : (T₁).X ⟶ (T₁).X ⊗ (T₁).X := (λ_ (T₁).X).inv ≫ (η[(T₁).X] ▷ (T₁).X)
  let s₁ : (T₁).X ⊗ Over.mk Y.structureMap ⟶ ((T₁).X ⊗ (T₁).X) ⊗ Over.mk Y.structureMap :=
    i₁ ▷ Over.mk Y.structureMap
  let s₂ : (T₁).X ⊗ Over.mk Y.structureMap ⟶ ((T₁).X ⊗ (T₁).X) ⊗ Over.mk Y.structureMap :=
    i₂ ▷ Over.mk Y.structureMap
  let pTT := (Over.forget Sℂ).map (fst ((T₁).X ⊗ (T₁).X) (Over.mk Y.structureMap))
  have hpTT_iso : IsIso pTT.appTop :=
    pullback_projection_appTop_isIso Y ((T₁).X ⊗ (T₁).X).hom
  let pT := (Over.forget Sℂ).map (fst (T₁).X (Over.mk Y.structureMap))
  have hpT_iso : IsIso pT.appTop :=
    pullback_projection_appTop_isIso Y (T₁).X.hom
  let pTTIso : Γ(((T₁).X ⊗ (T₁).X).left, ⊤) ≅
      Γ((((T₁).X ⊗ (T₁).X) ⊗ Over.mk Y.structureMap).left, ⊤) :=
    asIso pTT.appTop
  let wTT : Γ(((T₁).X ⊗ (T₁).X).left, ⊤)ˣ :=
    (Units.mapEquiv pTTIso.commRingCatIsoToRingEquiv.toMulEquiv).symm w
  have hwTT_val : pTT.appTop wTT.val = w.val :=
    congrArg Units.val ((Units.mapEquiv pTTIso.commRingCatIsoToRingEquiv.toMulEquiv).apply_symm_apply w)
  have hwTT_1 : i₁.left.appTop wTT.val = 1 := by
    apply ConcreteCategory.injective_of_mono_of_preservesPullback pT.appTop
    rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop]
    have hcomm : pT ≫ i₁.left = s₁.left ≫ pTT := by
      change (fst (T₁).X (Over.mk Y.structureMap) ≫ i₁).left =
        (s₁ ≫ fst ((T₁).X ⊗ (T₁).X) (Over.mk Y.structureMap)).left
      congr 1
      dsimp [s₁]
      simp [whiskerRight_fst]
    rw [hcomm, Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply]
    change s₁.left.appTop (pTT.appTop wTT.val) = pT.appTop 1
    rw [hwTT_val, hw1, map_one]
  have hwTT_2 : i₂.left.appTop wTT.val = 1 := by
    apply ConcreteCategory.injective_of_mono_of_preservesPullback pT.appTop
    rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop]
    have hcomm : pT ≫ i₂.left = s₂.left ≫ pTT := by
      change (fst (T₁).X (Over.mk Y.structureMap) ≫ i₂).left =
        (s₂ ≫ fst ((T₁).X ⊗ (T₁).X) (Over.mk Y.structureMap)).left
      congr 1
      dsimp [s₂]
      simp [whiskerRight_fst]
    rw [hcomm, Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply]
    change s₂.left.appTop (pTT.appTop wTT.val) = pT.appTop 1
    rw [hwTT_val, hw2, map_one]
  have hwTT_eq_one : wTT = 1 := globalSections_torusProd_unit_eq_one_of_sections hwTT_1 hwTT_2
  apply Units.ext
  rw [← hwTT_val, hwTT_eq_one]
  simp

private lemma torus_cocycle_s₁_m (X : Over Sℂ) :
    (((((ρ_ (T₁).X).inv ≫ ((T₁).X ◁ η[(T₁).X])) ▷ X).left) ≫
      (Over.forget Sℂ).map (μ[(T₁).X] ▷ X)) = 𝟙 ((T₁).X ⊗ X).left := by
  have hOver : (((ρ_ (T₁).X).inv ≫ ((T₁).X ◁ η[(T₁).X])) ▷ X) ≫ (μ[(T₁).X] ▷ X) =
      𝟙 ((T₁).X ⊗ X) := by
    rw [← comp_whiskerRight, Category.assoc, MonObj.mul_one]
    simp
  exact congrArg (Over.forget Sℂ).map hOver

private lemma torus_cocycle_s₂_m (X : Over Sℂ) :
    (((((λ_ (T₁).X).inv ≫ (η[(T₁).X] ▷ (T₁).X)) ▷ X).left) ≫
      (Over.forget Sℂ).map (μ[(T₁).X] ▷ X)) = 𝟙 ((T₁).X ⊗ X).left := by
  have hOver : (((λ_ (T₁).X).inv ≫ (η[(T₁).X] ▷ (T₁).X)) ▷ X) ≫ (μ[(T₁).X] ▷ X) =
      𝟙 ((T₁).X ⊗ X) := by
    rw [← comp_whiskerRight, Category.assoc, MonObj.one_mul]
    simp
  exact congrArg (Over.forget Sℂ).map hOver

private lemma torus_cocycle_s₁_assoc_snd (X : Over Sℂ) :
    (((ρ_ (T₁).X).inv ≫ ((T₁).X ◁ η[(T₁).X])) ▷ X) ≫
      (α_ (T₁).X (T₁).X X).hom ≫ snd (T₁).X ((T₁).X ⊗ X) =
      snd (T₁).X X ≫ ((λ_ X).inv ≫ (η[(T₁).X] ▷ X)) := by
  apply hom_ext
  · simp only [Category.assoc, associator_hom_snd_fst]
    have h1 : ((ρ_ (T₁).X).inv ≫ ((T₁).X ◁ η[(T₁).X])) ≫ snd (T₁).X (T₁).X =
        toUnit (T₁).X ≫ η[(T₁).X] := by
      rw [Category.assoc, whiskerLeft_snd, ← Category.assoc]
      congr 1
      exact SemiCartesianMonoidalCategory.toUnit_unique _ _
    have h2 : ((λ_ X).inv ≫ (η[(T₁).X] ▷ X)) ≫ fst (T₁).X X = toUnit X ≫ η[(T₁).X] := by
      rw [Category.assoc, whiskerRight_fst, ← Category.assoc]
      congr 1
      exact SemiCartesianMonoidalCategory.toUnit_unique _ _
    rw [whiskerRight_fst_assoc, h1, ← Category.assoc ((λ_ X).inv) (η[(T₁).X] ▷ X), h2,
      ← Category.assoc, ← Category.assoc]
    congr 1
    exact SemiCartesianMonoidalCategory.toUnit_unique _ _
  · simp [whiskerRight_snd]

private lemma torus_cocycle_s₁_b (X : Over Sℂ) [ModObj (T₁).X X] :
    (((((ρ_ (T₁).X).inv ≫ ((T₁).X ◁ η[(T₁).X])) ▷ X).left) ≫
      (Over.forget Sℂ).map ((α_ (T₁).X (T₁).X X).hom ≫
        ((T₁).X ◁ ModObj.smul (M := (T₁).X) (X := X)))) = 𝟙 ((T₁).X ⊗ X).left := by
  have hu_smul : ((λ_ X).inv ≫ (η[(T₁).X] ▷ X)) ≫ ModObj.smul (M := (T₁).X) (X := X) = 𝟙 X := by
    rw [Category.assoc, ModObj.one_smul_self, Iso.inv_hom_id]
  have hOver : (((ρ_ (T₁).X).inv ≫ ((T₁).X ◁ η[(T₁).X])) ▷ X) ≫
      (α_ (T₁).X (T₁).X X).hom ≫ ((T₁).X ◁ ModObj.smul (M := (T₁).X) (X := X)) =
      𝟙 ((T₁).X ⊗ X) := by
    apply hom_ext
    · simp
    · rw [Category.assoc, Category.assoc, whiskerLeft_snd,
        reassoc_of% torus_cocycle_s₁_assoc_snd X,
        ← Category.assoc ((λ_ X).inv) (η[(T₁).X] ▷ X), hu_smul]
      simp
  exact congrArg (Over.forget Sℂ).map hOver

private lemma torus_cocycle_s₂_r (X : Over Sℂ) :
    (((λ_ (T₁).X).inv ≫ (η[(T₁).X] ▷ (T₁).X)) ▷ X) ≫
      (α_ (T₁).X (T₁).X X).hom ≫ snd (T₁).X ((T₁).X ⊗ X) = 𝟙 ((T₁).X ⊗ X) := by
  apply hom_ext <;> simp

private lemma torus_cocycle_s₂_b (X : Over Sℂ) [ModObj (T₁).X X] :
    (((((λ_ (T₁).X).inv ≫ (η[(T₁).X] ▷ (T₁).X)) ▷ X).left) ≫
      (Over.forget Sℂ).map ((α_ (T₁).X (T₁).X X).hom ≫
        ((T₁).X ◁ ModObj.smul (M := (T₁).X) (X := X)))) =
      (Over.forget Sℂ).map (ModObj.smul (M := (T₁).X) (X := X)) ≫
        (Over.forget Sℂ).map ((λ_ X).inv ≫ (η[(T₁).X] ▷ X)) := by
  have hu_snd : ((λ_ X).inv ≫ (η[(T₁).X] ▷ X)) ≫ snd (T₁).X X = 𝟙 X := by
    rw [Category.assoc, whiskerRight_snd, leftUnitor_inv_snd]
  have hOver : (((λ_ (T₁).X).inv ≫ (η[(T₁).X] ▷ (T₁).X)) ▷ X) ≫
      (α_ (T₁).X (T₁).X X).hom ≫ ((T₁).X ◁ ModObj.smul (M := (T₁).X) (X := X)) =
      ModObj.smul (M := (T₁).X) (X := X) ≫ ((λ_ X).inv ≫ (η[(T₁).X] ▷ X)) := by
    apply hom_ext
    · simp only [Category.assoc, whiskerLeft_fst, associator_hom_fst]
      have hf1 : ((λ_ (T₁).X).inv ≫ (η[(T₁).X] ▷ (T₁).X)) ≫ fst (T₁).X (T₁).X =
          toUnit (T₁).X ≫ η[(T₁).X] := by
        rw [Category.assoc, whiskerRight_fst, ← Category.assoc]
        congr 1
        exact SemiCartesianMonoidalCategory.toUnit_unique _ _
      have hf2 : ((λ_ X).inv ≫ (η[(T₁).X] ▷ X)) ≫ fst (T₁).X X = toUnit X ≫ η[(T₁).X] := by
        rw [Category.assoc, whiskerRight_fst, ← Category.assoc]
        congr 1
        exact SemiCartesianMonoidalCategory.toUnit_unique _ _
      rw [whiskerRight_fst_assoc, hf1, ← Category.assoc ((λ_ X).inv) (η[(T₁).X] ▷ X), hf2,
        ← Category.assoc, ← Category.assoc]
      congr 1
      exact SemiCartesianMonoidalCategory.toUnit_unique _ _
    · rw [Category.assoc, Category.assoc, whiskerLeft_snd,
        reassoc_of% torus_cocycle_s₂_r X, Category.assoc, hu_snd, Category.comp_id]
  exact congrArg (Over.forget Sℂ).map hOver

private lemma invertible_isCoherent {X : Scheme.{0}} [IsLocallyNoetherian X]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X) :
    _root_.SheafOfModules.IsCoherent L.obj := by
  have : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) L.obj := L.property
  let t := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj
  have : _root_.SheafOfModules.IsCoherent (_root_.SheafOfModules.unit X.ringCatSheaf) :=
    X.isCoherent_unit
  have hunitOver (U : X.Opens) :
      _root_.SheafOfModules.IsCoherent (_root_.SheafOfModules.unit (X.ringCatSheaf.over U)) :=
    _root_.SheafOfModules.IsCoherent.over (_root_.SheafOfModules.unit X.ringCatSheaf) U
  have hOver : ∀ i : t.I, _root_.SheafOfModules.IsCoherent
      (R := X.ringCatSheaf.over (t.X i)) (L.obj.over (t.X i)) := fun i => by
    have := hunitOver (t.X i)
    exact _root_.SheafOfModules.IsCoherent.of_iso
      ((TauCeti.SheafOfModules.freePUnitIsoUnit (X.ringCatSheaf.over (t.X i))).symm ≪≫ t.iso i)
  exact _root_.SheafOfModules.IsCoherent.of_coversTop L.obj t.X t.coversTop

private lemma torus_cocycle_s₁_r (X : Over Sℂ) :
    (((((ρ_ (T₁).X).inv ≫ ((T₁).X ◁ η[(T₁).X])) ▷ X).left) ≫
      (Over.forget Sℂ).map ((α_ (T₁).X (T₁).X X).hom ≫ snd (T₁).X ((T₁).X ⊗ X))) =
      (Over.forget Sℂ).map (snd (T₁).X X) ≫
        (Over.forget Sℂ).map ((λ_ X).inv ≫ (η[(T₁).X] ▷ X)) :=
  congrArg (Over.forget Sℂ).map (torus_cocycle_s₁_assoc_snd X)

private lemma torus_cocycle_s₂_r_left (X : Over Sℂ) :
    (((((λ_ (T₁).X).inv ≫ (η[(T₁).X] ▷ (T₁).X)) ▷ X).left) ≫
      (Over.forget Sℂ).map ((α_ (T₁).X (T₁).X X).hom ≫ snd (T₁).X ((T₁).X ⊗ X))) =
      𝟙 ((T₁).X ⊗ X).left :=
  (congrArg (Over.forget Sℂ).map (torus_cocycle_s₂_r X)).trans ((Over.forget Sℂ).map_id _)

private lemma exists_normalized_torus_iso (Y : SmoothProjectiveComplexVariety)
    [ModObj (T₁).X (Over.mk Y.structureMap)] (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (φ₀ : (Scheme.Modules.pullback ((Over.forget Sℂ).map
        (ModObj.smul (M := (T₁).X) (X := Over.mk Y.structureMap)))).obj L.obj ≅
      (Scheme.Modules.pullback ((Over.forget Sℂ).map
        (snd (T₁).X (Over.mk Y.structureMap)))).obj L.obj) :
    let a := (Over.forget Sℂ).map (ModObj.smul (M := (T₁).X) (X := Over.mk Y.structureMap))
    let q := (Over.forget Sℂ).map (snd (T₁).X (Over.mk Y.structureMap))
    let u := (Over.forget Sℂ).map
      ((λ_ (Over.mk Y.structureMap)).inv ≫ (η[(T₁).X] ▷ (Over.mk Y.structureMap)))
    let hua : u ≫ a = 𝟙 Y.scheme := by
      change ((((λ_ (Over.mk Y.structureMap)).inv ≫ (η[(T₁).X] ▷ Over.mk Y.structureMap)) ≫
          ModObj.smul (M := (T₁).X) (X := Over.mk Y.structureMap)).left) = 𝟙 Y.scheme
      rw [Category.assoc, ModObj.one_smul_self, Iso.inv_hom_id]
      rfl
    let huq : u ≫ q = 𝟙 Y.scheme := by
      change ((((λ_ (Over.mk Y.structureMap)).inv ≫ (η[(T₁).X] ▷ Over.mk Y.structureMap)) ≫
        snd (T₁).X (Over.mk Y.structureMap)).left) = 𝟙 Y.scheme
      rw [Category.assoc, whiskerRight_snd, leftUnitor_inv_snd]
      rfl
    ∃ φ : (Scheme.Modules.pullback a).obj L.obj ≅ (Scheme.Modules.pullback q).obj L.obj,
      (Scheme.Modules.pullbackId Y.scheme).inv.app L.obj ≫
        (Scheme.Modules.pullbackCongr hua.symm).hom.app L.obj ≫
        (Scheme.Modules.pullbackComp u a).inv.app L.obj ≫
        (Scheme.Modules.pullback u).map φ.hom ≫
        (Scheme.Modules.pullbackComp u q).hom.app L.obj ≫
        (Scheme.Modules.pullbackCongr huq).hom.app L.obj ≫
        (Scheme.Modules.pullbackId Y.scheme).hom.app L.obj = 𝟙 L.obj := by
  intro a q u hua huq
  exact ⟨normalizeUnitIso hua huq φ₀, normalizeUnitIso_unit hua huq φ₀⟩

private lemma torus_cocycle_holds (Y : SmoothProjectiveComplexVariety)
    [ModObj (T₁).X (Over.mk Y.structureMap)] (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (φ : (Scheme.Modules.pullback ((Over.forget Sℂ).map
        (ModObj.smul (M := (T₁).X) (X := Over.mk Y.structureMap)))).obj L.obj ≅
      (Scheme.Modules.pullback ((Over.forget Sℂ).map
        (snd (T₁).X (Over.mk Y.structureMap)))).obj L.obj)
    (hunit :
      let a := (Over.forget Sℂ).map (ModObj.smul (M := (T₁).X) (X := Over.mk Y.structureMap))
      let q := (Over.forget Sℂ).map (snd (T₁).X (Over.mk Y.structureMap))
      let u := (Over.forget Sℂ).map
        ((λ_ (Over.mk Y.structureMap)).inv ≫ (η[(T₁).X] ▷ (Over.mk Y.structureMap)))
      let hua : u ≫ a = 𝟙 Y.scheme := by
        change ((((λ_ (Over.mk Y.structureMap)).inv ≫ (η[(T₁).X] ▷ Over.mk Y.structureMap)) ≫
            ModObj.smul (M := (T₁).X) (X := Over.mk Y.structureMap)).left) = 𝟙 Y.scheme
        rw [Category.assoc, ModObj.one_smul_self, Iso.inv_hom_id]
        rfl
      let huq : u ≫ q = 𝟙 Y.scheme := by
        change ((((λ_ (Over.mk Y.structureMap)).inv ≫ (η[(T₁).X] ▷ Over.mk Y.structureMap)) ≫
          snd (T₁).X (Over.mk Y.structureMap)).left) = 𝟙 Y.scheme
        rw [Category.assoc, whiskerRight_snd, leftUnitor_inv_snd]
        rfl
      (Scheme.Modules.pullbackId Y.scheme).inv.app L.obj ≫
        (Scheme.Modules.pullbackCongr hua.symm).hom.app L.obj ≫
        (Scheme.Modules.pullbackComp u a).inv.app L.obj ≫
        (Scheme.Modules.pullback u).map φ.hom ≫
        (Scheme.Modules.pullbackComp u q).hom.app L.obj ≫
        (Scheme.Modules.pullbackCongr huq).hom.app L.obj ≫
        (Scheme.Modules.pullbackId Y.scheme).hom.app L.obj = 𝟙 L.obj) :
    let a := (Over.forget Sℂ).map (ModObj.smul (M := (T₁).X) (X := Over.mk Y.structureMap))
    let q := (Over.forget Sℂ).map (snd (T₁).X (Over.mk Y.structureMap))
    let m := (Over.forget Sℂ).map (μ[(T₁).X] ▷ Over.mk Y.structureMap)
    let b := (Over.forget Sℂ).map
      ((α_ (T₁).X (T₁).X (Over.mk Y.structureMap)).hom ≫
        ((T₁).X ◁ ModObj.smul (M := (T₁).X) (X := Over.mk Y.structureMap)))
    let r := (Over.forget Sℂ).map ((α_ (T₁).X (T₁).X (Over.mk Y.structureMap)).hom ≫
      snd (T₁).X ((T₁).X ⊗ (Over.mk Y.structureMap)))
    ∀ (hma : m ≫ a = b ≫ a) (hbq : b ≫ q = r ≫ a) (hmq : m ≫ q = r ≫ q),
    (Scheme.Modules.pullbackComp m a).inv.app L.obj ≫
      (Scheme.Modules.pullback m).map φ.hom ≫
      (Scheme.Modules.pullbackComp m q).hom.app L.obj ≫
      (Scheme.Modules.pullbackCongr hmq).hom.app L.obj =
    (Scheme.Modules.pullbackCongr hma).hom.app L.obj ≫
      (Scheme.Modules.pullbackComp b a).inv.app L.obj ≫
      (Scheme.Modules.pullback b).map φ.hom ≫
      (Scheme.Modules.pullbackComp b q).hom.app L.obj ≫
      (Scheme.Modules.pullbackCongr hbq).hom.app L.obj ≫
      (Scheme.Modules.pullbackComp r a).inv.app L.obj ≫
      (Scheme.Modules.pullback r).map φ.hom ≫
      (Scheme.Modules.pullbackComp r q).hom.app L.obj := by
  intro a q m b r hma hbq hmq
  let u := (Over.forget Sℂ).map
    ((λ_ (Over.mk Y.structureMap)).inv ≫ (η[(T₁).X] ▷ (Over.mk Y.structureMap)))
  have hua : u ≫ a = 𝟙 Y.scheme := by
    change ((((λ_ (Over.mk Y.structureMap)).inv ≫ (η[(T₁).X] ▷ Over.mk Y.structureMap)) ≫
        ModObj.smul (M := (T₁).X) (X := Over.mk Y.structureMap)).left) = 𝟙 Y.scheme
    rw [Category.assoc, ModObj.one_smul_self, Iso.inv_hom_id]
    rfl
  have huq : u ≫ q = 𝟙 Y.scheme := by
    change ((((λ_ (Over.mk Y.structureMap)).inv ≫ (η[(T₁).X] ▷ Over.mk Y.structureMap)) ≫
      snd (T₁).X (Over.mk Y.structureMap)).left) = 𝟙 Y.scheme
    rw [Category.assoc, whiskerRight_snd, leftUnitor_inv_snd]
    rfl
  haveI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible _
      ((Scheme.Modules.pullback (r ≫ q)).obj L.obj) :=
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback (r ≫ q) L.obj
  have hres := cocycle_eq_of_sections hma hbq hmq hua huq
    (torus_cocycle_s₁_m (Over.mk Y.structureMap))
    (torus_cocycle_s₁_b (Over.mk Y.structureMap))
    (torus_cocycle_s₁_r (Over.mk Y.structureMap))
    (torus_cocycle_s₂_m (Over.mk Y.structureMap))
    (torus_cocycle_s₂_b (Over.mk Y.structureMap))
    (torus_cocycle_s₂_r_left (Over.mk Y.structureMap))
    φ hunit (globalSections_torusProd_Y_unit_eq_one Y)
  with_reducible exact hres

private lemma exists_coherentLinearization_of_iso (Y : SmoothProjectiveComplexVariety)
    [ModObj (T₁).X Y.over] (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (φ₀ : (Scheme.Modules.pullback ((Over.forget Sℂ).map (ModObj.smul (M := (T₁).X) (X := Y.over)))).obj L.obj ≅
      (Scheme.Modules.pullback ((Over.forget Sℂ).map (snd (T₁).X Y.over))).obj L.obj) :
    Nonempty (CoherentLinearizationGeneral (G := (T₁).X) Y.structureMap L.obj) := by
  let _ : Y.scheme.Over Sℂ := ⟨Y.structureMap⟩
  have : IsLocallyNoetherian Y.scheme :=
    LocallyOfFiniteType.isLocallyNoetherian Y.structureMap
  have hCoh : SheafOfModules.IsCoherent L.obj := invertible_isCoherent L
  obtain ⟨φ, hunit⟩ := exists_normalized_torus_iso Y L φ₀
  refine ⟨{ pullbackIso := φ, isCoherent := hCoh, unit := hunit, cocycle := ?_ }⟩
  intro a q m b r hma hbq hmq
  with_reducible exact torus_cocycle_holds Y L φ hunit hma hbq hmq

theorem exists_coherentLinearization (Y : SmoothProjectiveComplexVariety)
    [ModObj (T₁).X Y.over] (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme) :
    Nonempty (CoherentLinearizationGeneral (G := (T₁).X) Y.structureMap L.obj) := by
  obtain ⟨φ₀⟩ := nonempty_iso_action_pullback_projection Y L
  exact exists_coherentLinearization_of_iso Y L φ₀

theorem exists_ample_coherentLinearization (Y : SmoothProjectiveComplexVariety)
    [ModObj (T₁).X Y.over] :
    ∃ (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme),
      HodgeAtoms.IsAmple Y.scheme L ∧
      Nonempty (CoherentLinearizationGeneral (G := (T₁).X) Y.structureMap L.obj) := by
  let _ : Y.scheme.Over Sℂ := ⟨Y.structureMap⟩
  have hGP : IsGrothendieckProjective (Y.scheme ↘ Sℂ) :=
    HodgeAtoms.projectiveToGrothendieckProjective Y.structureMap
  obtain ⟨L, hL⟩ := HodgeAtoms.projectiveHasAmpleInvertibleSheaf ℂ Y.scheme
  obtain ⟨φ₀⟩ := nonempty_iso_action_pullback_projection Y L
  exact ⟨L, hL, exists_coherentLinearization_of_iso Y L φ₀⟩

/-- The ample invertible sheaf on `Y` chosen from
`exists_ample_coherentLinearization`, sealed here beside its property lemmas. -/
noncomputable def ampleLinearizedSheaf (Y : SmoothProjectiveComplexVariety)
    [ModObj (T₁).X Y.over] :
    TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme :=
  Classical.choose (exists_ample_coherentLinearization Y)

/-- The chosen ample sheaf `ampleLinearizedSheaf Y` is ample. -/
theorem ampleLinearizedSheaf_isAmple (Y : SmoothProjectiveComplexVariety)
    [ModObj (T₁).X Y.over] :
    HodgeAtoms.IsAmple Y.scheme (ampleLinearizedSheaf Y) :=
  (Classical.choose_spec (exists_ample_coherentLinearization Y)).1

/-- A linearization of the action of the rank-one torus on `ampleLinearizedSheaf Y`. -/
noncomputable def ampleLinearization (Y : SmoothProjectiveComplexVariety)
    [ModObj (T₁).X Y.over] :
    CoherentLinearizationGeneral (G := (T₁).X) Y.structureMap
      (ampleLinearizedSheaf Y).obj :=
  Classical.choice (Classical.choose_spec (exists_ample_coherentLinearization Y)).2

end HodgeAtoms.SeidelVarietyHelpers
