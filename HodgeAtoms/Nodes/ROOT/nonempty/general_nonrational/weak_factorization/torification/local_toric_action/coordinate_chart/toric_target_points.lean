module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_over_ring
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Action
public import TauCeti.CategoryTheory.Monoidal.Mod.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import TauCeti.Geometry.Toric.Algebraic.AffineScheme
public import TauCeti.Geometry.Toric.Algebraic.DenseTorus
public import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Finiteness
public import TauCeti.Geometry.Toric.Algebraic.FaceLocalization
public import TauCeti.Geometry.Toric.Algebraic.Normal
public import TauCeti.Geometry.Toric.Algebraic.TorusAction.Action
public import TauCeti.Geometry.Toric.Algebraic.TorusAction.Scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.toric_target_ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_sumihiro_chart.torus_spectrum
import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.ClosedImmersion
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import TauCeti.Algebra.Category.CommGrpCat.FiniteGeneration
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_sumihiro_chart.monomial_localization

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup
open TauCeti.Toric
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝔾" => Grp.X (multiplicativeGroupScheme ℂ)

theorem weightedEquivFunOnFinite_symm_apply {α : Type} [Finite α] {M : Type}
    [Zero M] (g : α → M) (i : α) :
    Finsupp.equivFunOnFinite.symm g i = g i := by
  have h := congrFun (Equiv.apply_symm_apply Finsupp.equivFunOnFinite g) i
  rwa [Finsupp.equivFunOnFinite_apply] at h

/-- The identification of the character lattice of `(Fin n → ℤ)` with the finitely
supported functions on `ULift (Fin n)` given by evaluation on coordinate vectors. -/
noncomputable def weightedCharacterEquiv (n : ℕ) :
    ((Fin n → ℤ) →+ ℤ) ≃+ (ULift (Fin n) →₀ ℤ) where
  toFun m := Finsupp.equivFunOnFinite.symm (fun i => m (Pi.single i.1 1))
  invFun f := ∑ i, (f i) • weightedCoordChar i.1
  left_inv m := by
    refine AddMonoidHom.ext fun v => ?_
    simp only [AddMonoidHom.coe_finsetSum, Finset.sum_apply, AddMonoidHom.smul_apply,
      weightedCoordChar_apply, smul_eq_mul]
    have hstep : (∑ i : ULift (Fin n), (Finsupp.equivFunOnFinite.symm
          (fun i : ULift (Fin n) => m (Pi.single i.1 1))) i * v i.1) =
        ∑ i : ULift (Fin n), m (Pi.single i.1 1) * v i.1 :=
      Finset.sum_congr rfl fun i _ => by rw [weightedEquivFunOnFinite_symm_apply]
    rw [hstep, ← Equiv.sum_comp Equiv.ulift.symm (fun i => m (Pi.single i.1 1) * v i.1),
      addMonoidHom_eq_sum_weightedCoordChar]
    refine Finset.sum_congr rfl fun j _ => by simp
  right_inv f := by
    ext i
    rw [weightedEquivFunOnFinite_symm_apply]
    simp only [AddMonoidHom.coe_finsetSum, Finset.sum_apply, AddMonoidHom.smul_apply,
      weightedCoordChar_single]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hne : i.1 ≠ j.1 := fun h => hji (ULift.ext_iff.mpr h.symm)
      simp [hne]
    · simp
  map_add' x y := by
    ext i
    simp [map_add]

/-- The identification of the rank-`n` split torus with the dense torus of the
coordinate lattice, as group objects over `Spec ℂ`. -/
noncomputable def weightedSplitDenseIso (n : ℕ) :
    (splitTorusOver 𝐒 (ULift (Fin n))).X ≅
      (denseTorusScheme (isIntegralLattice_intCast_compLeft (Fin n))).asOver 𝐒 :=
  (Classical.choose (exists_splitTorusOver_iso (ULift (Fin n)) (weightedCharacterEquiv n))).trans
    (Classical.choose (exists_denseTorusScheme_iso (isIntegralLattice_intCast_compLeft (Fin n))))

theorem weightedSplitDenseIso_hom_isMonHom (n : ℕ) :
    IsMonHom (weightedSplitDenseIso n).hom := by
  have h1 := Classical.choose_spec (exists_splitTorusOver_iso (ULift (Fin n))
    (weightedCharacterEquiv n))
  have h2 := (Classical.choose_spec (exists_denseTorusScheme_iso
    (isIntegralLattice_intCast_compLeft (Fin n)))).1
  have := h1
  have := h2
  unfold weightedSplitDenseIso
  rw [Iso.trans_hom]
  infer_instance

/-- The weighted cocharacter of the coordinate lattice, as a monoid homomorphism
from its multiplicative character group to `Multiplicative ℤ`. -/
noncomputable def weightedPsi {n : ℕ} (w : Fin n → ℤ) :
    Multiplicative ((Fin n → ℤ) →+ ℤ) →* Multiplicative ℤ :=
  AddMonoidHom.toMultiplicative (weightedPsiAddHom w)

theorem weightedPsi_ofAdd {n : ℕ} {w : Fin n → ℤ} (m : (Fin n → ℤ) →+ ℤ) :
    weightedPsi w (Multiplicative.ofAdd m) =
      Multiplicative.ofAdd (weightedPsiAddHom w m) := by
  simp only [weightedPsi, AddMonoidHom.coe_toMultiplicative, Function.comp_apply, toAdd_ofAdd]

theorem weightedPsiAddHom_weightedCoordChar {n : ℕ} {w : Fin n → ℤ} (i : Fin n) :
    weightedPsiAddHom w (weightedCoordChar i) = w i := by
  simp [weightedPsiAddHom_apply, weightedCoordChar_single, Pi.single_apply]

theorem weightedPsi_surjective_of_forall_pow_eq_one {n : ℕ} {w : Fin n → ℤ}
    (hpoint : ∀ t : ℂˣ, (∀ i, t ^ w i = 1) → t = 1) :
    Function.Surjective (weightedPsi w) := by
  intro y
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, Multiplicative.ofAdd k = y := ⟨y.toAdd, ofAdd_toAdd y⟩
  obtain ⟨m, hm⟩ := weightedPsiAddHom_surjective_of_forall_pow_eq_one hpoint k
  exact ⟨Multiplicative.ofAdd m, by rw [weightedPsi_ofAdd, hm]⟩

/-- The identification of a diagonalizable group scheme with the spectrum of its
group algebra, over `Spec ℂ`. -/
noncomputable def weightedGroupSchemeIsoSpec (G : TauCeti.FGCommGrpCat.{0}) :
    (groupScheme ℂ G).X ≅ (Spec (CommRingCat.of (MonoidAlgebra ℂ G))).asOver 𝐒 :=
  eqToIso ((congrArg Grp.X (groupScheme_def ℂ G)).trans
    (congrArg Grp.X (TauCeti.hopfSpec_obj_eq_asOver ℂ (coordinateRing ℂ G).obj)))

theorem weightedGroupSchemeIsoSpec_hom_left (G : TauCeti.FGCommGrpCat.{0}) :
    (weightedGroupSchemeIsoSpec G).hom.left = eqToHom (groupScheme_X_left ℂ G) := by
  have h1 : (weightedGroupSchemeIsoSpec G).hom =
      eqToHom ((congrArg Grp.X (groupScheme_def ℂ G)).trans
        (congrArg Grp.X (TauCeti.hopfSpec_obj_eq_asOver ℂ (coordinateRing ℂ G).obj))) := rfl
  rw [h1, Over.eqToHom_left]
  congr 1

theorem weightedGroupSchemeIsoSpec_hom_isMonHom (G : TauCeti.FGCommGrpCat.{0}) :
    IsMonHom (weightedGroupSchemeIsoSpec G).hom := by
  have h2 : (weightedGroupSchemeIsoSpec G).hom =
      (eqToHom ((groupScheme_def ℂ G).trans
        (TauCeti.hopfSpec_obj_eq_asOver ℂ (coordinateRing ℂ G).obj))).hom.hom := by
    apply Over.OverMorphism.ext
    rw [weightedGroupSchemeIsoSpec_hom_left, eqToHom_hom_hom_left]
    congr 1
  rw [h2]
  infer_instance

/-- The weighted one-parameter subgroup of the dense torus, defined through the
cocharacter of the coordinate lattice. -/
noncomputable def weightedGmToDense {n : ℕ} (w : Fin n → ℤ) :
    (multiplicativeGroupScheme ℂ).X ⟶
      (denseTorusScheme (isIntegralLattice_intCast_compLeft (Fin n))).asOver 𝐒 :=
  (cocharacterGroupSchemeMap (R := ℂ) (weightedCharacterGroup n)
    (weightedPsi w)).hom.hom ≫ (weightedGroupSchemeIsoSpec
    (weightedCharacterGroup n)).hom ≫
    (Classical.choose (exists_denseTorusScheme_iso
      (isIntegralLattice_intCast_compLeft (Fin n)))).hom

theorem weightedGmToDense_isMonHom {n : ℕ} (w : Fin n → ℤ) :
    IsMonHom (weightedGmToDense w) := by
  have := weightedGroupSchemeIsoSpec_hom_isMonHom (weightedCharacterGroup n)
  have := (Classical.choose_spec (exists_denseTorusScheme_iso
    (isIntegralLattice_intCast_compLeft (Fin n)))).1
  unfold weightedGmToDense
  infer_instance

/-- The pullback of a function on a spectrum along a morphism to the spectrum. -/
noncomputable def weightedSpecPullback {V : Scheme.{0}} {R : CommRingCat.{0}}
    (g : V ⟶ Spec R) (r : R) : Γ(V, ⊤) :=
  g.appTop ((Scheme.ΓSpecIso R).inv r)

theorem weightedSpecPullback_apply {V : Scheme.{0}} {R : CommRingCat.{0}} (g : V ⟶ Spec R)
    (r : R) : weightedSpecPullback g r = g.appTop ((Scheme.ΓSpecIso R).inv r) := by
  rw [weightedSpecPullback]

theorem weightedSpecPullback_comp {V : Scheme.{0}} {R S : CommRingCat.{0}}
    (g : V ⟶ Spec S) (φ : R ⟶ S) (r : R) :
    weightedSpecPullback (g ≫ Spec.map φ) r = weightedSpecPullback g (φ r) := by
  have h := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality φ) r
  simp only [CommRingCat.comp_apply] at h
  rw [weightedSpecPullback, weightedSpecPullback, h, Scheme.Hom.comp_appTop,
    CommRingCat.comp_apply]

theorem weightedSpecPullback_precomp {V Y : Scheme.{0}} {R : CommRingCat.{0}}
    (f : V ⟶ Y) (g : Y ⟶ Spec R) (r : R) :
    weightedSpecPullback (f ≫ g) r = f.appTop (weightedSpecPullback g r) := by
  rw [weightedSpecPullback, weightedSpecPullback, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

theorem weightedSpecPullback_mul {V : Scheme.{0}} {R : CommRingCat.{0}}
    (g : V ⟶ Spec R) (a b : R) :
    weightedSpecPullback g (a * b) = weightedSpecPullback g a * weightedSpecPullback g b := by
  simp [weightedSpecPullback, map_mul]

theorem weightedSpecPullback_toSpecΓ {V : Scheme.{0}} (r : Γ(V, ⊤)) :
    weightedSpecPullback V.toSpecΓ r = r := by
  rw [weightedSpecPullback, Scheme.toSpecΓ_appTop, ← CommRingCat.comp_apply, Iso.inv_hom_id]
  rfl

theorem weightedSpecPullback_affineToricSchemeAction {N V' : Type} [AddCommGroup N]
    [AddCommGroup V'] [Module ℝ V'] {i : N →+ V'}
    (hi : IsIntegralLattice i) {W : Scheme.{0}} (σ : PointedCone ℝ V')
    (t : W ⟶ affineToricScheme hi (⊥ : PointedCone ℝ V'))
    (y : W ⟶ affineToricScheme hi σ)
    (h : t ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (affineCoordinateRing hi ⊥))) =
      y ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (affineCoordinateRing hi σ))))
    (m : dualSemigroup hi σ) :
    weightedSpecPullback (pullback.lift t y h ≫ affineToricSchemeAction hi σ)
        (MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : ℂ) :
          affineCoordinateRing hi σ) =
      weightedSpecPullback t (MonoidAlgebra.single
          (Multiplicative.ofAdd (⟨m, by simp⟩ : dualSemigroup hi ⊥)) (1 : ℂ) :
            affineCoordinateRing hi ⊥) *
        weightedSpecPullback y (MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : ℂ) :
          affineCoordinateRing hi σ) := by
  let s := pullback.lift t y h ≫ (pullbackSpecIso ℂ (affineCoordinateRing hi ⊥)
    (affineCoordinateRing hi σ)).hom
  have h1 : pullback.lift t y h ≫ affineToricSchemeAction hi σ =
      s ≫ Spec.map (CommRingCat.ofHom (affineCoordinateRingCoaction hi σ).toRingHom) := by
    rw [(Iso.inv_comp_eq _).1 (pullbackSpecIso_inv_comp_affineToricSchemeAction hi σ),
      Category.assoc]
  have h2 : s ≫ Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) = t := by
    simp [s]
  have h3 : s ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight (R := ℂ) (A := affineCoordinateRing hi ⊥)
        (B := affineCoordinateRing hi σ)).toRingHom) = y := by
    simp [s]
  rw [h1, weightedSpecPullback_comp]
  conv_rhs => rw [← h2, ← h3, weightedSpecPullback_comp, weightedSpecPullback_comp,
    ← weightedSpecPullback_mul]
  congr 1
  refine (affineCoordinateRingCoaction_single hi σ m 1).trans ?_
  show _ = (_ ⊗ₜ[ℂ] 1) * (1 ⊗ₜ[ℂ] _)
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

theorem weightedSmul_left {N V' : Type} [AddCommGroup N] [AddCommGroup V'] [Module ℝ V']
    {i : N →+ V'} (hi : IsIntegralLattice i) (σ : PointedCone ℝ V') {W : Over 𝐒}
    (t : W ⟶ (affineToricScheme hi (⊥ : PointedCone ℝ V')).asOver 𝐒)
    (x : W ⟶ (affineToricScheme hi σ).asOver 𝐒) :
    (t • x).left = pullback.lift t.left x.left ((Over.w t).trans (Over.w x).symm) ≫
      affineToricSchemeAction hi σ := by
  have hγ : ((inferInstance : ModObj
      ((affineToricScheme hi (⊥ : PointedCone ℝ V')).asOver 𝐒)
      ((affineToricScheme hi σ).asOver 𝐒)).smul).left =
      (pullbackSpecIso ℂ (affineCoordinateRing hi ⊥) (affineCoordinateRing hi σ)).hom ≫
        Spec.map (CommRingCat.ofHom (affineCoordinateRingCoaction hi σ).toRingHom) :=
    affineToricSchemeModObj_smul_left hi σ
  have hsmul : (t • x).left =
      pullback.lift t.left x.left ((Over.w t).trans (Over.w x).symm) ≫
        ((inferInstance : ModObj
          ((affineToricScheme hi (⊥ : PointedCone ℝ V')).asOver 𝐒)
          ((affineToricScheme hi σ).asOver 𝐒)).smul).left := rfl
  rw [hsmul, hγ]
  exact congrArg (pullback.lift t.left x.left ((Over.w t).trans (Over.w x).symm) ≫ ·)
    ((Iso.inv_comp_eq _).1 (pullbackSpecIso_inv_comp_affineToricSchemeAction hi σ)).symm

theorem weightedSpecPullback_groupScheme_single {C : Type} [CommRing C] [Algebra ℂ C]
    (G : TauCeti.FGCommGrpCat.{0})
    (p : (Spec (CommRingCat.of C)).asOver 𝐒 ⟶ (groupScheme ℂ G).X) (g : G) :
    weightedSpecPullback (p.left ≫ eqToHom (groupScheme_X_left ℂ G))
        (MonoidAlgebra.single g (1 : ℂ)) =
      (Scheme.ΓSpecIso (CommRingCat.of C)).inv
        (((schemePointsMulEquiv G p g : Cˣ)) : C) := by
  have hmap : (AlgebraicGeometry.Spec.mapMulEquiv (groupSchemePointsMulEquiv G p)).left =
      Spec.map (CommRingCat.ofHom (groupSchemePointsMulEquiv G p).ofConv.toRingHom) := rfl
  show (p.left ≫ eqToHom (groupScheme_X_left ℂ G)).appTop
      ((Scheme.ΓSpecIso _).inv (MonoidAlgebra.single g (1 : ℂ))) = _
  rw [groupSchemePointsMulEquiv_apply_left_comp, hmap]
  calc (Spec.map (CommRingCat.ofHom
        (groupSchemePointsMulEquiv G p).ofConv.toRingHom)).appTop
        ((Scheme.ΓSpecIso _).inv (MonoidAlgebra.single g (1 : ℂ)))
      = (Scheme.ΓSpecIso (CommRingCat.of C)).inv
          ((groupSchemePointsMulEquiv G p).ofConv.toRingHom
            (MonoidAlgebra.single g (1 : ℂ))) :=
        (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
          (CommRingCat.ofHom (groupSchemePointsMulEquiv G p).ofConv.toRingHom))
          (MonoidAlgebra.single g (1 : ℂ))).symm
    _ = (Scheme.ΓSpecIso (CommRingCat.of C)).inv
          (((schemePointsMulEquiv G p g : Cˣ)) : C) := by
        simp [schemePointsMulEquiv_apply_coe]

theorem weightedSpecPullback_weightedGmToDense_single {C : Type} [CommRing C]
    [Algebra ℂ C] {n : ℕ} {w : Fin n → ℤ}
    (g : (Spec (CommRingCat.of C)).asOver 𝐒 ⟶ (multiplicativeGroupScheme ℂ).X)
    (i : Fin n) :
    weightedSpecPullback (g ≫ weightedGmToDense w).left
        (MonoidAlgebra.single (Multiplicative.ofAdd ⟨weightedCoordChar i, by
          simp [dualSemigroup_bot]⟩) (1 : ℂ) :
          affineCoordinateRing (isIntegralLattice_intCast_compLeft (Fin n)) ⊥) =
      (Scheme.ΓSpecIso (CommRingCat.of C)).inv
        (((multiplicativeGroupSchemePointsMulEquiv (R := ℂ) (A := C) g ^ w i : Cˣ)) : C) := by
  classical
  have hi := isIntegralLattice_intCast_compLeft (Fin n)
  have hdense_left := (Classical.choose_spec (exists_denseTorusScheme_iso hi)).2
  have hcomp : (g ≫ weightedGmToDense w).left =
      (g ≫ (cocharacterGroupSchemeMap (R := ℂ) (weightedCharacterGroup n)
        (weightedPsi w)).hom.hom).left ≫
        eqToHom (groupScheme_X_left ℂ (weightedCharacterGroup n)) ≫
        Spec.map (CommRingCat.ofHom (submonoidAlgebraMap (dualSemigroup hi ⊥)).toRingHom) := by
    simp only [weightedGmToDense, Over.comp_left, weightedGroupSchemeIsoSpec_hom_left,
      hdense_left, Category.assoc]
    rfl
  rw [hcomp, ← Category.assoc, weightedSpecPullback_comp]
  show weightedSpecPullback ((g ≫ (cocharacterGroupSchemeMap (R := ℂ)
        (weightedCharacterGroup n) (weightedPsi w)).hom.hom).left ≫
      eqToHom (groupScheme_X_left ℂ (weightedCharacterGroup n)))
    (submonoidAlgebraMap (dualSemigroup hi ⊥)
      (MonoidAlgebra.single (Multiplicative.ofAdd ⟨weightedCoordChar i, by
        simp [dualSemigroup_bot]⟩) (1 : ℂ))) = _
  rw [submonoidAlgebraMap_single]
  simp only [toAdd_ofAdd]
  rw [weightedSpecPullback_groupScheme_single]
  simp only [schemePointsMulEquiv_cocharacterGroupSchemeMap]
  rw [weightedPsi_ofAdd, weightedPsiAddHom_weightedCoordChar, toAdd_ofAdd]

/-- The weighted one-parameter subgroup is a monomorphism when its weights have no common
stabilizer. -/
theorem mono_weightedGmToDense {n : ℕ} {w : Fin n → ℤ}
    (hpoint : ∀ t : ℂˣ, (∀ i, t ^ w i = 1) → t = 1) : Mono (weightedGmToDense w) := by
  have hmono : Mono (cocharacterGroupSchemeMap (R := ℂ) (weightedCharacterGroup n)
      (weightedPsi w)).hom.hom := by
    have hcl : IsClosedImmersion (cocharacterGroupSchemeMap (R := ℂ) (weightedCharacterGroup n)
        (weightedPsi w)).hom.hom.left := by
      rw [cocharacterGroupSchemeMap_def]
      exact isClosedImmersion_groupSchemeMap_of_surjective _ _
        (MulEquiv.ulift.symm.surjective.comp (weightedPsi_surjective_of_forall_pow_eq_one hpoint))
    exact (Over.forget 𝐒).mono_of_mono_map (inferInstanceAs (Mono (Over.Hom.left _)))
  unfold weightedGmToDense
  exact mono_comp _ _

/-- A morphism to a spectrum is determined by the pullbacks of the functions. -/
theorem hom_ext_weightedSpecPullback {V : Scheme.{0}} {R : CommRingCat.{0}} {g g' : V ⟶ Spec R}
    (h : ∀ r, weightedSpecPullback g r = weightedSpecPullback g' r) : g = g' := by
  refine ext_of_isAffine ?_
  ext s
  have hs : s = (Scheme.ΓSpecIso R).inv ((Scheme.ΓSpecIso R).hom s) := by
    rw [← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply]
  rw [hs]
  exact h _

/-- The pullback of functions along a morphism to a spectrum, as a ring homomorphism. -/
noncomputable def weightedSpecHom {V : Scheme.{0}} {R : CommRingCat.{0}} (g : V ⟶ Spec R) :
    R →+* Γ(V, ⊤) :=
  g.appTop.hom.comp (Scheme.ΓSpecIso R).inv.hom

/-- The coordinate monomials of the affine toric scheme of the weighted cone. -/
noncomputable def weightedCoordFun {n : ℕ} (I : Set (Fin n)) (i : Fin n) :
    affineCoordinateRing (isIntegralLattice_intCast_compLeft (Fin n)) (weightedCone I) :=
  MonoidAlgebra.single
    (Multiplicative.ofAdd ⟨weightedCoordChar i, weightedCoordChar_mem_dualSemigroup I i⟩) 1

/-- Two morphisms over `Spec ℂ` to the affine toric scheme of the weighted cone agree when the
coordinate monomials pull back to the same functions. -/
theorem weightedToricScheme_hom_ext {n : ℕ} {I : Set (Fin n)} {V : Over 𝐒}
    {f g : V ⟶ (affineToricScheme (isIntegralLattice_intCast_compLeft (Fin n))
      (weightedCone I)).asOver 𝐒}
    (h : ∀ i, weightedSpecPullback f.left (weightedCoordFun I i) =
      weightedSpecPullback g.left (weightedCoordFun I i)) : f = g := by
  classical
  let := (weightedMvMap I).toRingHom.toAlgebra
  have hloc := weightedMvMap_isLocalization (I := I) (s := Set.toFinset I)
    (fun j hj => Set.mem_toFinset.mp hj) (fun j hj => Set.mem_toFinset.mpr hj)
  refine Over.OverMorphism.ext (hom_ext_weightedSpecPullback fun r => ?_)
  refine RingHom.congr_fun (f := weightedSpecHom f.left) (g := weightedSpecHom g.left) ?_ r
  refine IsLocalization.ringHom_ext (Submonoid.powers
    (∏ i ∈ Set.toFinset I, (MvPolynomial.X i : MvPolynomial (Fin n) ℂ))) ?_
  refine MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_
  · have hc : (weightedMvMap I) (MvPolynomial.C c) = algebraMap ℂ (affineCoordinateRing
        (isIntegralLattice_intCast_compLeft (Fin n)) (weightedCone I)) c := by
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    change weightedSpecPullback f.left (weightedMvMap I (MvPolynomial.C c)) =
      weightedSpecPullback g.left (weightedMvMap I (MvPolynomial.C c))
    rw [hc]
    refine (weightedSpecPullback_comp f.left (CommRingCat.ofHom (algebraMap ℂ _)) c).symm.trans
      (Eq.trans ?_ (weightedSpecPullback_comp g.left (CommRingCat.ofHom (algebraMap ℂ _)) c))
    exact congrArg (fun k => weightedSpecPullback k c) ((Over.w f).trans (Over.w g).symm)
  · change weightedSpecPullback f.left (weightedMvMap I (MvPolynomial.X i)) =
      weightedSpecPullback g.left (weightedMvMap I (MvPolynomial.X i))
    rw [weightedMvMap_X]
    exact h i

/-- Functions on a scheme over `Spec ℂ`, invertible for the indices in `I`, define a morphism to
the affine toric scheme of the weighted cone. -/
theorem exists_hom_weightedToricScheme {n : ℕ} {I : Set (Fin n)} (V : Over 𝐒)
    (c : Fin n → Γ(V.left, ⊤)) (hc : ∀ i ∈ I, IsUnit (c i)) :
    ∃ f : V ⟶ (affineToricScheme (isIntegralLattice_intCast_compLeft (Fin n))
        (weightedCone I)).asOver 𝐒,
      ∀ i, weightedSpecPullback f.left (weightedCoordFun I i) = c i := by
  classical
  let := (weightedMvMap I).toRingHom.toAlgebra
  have hloc := weightedMvMap_isLocalization (I := I) (s := Set.toFinset I)
    (fun j hj => Set.mem_toFinset.mp hj) (fun j hj => Set.mem_toFinset.mpr hj)
  let α : MvPolynomial (Fin n) ℂ →+* Γ(V.left, ⊤) :=
    MvPolynomial.eval₂Hom (weightedSpecHom (R := CommRingCat.of ℂ) V.hom) c
  have hα : IsUnit (α (∏ i ∈ Set.toFinset I, MvPolynomial.X i)) := by
    rw [map_prod]
    refine IsUnit.prod_iff.mpr fun i hi => ?_
    rw [MvPolynomial.eval₂Hom_X']
    exact hc i (Set.mem_toFinset.mp hi)
  let ψ : affineCoordinateRing (isIntegralLattice_intCast_compLeft (Fin n)) (weightedCone I) →+*
      Γ(V.left, ⊤) := IsLocalization.Away.lift _ hα
  have hψ : ∀ a, ψ (weightedMvMap I a) = α a := fun a => IsLocalization.Away.lift_eq _ hα a
  have hpull : ∀ r, weightedSpecPullback (V.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ψ)) r =
      ψ r := fun r => by
    rw [weightedSpecPullback_comp, weightedSpecPullback_toSpecΓ]
    rfl
  refine ⟨Over.homMk (V.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ψ)) ?_, fun i => ?_⟩
  · refine hom_ext_weightedSpecPullback (R := CommRingCat.of ℂ) fun r => ?_
    refine (weightedSpecPullback_comp _ (CommRingCat.ofHom (algebraMap ℂ (affineCoordinateRing
      (isIntegralLattice_intCast_compLeft (Fin n)) (weightedCone I)))) r).trans ?_
    refine (hpull _).trans ?_
    have hr : algebraMap ℂ (affineCoordinateRing (isIntegralLattice_intCast_compLeft (Fin n))
        (weightedCone I)) r = weightedMvMap I (MvPolynomial.C r) := by
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    change ψ (algebraMap ℂ _ r) = _
    rw [hr, hψ, MvPolynomial.eval₂Hom_C]
    rfl
  · refine (hpull _).trans ?_
    have hi : weightedCoordFun I i = weightedMvMap I (MvPolynomial.X i) :=
      (weightedMvMap_X i).symm
    rw [hi, hψ, MvPolynomial.eval₂Hom_X']

/-- The one-parameter subgroup of weights `w` multiplies the `i`-th coordinate by the `w i`-th
power. -/
theorem weightedSpecPullback_smul_coordFun {C : Type} [CommRing C] [Algebra ℂ C] {n : ℕ}
    {w : Fin n → ℤ} {I : Set (Fin n)}
    (g : (Spec (CommRingCat.of C)).asOver 𝐒 ⟶ (multiplicativeGroupScheme ℂ).X)
    (x : (Spec (CommRingCat.of C)).asOver 𝐒 ⟶
      (affineToricScheme (isIntegralLattice_intCast_compLeft (Fin n)) (weightedCone I)).asOver 𝐒)
    (i : Fin n) :
    weightedSpecPullback ((g ≫ weightedGmToDense w) • x).left (weightedCoordFun I i) =
      Mul.mul (α := Γ(((Spec (CommRingCat.of C)).asOver 𝐒).left, ⊤))
        ((Scheme.ΓSpecIso (CommRingCat.of C)).inv
          (((multiplicativeGroupSchemePointsMulEquiv (R := ℂ) (A := C) g ^ w i : Cˣ)) : C))
        (weightedSpecPullback x.left (weightedCoordFun I i)) := by
  rw [weightedSmul_left]
  refine (weightedSpecPullback_affineToricSchemeAction _ _ _ _ _ _).trans ?_
  exact congrArg (fun a : Γ(((Spec (CommRingCat.of C)).asOver 𝐒).left, ⊤) => a * _)
    (weightedSpecPullback_weightedGmToDense_single g i)

/-- The comparison of the affine toric scheme of the weighted cone with affine space is an open
immersion. -/
theorem isOpenImmersion_weightedMvMap {n : ℕ} (I : Set (Fin n)) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (weightedMvMap I).toRingHom)) := by
  classical
  let := (weightedMvMap I).toRingHom.toAlgebra
  have hloc := weightedMvMap_isLocalization (I := I) (s := Set.toFinset I)
    (fun j hj => Set.mem_toFinset.mp hj) (fun j hj => Set.mem_toFinset.mpr hj)
  exact IsOpenImmersion.of_isLocalization
    (∏ i ∈ Set.toFinset I, (MvPolynomial.X i : MvPolynomial (Fin n) ℂ))

/-- The coordinate functions on a scheme isomorphic to the affine toric scheme of the weighted
cone. -/
noncomputable def weightedTargetFun {n : ℕ} {I : Set (Fin n)} {Y : Over 𝐒}
    (θ : Y ≅ (affineToricScheme (isIntegralLattice_intCast_compLeft (Fin n))
      (weightedCone I)).asOver 𝐒) (i : Fin n) : Γ(Y.left, ⊤) :=
  weightedSpecPullback (R := CommRingCat.of (affineCoordinateRing
    (isIntegralLattice_intCast_compLeft (Fin n)) (weightedCone I))) θ.hom.left
    (weightedCoordFun I i)

/-- The coordinate functions pull back along a morphism to the coordinates of its composite with
the comparison isomorphism. -/
theorem appTop_weightedTargetFun {n : ℕ} {I : Set (Fin n)} {V Y : Over 𝐒}
    (θ : Y ≅ (affineToricScheme (isIntegralLattice_intCast_compLeft (Fin n))
      (weightedCone I)).asOver 𝐒) (f : V ⟶ Y) (i : Fin n) :
    f.left.appTop (weightedTargetFun θ i) =
      weightedSpecPullback (f ≫ θ.hom).left (weightedCoordFun I i) := by
  exact (weightedSpecPullback_precomp (R := CommRingCat.of (affineCoordinateRing
    (isIntegralLattice_intCast_compLeft (Fin n)) (weightedCone I))) f.left θ.hom.left _).symm

/-- The coordinate functions with index in `I` are invertible. -/
theorem isUnit_weightedTargetFun {n : ℕ} {I : Set (Fin n)} {Y : Over 𝐒}
    (θ : Y ≅ (affineToricScheme (isIntegralLattice_intCast_compLeft (Fin n))
      (weightedCone I)).asOver 𝐒) {i : Fin n} (hi : i ∈ I) : IsUnit (weightedTargetFun θ i) :=
  (weightedCoordChar_isUnit hi).map (weightedSpecHom (R := CommRingCat.of (affineCoordinateRing
    (isIntegralLattice_intCast_compLeft (Fin n)) (weightedCone I))) θ.hom.left)

/-- Functions, invertible for the indices in `I`, are the coordinates of a morphism. -/
theorem exists_hom_weightedTargetFun {n : ℕ} {I : Set (Fin n)} {Y : Over 𝐒}
    (θ : Y ≅ (affineToricScheme (isIntegralLattice_intCast_compLeft (Fin n))
      (weightedCone I)).asOver 𝐒) (V : Over 𝐒) (c : Fin n → Γ(V.left, ⊤))
    (hc : ∀ i ∈ I, IsUnit (c i)) :
    ∃ f : V ⟶ Y, ∀ i, f.left.appTop (weightedTargetFun θ i) = c i := by
  obtain ⟨f, hf⟩ := exists_hom_weightedToricScheme V c hc
  refine ⟨f ≫ θ.inv, fun i => ?_⟩
  rw [appTop_weightedTargetFun, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact hf i

/-- Morphisms with the same coordinates are equal. -/
theorem hom_ext_weightedTargetFun {n : ℕ} {I : Set (Fin n)} {V Y : Over 𝐒}
    (θ : Y ≅ (affineToricScheme (isIntegralLattice_intCast_compLeft (Fin n))
      (weightedCone I)).asOver 𝐒) {f g : V ⟶ Y}
    (h : ∀ i, f.left.appTop (weightedTargetFun θ i) = g.left.appTop (weightedTargetFun θ i)) :
    f = g := by
  refine (cancel_mono θ.hom).mp (weightedToricScheme_hom_ext fun i => ?_)
  rw [← appTop_weightedTargetFun, ← appTop_weightedTargetFun]
  exact h i

/-- The coordinate functions define an open immersion to affine space over `Spec ℂ`. -/
theorem exists_openImmersion_weightedTargetFun {n : ℕ} {I : Set (Fin n)} {Y : Over 𝐒}
    (θ : Y ≅ (affineToricScheme (isIntegralLattice_intCast_compLeft (Fin n))
      (weightedCone I)).asOver 𝐒) :
    ∃ j : Y.left ⟶ Spec (CommRingCat.of (MvPolynomial (Fin n) ℂ)), IsOpenImmersion j ∧
      j ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin n) ℂ))) = Y.hom ∧
      ∀ i, j.appTop ((Scheme.ΓSpecIso _).inv (MvPolynomial.X i)) = weightedTargetFun θ i := by
  have hθ : IsIso θ.hom.left := ((Over.forget 𝐒).mapIso θ).isIso_hom
  let θ' : Y.left ⟶ Spec (CommRingCat.of (affineCoordinateRing
    (isIntegralLattice_intCast_compLeft (Fin n)) (weightedCone I))) := θ.hom.left
  have hθ' : IsIso θ' := hθ
  refine ⟨θ' ≫ Spec.map (CommRingCat.ofHom (weightedMvMap I).toRingHom), ?_, ?_, fun i => ?_⟩
  · exact @IsOpenImmersion.comp _ _ _ θ' _ inferInstance (isOpenImmersion_weightedMvMap I)
  · rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have halg : (weightedMvMap I).toRingHom.comp (algebraMap ℂ (MvPolynomial (Fin n) ℂ)) =
        algebraMap ℂ _ := (weightedMvMap I).comp_algebraMap
    rw [halg]
    exact Over.w θ.hom
  · refine (weightedSpecPullback_comp θ' (CommRingCat.ofHom (weightedMvMap I).toRingHom)
      (MvPolynomial.X i)).trans ?_
    exact congrArg (weightedSpecPullback θ') (weightedMvMap_X i)

/-- If a point `s` of `Y` corresponds to the translate of a point `x` by the one-parameter subgroup
of weights `w`, then its coordinates are those of `x` multiplied by powers of the parameter. -/
theorem appTop_weightedTargetFun_of_smul {C : Type} [CommRing C] [Algebra ℂ C] {n : ℕ}
    {w : Fin n → ℤ} {I : Set (Fin n)} {Y : Over 𝐒}
    (θ : Y ≅ (affineToricScheme (isIntegralLattice_intCast_compLeft (Fin n))
      (weightedCone I)).asOver 𝐒)
    (g : (Spec (CommRingCat.of C)).asOver 𝐒 ⟶ (multiplicativeGroupScheme ℂ).X)
    {s x : (Spec (CommRingCat.of C)).asOver 𝐒 ⟶ Y}
    (hs : s ≫ θ.hom = (g ≫ weightedGmToDense w) • (x ≫ θ.hom)) {i : Fin n} {c : C}
    (hc : x.left.appTop (weightedTargetFun θ i) = (Scheme.ΓSpecIso (CommRingCat.of C)).inv c) :
    s.left.appTop (weightedTargetFun θ i) = (Scheme.ΓSpecIso (CommRingCat.of C)).inv
      (((multiplicativeGroupSchemePointsMulEquiv (R := ℂ) (A := C) g ^ w i : Cˣ) : C) * c) := by
  rw [appTop_weightedTargetFun] at hc
  rw [appTop_weightedTargetFun, hs]
  refine (weightedSpecPullback_smul_coordFun g (x ≫ θ.hom) i).trans ?_
  rw [hc]
  exact (map_mul (Scheme.ΓSpecIso (CommRingCat.of C)).inv.hom _ _).symm

end HodgeAtoms
