module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».gm_weight_function
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_over_ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.toric_target_points
public import Mathlib.Algebra.MonoidAlgebra.Basic
import HodgeAtoms.Nodes.«def».gm_weight_function.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.affine_toric_variety_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_sumihiro_chart.cone_of_functionals
import TauCeti.Geometry.Toric.Algebraic.FaceLocalization

/-!
# The toric variety of a monoid of exponents

A monoid of integral vectors cut out by finitely many linear forms and generating the lattice is the
monoid of the monomials on an affine toric variety. A vector of weights gives an action of the
multiplicative group for which every monomial is semi-invariant.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup
open TauCeti.Toric
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝔾" => Grp.X (multiplicativeGroupScheme ℂ)

/-- The characters of the lattice of integral vectors are the integral vectors. -/
private theorem exists_vector_equiv_character (n : ℕ) :
    ∃ c : (Fin n → ℤ) ≃+ ((Fin n → ℤ) →+ ℤ), (∀ x v, c x v = ∑ i, x i * v i) ∧
      ∀ x, c x = ∑ i, x i • weightedCoordChar i := by
  have happ : ∀ x v : Fin n → ℤ, (∑ i, x i • weightedCoordChar i : (Fin n → ℤ) →+ ℤ) v =
      ∑ i, x i * v i := fun x v => by
    rw [AddMonoidHom.finsetSum_apply]
    exact Finset.sum_congr rfl fun i _ => by
      rw [AddMonoidHom.smul_apply, weightedCoordChar_apply, smul_eq_mul]
  refine ⟨{ toFun := fun x => ∑ i, x i • weightedCoordChar i
            invFun := fun m i => m (Pi.single i 1)
            left_inv := fun x => funext fun j => ?_
            right_inv := fun m => DFunLike.ext _ _ fun v => ?_
            map_add' := fun x y => ?_ }, happ, fun _ => rfl⟩
  · change (∑ i, x i • weightedCoordChar i : (Fin n → ℤ) →+ ℤ) (Pi.single j 1) = x j
    rw [happ]
    simp [Pi.single_apply]
  · exact (happ _ v).trans (addMonoidHom_eq_sum_weightedCoordChar m v).symm
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply, add_smul]

/-- The one-parameter subgroup of weights `w` acts on the monomial of `x` through the power with
exponent the weight of `x`. -/
private theorem weightedSpecPullback_weightedGmToDense {C : Type} [CommRing C] [Algebra ℂ C]
    {n : ℕ} {w : Fin n → ℤ} (c : (Fin n → ℤ) ≃+ ((Fin n → ℤ) →+ ℤ))
    (hc : ∀ x, c x = ∑ i, x i • weightedCoordChar i)
    (g : (Spec (CommRingCat.of C)).asOver 𝐒 ⟶ (multiplicativeGroupScheme ℂ).X) (x : Fin n → ℤ)
    (hx : c x ∈ dualSemigroup (isIntegralLattice_intCast_compLeft (Fin n))
      (⊥ : PointedCone ℝ (Fin n → ℝ))) :
    weightedSpecPullback (g ≫ weightedGmToDense w).left
        (MonoidAlgebra.single (Multiplicative.ofAdd ⟨c x, hx⟩) (1 : ℂ) :
          affineCoordinateRing (isIntegralLattice_intCast_compLeft (Fin n)) ⊥) =
      (Scheme.ΓSpecIso (CommRingCat.of C)).inv
        (((multiplicativeGroupSchemePointsMulEquiv (R := ℂ) (A := C) g ^ (∑ i, x i * w i) :
          Cˣ)) : C) := by
  have hbot : ∀ m : (Fin n → ℤ) →+ ℤ, m ∈ dualSemigroup
      (isIntegralLattice_intCast_compLeft (Fin n)) (⊥ : PointedCone ℝ (Fin n → ℝ)) := fun m => by
    rw [dualSemigroup_bot]
    trivial
  let F : Multiplicative (Fin n → ℤ) →*
      Γ(((Spec (CommRingCat.of C)).asOver 𝐒).left, ⊤) :=
    (((g ≫ weightedGmToDense w).left.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of
        (affineCoordinateRing (isIntegralLattice_intCast_compLeft (Fin n)) ⊥))).inv.hom :
        affineCoordinateRing (isIntegralLattice_intCast_compLeft (Fin n)) ⊥ →+* _) :
      affineCoordinateRing (isIntegralLattice_intCast_compLeft (Fin n)) ⊥ →* _).comp
      ((MonoidAlgebra.of ℂ (Multiplicative (dualSemigroup
        (isIntegralLattice_intCast_compLeft (Fin n)) (⊥ : PointedCone ℝ (Fin n → ℝ))))).comp
        (AddMonoidHom.toMultiplicative (c.toAddMonoidHom.codRestrict _ fun x => hbot (c x))))
  let G : Multiplicative (Fin n → ℤ) →* Γ(((Spec (CommRingCat.of C)).asOver 𝐒).left, ⊤) :=
    ((Scheme.ΓSpecIso (CommRingCat.of C)).inv.hom :
      C →+* Γ(Spec (CommRingCat.of C), ⊤)).toMonoidHom.comp ((Units.coeHom C).comp
      ((zpowersHom Cˣ (multiplicativeGroupSchemePointsMulEquiv (R := ℂ) (A := C) g)).comp
        (AddMonoidHom.toMultiplicative (∑ i, (AddMonoidHom.mulRight (w i)).comp
          (Pi.evalAddMonoidHom (fun _ : Fin n => ℤ) i)))))
  have hF : ∀ x, F (Multiplicative.ofAdd x) = weightedSpecPullback (g ≫ weightedGmToDense w).left
      (MonoidAlgebra.single (Multiplicative.ofAdd ⟨c x, hbot _⟩) (1 : ℂ) :
        affineCoordinateRing (isIntegralLattice_intCast_compLeft (Fin n)) ⊥) := fun _ =>
    (weightedSpecPullback_apply (R := CommRingCat.of
      (affineCoordinateRing (isIntegralLattice_intCast_compLeft (Fin n)) ⊥))
      (g ≫ weightedGmToDense w).left _).symm
  have hsum : ∀ x : Fin n → ℤ, (∑ i, (AddMonoidHom.mulRight (w i)).comp
      (Pi.evalAddMonoidHom (fun _ : Fin n => ℤ) i)) x = ∑ i, x i * w i := fun x => by
    rw [AddMonoidHom.finsetSum_apply]
    rfl
  have hG : ∀ x, G (Multiplicative.ofAdd x) = (Scheme.ΓSpecIso (CommRingCat.of C)).inv
      (((multiplicativeGroupSchemePointsMulEquiv (R := ℂ) (A := C) g ^ (∑ i, x i * w i) :
        Cˣ)) : C) := fun x => by
    rw [← hsum]
    rfl
  have hclosure : Subgroup.closure (Set.range fun i : Fin n =>
      Multiplicative.ofAdd (Pi.single i (1 : ℤ) : Fin n → ℤ)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have h1 : x = ∏ i, Multiplicative.ofAdd (Pi.single i (1 : ℤ) : Fin n → ℤ) ^ (x.toAdd i) := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_prod]
      conv_lhs => rw [← Finset.univ_sum_single x.toAdd]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [toAdd_zpow, toAdd_ofAdd, ← Pi.single_smul, smul_eq_mul, mul_one]
    rw [h1]
    exact Subgroup.prod_mem _ fun i _ => Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_range_self i)) _
  have hFG : F = G := by
    refine MonoidHom.eq_of_eqOn_dense hclosure ?_
    rintro _ ⟨i, rfl⟩
    have h1 : c (Pi.single i 1) = weightedCoordChar i := by
      rw [hc, Finset.sum_eq_single i]
      · rw [Pi.single_eq_same, one_smul]
      · intro j _ hj
        rw [Pi.single_eq_of_ne hj, zero_smul]
      · exact fun h => absurd (Finset.mem_univ i) h
    have h2 : ∑ j, (Pi.single i 1 : Fin n → ℤ) j * w j = w i := by
      simp [Pi.single_apply]
    refine (hF _).trans (Eq.trans ?_ (hG _).symm)
    rw [h2]
    refine Eq.trans ?_ (weightedSpecPullback_weightedGmToDense_single g i)
    congr 4
  exact (hF x).symm.trans ((DFunLike.congr_fun hFG _).trans (hG x))

/-- The dense torus of an affine toric scheme is the locus where all monomials are invertible. -/
private theorem mem_range_face_bot_iff {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
    {i : N →+ V} (hi : IsIntegralLattice i) {σ : PointedCone ℝ V} (hσ : IsToricCone i σ)
    (y : affineToricScheme hi σ) :
    y ∈ Set.range (faceAffineToricSchemeMap hi hσ.salient.bot_isFaceOf) ↔
      ∀ m : dualSemigroup hi σ, y ∈ (PrimeSpectrum.basicOpen
        (MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : ℂ)) :
          Set (PrimeSpectrum (affineCoordinateRing hi σ))) := by
  constructor
  · rintro ⟨x, rfl⟩ m
    have h1 : -(m : N →+ ℤ) ∈ dualSemigroup hi (⊥ : PointedCone ℝ V) := by
      rw [dualSemigroup_bot]
      trivial
    have h2 : IsUnit (faceAffineCoordinateRingMap hi hσ.salient.bot_isFaceOf
        (MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : ℂ))) := by
      rw [faceAffineCoordinateRingMap_single]
      refine IsUnit.of_mul_eq_one (MonoidAlgebra.single (Multiplicative.ofAdd ⟨_, h1⟩) 1) ?_
      rw [MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add]
      exact congrArg (fun a => MonoidAlgebra.single (Multiplicative.ofAdd a) (1 : ℂ))
        (Subtype.ext (add_neg_cancel _))
    rw [faceAffineToricSchemeMap_def]
    let x' : PrimeSpectrum (affineCoordinateRing hi (⊥ : PointedCone ℝ V)) := x
    exact fun h => x'.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h h2)
  · intro h
    obtain ⟨m, hm, hker⟩ := hσ.rational.exists_mem_dualSemigroup_inf_ker_eq hi
      hσ.salient.bot_isFaceOf
    have h1 : ∀ (τ : PointedCone ℝ V) (hτ : τ.IsFaceOf σ),
        σ ⊓ PointedCone.ofSubmodule (LinearMap.ker (hi.realCharacter m)) = τ →
          y ∈ Set.range (faceAffineToricSchemeMap hi hτ) := by
      rintro _ hτ rfl
      exact (range_faceAffineToricSchemeMap hi hσ.rational.fg ⟨m, hm⟩).ge (h ⟨m, hm⟩)
    exact h1 _ _ hker

/-- Let `S` be a monoid of integral vectors of length `n` cut out by finitely many linear forms, such
that every vector is a difference of elements of `S`, and let `w` be a vector of weights. The
spectrum of the algebra of `S` is a toric variety `Y`, and `𝔾ₘ` acts on it through the torus such
that the monomial of `x` has weight `∑ i, x i * w i`. If the weights have no common stabilizer, `𝔾ₘ`
is a subgroup of the torus. The torus of `Y` is the locus where all monomials are invertible. -/
theorem exists_toric_target_of_submonoid (n : ℕ) (w : Fin n → ℤ) (S : AddSubmonoid (Fin n → ℤ))
    (L : Finset (Fin n → ℤ)) (hL : ∀ x, x ∈ S ↔ ∀ l ∈ L, 0 ≤ ∑ i, l i * x i)
    (hS : ∀ x, ∃ a ∈ S, a + x ∈ S) :
    ∃ (Y : ToricVarietyOver 𝐒) (_ : IsAffine Y.X.left)
      (sub : 𝔾 ⟶ (splitTorusOver 𝐒 (ULift.{0} (Fin Y.rank))).X) (_ : IsMonHom sub)
      (κ : Y.X.left ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ S))) (_ : IsIso κ),
      κ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ S))) = Y.X.hom ∧
      (∀ actY : ModObj 𝔾 Y.X, actY = (let := Y.action; Mod.scalarRestriction sub Y.X) →
        ∀ x : S, IsWeightFunction ℂ Y.X (∑ i, (x : Fin n → ℤ) i * w i)
          (weightedSpecPullback κ (AddMonoidAlgebra.single x 1))) ∧
      ((∀ t : ℂˣ, (∀ i, t ^ w i = 1) → t = 1) → Mono sub) ∧
      ∀ y : Y.X.left, y ∈ Set.range Y.embedding.left ↔
        ∀ x : S, κ y ∈ (PrimeSpectrum.basicOpen (AddMonoidAlgebra.single x (1 : ℂ)) :
          Set (PrimeSpectrum (AddMonoidAlgebra ℂ S))) := by
  have hi := isIntegralLattice_intCast_compLeft (Fin n)
  obtain ⟨c, hcv, hc⟩ := exists_vector_equiv_character n
  -- the monoid as a monoid of characters of the lattice
  obtain ⟨σ, hσ, hσS⟩ := exists_isToricCone_dualSemigroup_eq hi (S.map c.toAddMonoidHom) L (by
    intro m
    obtain ⟨x, rfl⟩ := c.surjective m
    have h1 : c x ∈ S.map c.toAddMonoidHom ↔ x ∈ S :=
      ⟨fun ⟨y, hy, h⟩ => c.injective h ▸ hy, fun h => ⟨x, h, rfl⟩⟩
    rw [h1, hL]
    refine forall₂_congr fun l _ => ?_
    rw [hcv, Finset.sum_congr rfl fun i _ => mul_comm (l i) (x i)]) (by
    intro m
    obtain ⟨x, rfl⟩ := c.surjective m
    obtain ⟨a, ha, hax⟩ := hS x
    exact ⟨c a, ⟨a, ha, rfl⟩, ⟨a + x, hax, map_add c a x⟩⟩)
  have hmem : ∀ x : S, c x ∈ dualSemigroup hi σ := fun x => hσS.ge ⟨x, x.2, rfl⟩
  let u : S ≃+ dualSemigroup hi σ :=
    { toFun := fun x => ⟨c x, hmem x⟩
      invFun := fun m => ⟨c.symm m, by
        obtain ⟨x, hx, h⟩ := hσS.le m.2
        exact (c.symm_apply_eq.mpr h.symm).symm ▸ hx⟩
      left_inv := fun x => Subtype.ext (c.symm_apply_apply x)
      right_inv := fun m => Subtype.ext (c.apply_symm_apply m)
      map_add' := fun x y => Subtype.ext (map_add c _ _) }
  let r : AddMonoidAlgebra ℂ S ≃ₐ[ℂ] affineCoordinateRing hi σ :=
    (AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ S).trans
      (MonoidAlgebra.domCongr ℂ ℂ (AddEquiv.toMultiplicative u))
  have hr : ∀ x : S, r (AddMonoidAlgebra.single x 1) =
      MonoidAlgebra.single (Multiplicative.ofAdd ⟨c x, hmem x⟩) 1 := fun x => by
    rw [AlgEquiv.trans_apply, AddMonoidAlgebra.toMultiplicativeAlgEquiv_single,
      MonoidAlgebra.domCongr_single]
    rfl
  obtain ⟨Y, θ, sub, hsub, hmono, hact, hrange⟩ := exists_affine_toricVarietyOver_range hi hσ n
    (weightedSplitDenseIso n) (weightedSplitDenseIso_hom_isMonHom n) (weightedGmToDense w)
    (weightedGmToDense_isMonHom w)
  have hθ : IsIso θ.hom.left := ((Over.forget 𝐒).mapIso θ).isIso_hom
  have haff : IsAffine ((affineToricScheme hi σ).asOver 𝐒).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (affineCoordinateRing hi σ))))
  let ρ : Spec (CommRingCat.of (affineCoordinateRing hi σ)) ⟶
      Spec (CommRingCat.of (AddMonoidAlgebra ℂ S)) :=
    Spec.map (CommRingCat.ofHom (r : AddMonoidAlgebra ℂ S →+* affineCoordinateRing hi σ))
  have hρ : IsIso ρ := by
    have h1 : IsIso (CommRingCat.ofHom (r : AddMonoidAlgebra ℂ S →+* affineCoordinateRing hi σ)) :=
      r.toRingEquiv.toCommRingCatIso.isIso_hom
    infer_instance
  let θ' : Y.X.left ⟶ Spec (CommRingCat.of (affineCoordinateRing hi σ)) := θ.hom.left
  have hθ' : IsIso θ' := hθ
  have hκpull : ∀ {W : Scheme.{0}} (v : W ⟶ Y.X.left) (x : S),
      v.appTop (weightedSpecPullback (θ' ≫ ρ) (AddMonoidAlgebra.single x 1)) =
        weightedSpecPullback (v ≫ θ')
          (MonoidAlgebra.single (Multiplicative.ofAdd ⟨c x, hmem x⟩) 1) := by
    intro W v x
    rw [← weightedSpecPullback_precomp, ← Category.assoc, weightedSpecPullback_comp, ← hr]
    rfl
  refine ⟨Y, IsAffine.of_isIso θ.hom.left, sub, hsub, θ' ≫ ρ, inferInstance, ?_, ?_,
    fun h => hmono (mono_weightedGmToDense h), ?_⟩
  · have h1 : ρ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ S))) =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (affineCoordinateRing hi σ))) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      exact congrArg (fun k => Spec.map (CommRingCat.ofHom k)) r.toAlgHom.comp_algebraMap
    rw [Category.assoc, h1]
    exact Over.w θ.hom
  · intro actY hactY x
    refine isWeightFunction_iff.mpr fun C _ _ t v a ha => ?_
    subst hactY
    let := Y.action
    have h1 : (let := Mod.scalarRestriction sub Y.X; t • v) = (t ≫ sub) • v := by
      change lift t v ≫ (sub ▷ Y.X ≫ γ[(splitTorusOver 𝐒 (ULift.{0} (Fin Y.rank))).X, Y.X]) =
        lift (t ≫ sub) v ≫ γ[(splitTorusOver 𝐒 (ULift.{0} (Fin Y.rank))).X, Y.X]
      rw [← Category.assoc, lift_whiskerRight]
    have h2 : ((t ≫ sub) • v).left ≫ θ' =
        ((t ≫ weightedGmToDense w) • (v ≫ θ.hom)).left := congrArg CommaMorphism.left (hact _ t v)
    refine (congrArg (fun k : (Spec (CommRingCat.of C)).asOver 𝐒 ⟶ Y.X => k.left.appTop
      (weightedSpecPullback (θ' ≫ ρ) (AddMonoidAlgebra.single x 1))) h1).trans ?_
    rw [hκpull] at ha ⊢
    rw [h2, weightedSmul_left]
    refine (weightedSpecPullback_affineToricSchemeAction hi σ _ _ _ _).trans ?_
    rw [weightedSpecPullback_weightedGmToDense c hc t x]
    refine (congrArg _ ha).trans ?_
    exact (map_mul (Scheme.ΓSpecIso (CommRingCat.of C)).inv.hom _ _).symm
  · intro y
    have h1 : y ∈ Set.range Y.embedding.left ↔
        θ' y ∈ Set.range (faceAffineToricSchemeMap hi hσ.salient.bot_isFaceOf) := by
      rw [← hrange]
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨z, Scheme.Hom.comp_apply _ _ _⟩
      · rintro ⟨z, hz⟩
        exact ⟨z, θ'.isOpenEmbedding.injective ((Scheme.Hom.comp_apply _ _ _).symm.trans hz)⟩
    rw [h1, mem_range_face_bot_iff hi hσ]
    have h2 : ∀ x : S, (θ' ≫ ρ) y ∈ (PrimeSpectrum.basicOpen (AddMonoidAlgebra.single x (1 : ℂ)) :
        Set (PrimeSpectrum (AddMonoidAlgebra ℂ S))) ↔ θ' y ∈ (PrimeSpectrum.basicOpen
          (MonoidAlgebra.single (Multiplicative.ofAdd (u x)) (1 : ℂ)) :
            Set (PrimeSpectrum (affineCoordinateRing hi σ))) := by
      intro x
      rw [show MonoidAlgebra.single (Multiplicative.ofAdd (u x)) (1 : ℂ) =
        r (AddMonoidAlgebra.single x 1) from (hr x).symm]
      rfl
    exact ⟨fun h x => (h2 x).mpr (h (u x)), fun h m => by
      have h3 := (h2 (u.symm m)).mp (h (u.symm m))
      rwa [u.apply_symm_apply] at h3⟩

end HodgeAtoms
