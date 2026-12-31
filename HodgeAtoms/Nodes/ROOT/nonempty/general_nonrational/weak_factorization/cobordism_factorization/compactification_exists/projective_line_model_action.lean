module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.projective_line_scaling
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.scaling_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.character_twist

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.projectiveLine
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

universe u

variable {K : Type} [Field K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))
set_option quotPrecheck false in
local notation "χ" => rankOneTorusCharacterOnOpen
  (𝟙 (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))).left) ⊤ 1
set_option quotPrecheck false in
local notation "τ" =>
  (Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial K))).inv (LaurentPolynomial.T 1)

/-- The action of a point of the rank-one torus on a point of the affine line multiplies the
coordinate by the weight-one character of the torus point. -/
theorem exists_affineLine_pointAction (T : Over 𝐒) :
    ∃ (act : ModObj 𝐆 (Over.mk ((AffineSpace PUnit T.left ↘ T.left) ≫ T.hom)))
      (x : T ⟶ Over.mk ((AffineSpace PUnit T.left ↘ T.left) ≫ T.hom)),
      x.left.appTop (AffineSpace.coord T.left PUnit.unit) = 1 ∧
      ∀ (c : T ⟶ 𝐆) (z : T ⟶ Over.mk ((AffineSpace PUnit T.left ↘ T.left) ≫ T.hom)),
        (letI := act; (c • z).left.appTop (AffineSpace.coord T.left PUnit.unit) =
          c.left.appTop χ * z.left.appTop (AffineSpace.coord T.left PUnit.unit)) := by
  obtain ⟨act, -, hcoord, -⟩ := exists_scalingAction_affineSpace (K := K) T.hom
  let x : T ⟶ Over.mk ((AffineSpace PUnit T.left ↘ T.left) ≫ T.hom) :=
    Over.homMk (AffineSpace.homOfVector (𝟙 T.left) (fun _ => 1)) (by
      show AffineSpace.homOfVector (𝟙 T.left) (fun _ => 1) ≫
        (AffineSpace PUnit T.left ↘ T.left) ≫ T.hom = T.hom
      rw [AffineSpace.homOfVector_over_assoc, Category.id_comp])
  refine ⟨act, x, AffineSpace.homOfVector_appTop_coord _ _ _, fun c z => ?_⟩
  let := act
  have hfst : (lift c z).left ≫
      (fst 𝐆 (Over.mk ((AffineSpace PUnit T.left ↘ T.left) ≫ T.hom))).left = c.left :=
    congrArg Over.Hom.left (lift_fst c z)
  have hsnd : (lift c z).left ≫
      (snd 𝐆 (Over.mk ((AffineSpace PUnit T.left ↘ T.left) ≫ T.hom))).left = z.left :=
    congrArg Over.Hom.left (lift_snd c z)
  rw [CategoryTheory.Hom.smul_def, Over.comp_left, Scheme.Hom.comp_appTop,
    CategoryTheory.ConcreteCategory.comp_apply, hcoord, map_mul]
  congr 1
  · rw [← CategoryTheory.ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, hfst]
  · rw [← CategoryTheory.ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, hsnd]

/-- The weight-one character of the rank-one torus is multiplicative on points. -/
theorem torusCharacter_appTop_mul {T : Over 𝐒} (a b : T ⟶ 𝐆) :
    (a * b).left.appTop χ = a.left.appTop χ * b.left.appTop χ := by
  obtain ⟨act, x, hx, h⟩ := exists_affineLine_pointAction (K := K) T
  let := act
  have e := congrArg (fun z : T ⟶ Over.mk ((AffineSpace PUnit T.left ↘ T.left) ≫ T.hom) =>
    z.left.appTop (AffineSpace.coord T.left PUnit.unit)) (mul_smul a b x)
  simpa only [h, hx, mul_one] using e

/-- The weight-one character of the rank-one torus is `1` at the unit point. -/
theorem torusCharacter_appTop_one (T : Over 𝐒) :
    (1 : T ⟶ 𝐆).left.appTop χ = 1 := by
  obtain ⟨act, x, hx, h⟩ := exists_affineLine_pointAction (K := K) T
  let := act
  have e := congrArg (fun z : T ⟶ Over.mk ((AffineSpace PUnit T.left ↘ T.left) ≫ T.hom) =>
    z.left.appTop (AffineSpace.coord T.left PUnit.unit)) (one_smul (T ⟶ 𝐆) x)
  simpa only [h, hx, mul_one] using e

/-- A morphism to `Spec R` and a unit global function determine a point of the Laurent
parameter scheme with that parameter. -/
theorem exists_scalingBase_point {R : Type u} [CommRing R] {Z : Scheme.{u}}
    (s : Z ⟶ Spec (.of R)) (v : Γ(Z, ⊤)ˣ) :
    ∃ g : Z ⟶ scalingBase R, g ≫ scalingToBase R = s ∧
      g.appTop ((Scheme.ΓSpecIso (.of (LaurentPolynomial R))).inv (LaurentPolynomial.T 1)) =
        (v : Γ(Z, ⊤)) := by
  set φ : R →+* Γ(Z, ⊤) := ((Scheme.ΓSpecIso (.of R)).inv ≫ s.appTop).hom with hφ
  set f : LaurentPolynomial R →+* Γ(Z, ⊤) := LaurentPolynomial.eval₂ φ v with hf
  refine ⟨Z.toSpecΓ ≫ Spec.map (CommRingCat.ofHom f), ?_, ?_⟩
  · have hfφ : f.comp (algebraMap R (LaurentPolynomial R)) = φ := by
      apply RingHom.ext
      intro r
      rw [RingHom.comp_apply, ← LaurentPolynomial.C_eq_algebraMap, hf,
        LaurentPolynomial.eval₂_C]
    rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hfφ]
    exact (eq_toSpecΓ_comp_specMap_appTop s).symm
  · have h : (Scheme.ΓSpecIso (.of (LaurentPolynomial R))).inv ≫
        (Z.toSpecΓ ≫ Spec.map (CommRingCat.ofHom f)).appTop = CommRingCat.ofHom f := by
      rw [Scheme.Hom.comp_appTop, ← Scheme.ΓSpecIso_inv_naturality_assoc,
        Scheme.toSpecΓ_appTop, Iso.inv_hom_id, Category.comp_id]
    have h' := congrArg (fun k : CommRingCat.of (LaurentPolynomial R) ⟶ Γ(Z, ⊤) =>
      k.hom (LaurentPolynomial.T 1)) h
    refine h'.trans ?_
    show f (LaurentPolynomial.T 1) = (v : Γ(Z, ⊤))
    rw [hf, LaurentPolynomial.eval₂_T, zpow_one]

/-- The scaling action of the rank-one split torus on the projective line over `Y`, the base
change of the projective line over `K`: on points it applies the Laurent scaling family with
the weight-one character of the torus point as parameter, and keeps the point of `Y`. -/
theorem exists_scalingAction_projectiveLine {Y : Scheme.{0}} (y : Y ⟶ 𝐒) :
    ∃ (e : (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))).left ⟶ scalingBase K)
      (act : ModObj 𝐆 (Over.mk (pullback.snd (projectiveLine K ↘ 𝐒) y ≫ y))),
      e ≫ scalingToBase K = (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))).hom ∧
      e.appTop τ = χ ∧
      ∀ (T : Over 𝐒) (a : T ⟶ 𝐆)
        (x : T ⟶ Over.mk (pullback.snd (projectiveLine K ↘ 𝐒) y ≫ y)),
        (letI := act; (a • x).left ≫ pullback.snd (projectiveLine K ↘ 𝐒) y =
          x.left ≫ pullback.snd (projectiveLine K ↘ 𝐒) y) ∧
        ∀ h : (x.left ≫ pullback.fst (projectiveLine K ↘ 𝐒) y) ≫ (projectiveLine K ↘ 𝐒) =
            (a.left ≫ e) ≫ scalingToBase K,
          (letI := act; (a • x).left ≫ pullback.fst (projectiveLine K ↘ 𝐒) y =
            pullback.lift (x.left ≫ pullback.fst (projectiveLine K ↘ 𝐒) y) (a.left ≫ e) h ≫
              scaling K) := by
  have hu : IsUnit χ := by
    refine IsUnit.of_mul_eq_one (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ (-1)) ?_
    rw [← rankOneTorusCharacterOnOpen_add, show (1 : ℤ) + -1 = 0 by norm_num,
      rankOneTorusCharacterOnOpen_zero]
  obtain ⟨v, hv⟩ := hu
  obtain ⟨e, he, heτ⟩ := exists_scalingBase_point (R := K) 𝐆.hom v
  have hχ : e.appTop τ = χ := heτ.trans hv
  set X : Over 𝐒 := Over.mk (pullback.snd (projectiveLine K ↘ 𝐒) y ≫ y) with hX
  set p : X.left ⟶ projectiveLine K := pullback.fst (projectiveLine K ↘ 𝐒) y with hpdef
  set r : X.left ⟶ Y := pullback.snd (projectiveLine K ↘ 𝐒) y with hrdef
  have hpr : p ≫ (projectiveLine K ↘ 𝐒) = X.hom := pullback.condition
  have hbase : ∀ (T : Over 𝐒) (a : T ⟶ 𝐆) (x : T ⟶ X),
      (x.left ≫ p) ≫ (projectiveLine K ↘ 𝐒) = (a.left ≫ e) ≫ scalingToBase K := by
    intro T a x
    rw [Category.assoc, hpr, Category.assoc, he, Over.w, Over.w]
  have hcond : (pullback.lift ((snd 𝐆 X).left ≫ p) ((fst 𝐆 X).left ≫ e)
        (hbase _ (fst 𝐆 X) (snd 𝐆 X)) ≫ scaling K) ≫ (projectiveLine K ↘ 𝐒) =
      ((snd 𝐆 X).left ≫ r) ≫ y := by
    rw [Category.assoc, scaling_over, pullback.lift_fst_assoc, Category.assoc, hpr,
      Category.assoc]
    rfl
  let σ : 𝐆 ⊗ X ⟶ X :=
    Over.homMk (pullback.lift
      (pullback.lift ((snd 𝐆 X).left ≫ p) ((fst 𝐆 X).left ≫ e)
        (hbase _ (fst 𝐆 X) (snd 𝐆 X)) ≫ scaling K)
      ((snd 𝐆 X).left ≫ r) hcond) (by
        show pullback.lift _ _ hcond ≫ r ≫ y = (𝐆 ⊗ X).hom
        have h1 : pullback.lift _ _ hcond ≫ r = (snd 𝐆 X).left ≫ r := pullback.lift_snd _ _ _
        rw [← Category.assoc, h1, Category.assoc]
        exact Over.w (snd 𝐆 X))
  have hσr : ∀ (T : Over 𝐒) (a : T ⟶ 𝐆) (x : T ⟶ X),
      (lift a x ≫ σ).left ≫ r = x.left ≫ r := by
    intro T a x
    have hsnd : (lift a x).left ≫ (snd 𝐆 X).left = x.left :=
      congrArg Over.Hom.left (lift_snd a x)
    have h1 : σ.left ≫ r = (snd 𝐆 X).left ≫ r := pullback.lift_snd _ _ _
    rw [Over.comp_left, Category.assoc, h1, ← Category.assoc, hsnd]
  have hσp : ∀ (T : Over 𝐒) (a : T ⟶ 𝐆) (x : T ⟶ X),
      (lift a x ≫ σ).left ≫ p =
        pullback.lift (x.left ≫ p) (a.left ≫ e) (hbase T a x) ≫ scaling K := by
    intro T a x
    have hfst : (lift a x).left ≫ (fst 𝐆 X).left = a.left :=
      congrArg Over.Hom.left (lift_fst a x)
    have hsnd : (lift a x).left ≫ (snd 𝐆 X).left = x.left :=
      congrArg Over.Hom.left (lift_snd a x)
    have h1 : σ.left ≫ p = pullback.lift ((snd 𝐆 X).left ≫ p) ((fst 𝐆 X).left ≫ e)
        (hbase _ (fst 𝐆 X) (snd 𝐆 X)) ≫ scaling K := pullback.lift_fst _ _ _
    rw [Over.comp_left, Category.assoc, h1, ← Category.assoc]
    congr 1
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ← Category.assoc, hsnd]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ← Category.assoc, hfst]
  have hpar : ∀ (T : Over 𝐒) (a : T ⟶ 𝐆),
      (a.left ≫ e).appTop τ = a.left.appTop χ := by
    intro T a
    rw [Scheme.Hom.comp_appTop, CategoryTheory.ConcreteCategory.comp_apply, hχ]
  have hone : ∀ (T : Over 𝐒) (x : T ⟶ X), lift (1 : T ⟶ 𝐆) x ≫ σ = x := by
    intro T x
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · show (lift (1 : T ⟶ 𝐆) x ≫ σ).left ≫ p = x.left ≫ p
      rw [hσp]
      exact scaling_lift_one K _ _ _ (by rw [hpar, torusCharacter_appTop_one])
    · exact hσr T 1 x
  have hmul : ∀ (T : Over 𝐒) (a b : T ⟶ 𝐆) (x : T ⟶ X),
      lift (a * b) x ≫ σ = lift a (lift b x ≫ σ) ≫ σ := by
    intro T a b x
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · show (lift (a * b) x ≫ σ).left ≫ p = (lift a (lift b x ≫ σ) ≫ σ).left ≫ p
      rw [hσp, hσp]
      have h2 : (pullback.lift (x.left ≫ p) (b.left ≫ e) (hbase T b x) ≫ scaling K) ≫
          (projectiveLine K ↘ 𝐒) = (a.left ≫ e) ≫ scalingToBase K := by
        rw [← hσp]
        exact hbase T a (lift b x ≫ σ)
      have hm : ((a * b).left ≫ e).appTop τ =
          (b.left ≫ e).appTop τ * (a.left ≫ e).appTop τ := by
        rw [hpar, hpar, hpar, torusCharacter_appTop_mul, mul_comm]
      rw [← scaling_lift_comp K (x.left ≫ p) (b.left ≫ e) (a.left ≫ e) ((a * b).left ≫ e)
        (hbase T b x) h2 (hbase T (a * b) x) hm]
      congr 1
      apply pullback.hom_ext
      · rw [pullback.lift_fst, pullback.lift_fst, hσp]
      · rw [pullback.lift_snd, pullback.lift_snd]
    · show (lift (a * b) x ≫ σ).left ≫ r = (lift a (lift b x ≫ σ) ≫ σ).left ≫ r
      rw [hσr, hσr, hσr]
  have hunit : (η[𝐆] ▷ X) ≫ σ = (λ_ X).hom := by
    have h1 : η[𝐆] ▷ X = lift (1 : 𝟙_ (Over 𝐒) ⊗ X ⟶ 𝐆) (snd _ _) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [whiskerRight_fst, lift_fst, CategoryTheory.Hom.one_def,
          toUnit_unique (toUnit _) (fst (𝟙_ (Over 𝐒)) X)]
      · rw [whiskerRight_snd, lift_snd]
    rw [h1, hone, leftUnitor_hom]
  have hassoc : (μ[𝐆] ▷ X) ≫ σ = (α_ 𝐆 𝐆 X).hom ≫ (𝐆 ◁ σ) ≫ σ := by
    set a : (𝐆 ⊗ 𝐆) ⊗ X ⟶ 𝐆 := fst (𝐆 ⊗ 𝐆) X ≫ fst 𝐆 𝐆 with ha
    set b : (𝐆 ⊗ 𝐆) ⊗ X ⟶ 𝐆 := fst (𝐆 ⊗ 𝐆) X ≫ snd 𝐆 𝐆 with hb
    have h1 : μ[𝐆] ▷ X = lift (a * b) (snd (𝐆 ⊗ 𝐆) X) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [whiskerRight_fst, lift_fst, CategoryTheory.Hom.mul_def, ha, hb, ← comp_lift,
          lift_fst_snd, Category.comp_id]
      · rw [whiskerRight_snd, lift_snd]
    have h2 : (α_ 𝐆 𝐆 X).hom ≫ (𝐆 ◁ σ) =
        lift a (lift b (snd (𝐆 ⊗ 𝐆) X) ≫ σ) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, whiskerLeft_fst, lift_fst, associator_hom_fst, ha]
      · have h3 : (α_ 𝐆 𝐆 X).hom ≫ snd 𝐆 (𝐆 ⊗ X) = lift b (snd (𝐆 ⊗ 𝐆) X) := by
          apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, associator_hom_snd_fst, lift_fst, hb]
          · rw [Category.assoc, associator_hom_snd_snd, lift_snd]
        rw [Category.assoc, whiskerLeft_snd, lift_snd, ← Category.assoc, h3]
    rw [h1, hmul, ← Category.assoc, h2]
  refine ⟨e, ModObj.mk σ hunit hassoc, he, hχ, fun T a x => ⟨?_, fun h => ?_⟩⟩
  · exact hσr T a x
  · exact hσp T a x

end HodgeAtoms

end
