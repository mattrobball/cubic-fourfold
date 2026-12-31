module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_over_ring
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points
public import TauCeti.Geometry.Toric.Algebraic.Cone.Basic
public import TauCeti.Geometry.Toric.Algebraic.DenseTorus
public import TauCeti.Geometry.Toric.Algebraic.TorusAction.Action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_sumihiro_chart.monomial_localization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_sumihiro_chart.semigroup_of_point
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Finiteness
import TauCeti.Geometry.Toric.Algebraic.FaceLocalization
import TauCeti.Geometry.Toric.Algebraic.Normal

/-!
# The affine toric scheme of a cone as a toric variety over `Spec ℂ`
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.Toric
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝔾" => Grp.X (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme ℂ)

/-- The coordinate ring of an affine toric scheme is a domain. -/
private theorem isDomain_affineCoordinateRing {N V : Type} [AddCommGroup N] [AddCommGroup V]
    [Module ℝ V] {i : N →+ V} (hi : IsIntegralLattice i) (σ : PointedCone ℝ V) :
    IsDomain (affineCoordinateRing hi σ) := by
  have := hi.free
  have := hi.finite
  have hfree : Module.Free ℤ (N →+ ℤ) :=
    Module.Free.of_equiv (addMonoidHomLequivInt (A := N) (B := ℤ) ℤ).symm
  have hfin : Module.Finite ℤ (N →+ ℤ) :=
    Module.Finite.equiv (addMonoidHomLequivInt (A := N) (B := ℤ) ℤ).symm
  have h1 := isDomain_monoidAlgebra_of_free (N →+ ℤ)
  exact (submonoidAlgebraMap_injective (dualSemigroup hi σ)).isDomain
    (submonoidAlgebraMap (dualSemigroup hi σ))

/-- The affine toric scheme of a rational cone is of finite type. -/
private theorem locallyOfFiniteType_affineToricScheme {N V : Type} [AddCommGroup N]
    [AddCommGroup V] [Module ℝ V] {i : N →+ V} (hi : IsIntegralLattice i) {σ : PointedCone ℝ V}
    (hσ : IsToricCone i σ) :
    LocallyOfFiniteType ((affineToricScheme hi σ).asOver 𝐒).hom := by
  have hfg : Monoid.FG (Multiplicative (dualSemigroup hi σ)) :=
    AddMonoid.fg_iff_mul_fg.mp (hσ.fg_dualSemigroup hi)
  have : Algebra.FiniteType ℂ (affineCoordinateRing hi σ) := by
    have : IsMulFG (Multiplicative (dualSemigroup hi σ)) := hfg
    exact MonoidAlgebra.finiteType_iff_fg.mpr inferInstance
  exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (show RingHom.FiniteType (algebraMap ℂ (affineCoordinateRing hi σ)) from
      RingHom.finiteType_algebraMap.mpr inferInstance)

/-- The inclusion of the dense torus into an affine toric scheme extends the multiplication. -/
private theorem whiskerLeft_face_smul {N V : Type} [AddCommGroup N] [AddCommGroup V]
    [Module ℝ V] {i : N →+ V} (hi : IsIntegralLattice i) {σ : PointedCone ℝ V}
    (hbot : (⊥ : PointedCone ℝ V).IsFaceOf σ) :
    ((denseTorusScheme hi).asOver 𝐒 ◁ (faceAffineToricSchemeMap hi hbot).asOver 𝐒) ≫
        (γ[(denseTorusScheme hi).asOver 𝐒, (affineToricScheme hi σ).asOver 𝐒] :
          (denseTorusScheme hi).asOver 𝐒 ⊗ (affineToricScheme hi σ).asOver 𝐒 ⟶ _) =
      μ[(denseTorusScheme hi).asOver 𝐒] ≫ (faceAffineToricSchemeMap hi hbot).asOver 𝐒 := by
  have h1 := (isModHom_faceAffineToricSchemeMap hi hbot).smul_hom
  rw [affineToricSchemeModObj_bot] at h1
  exact h1.symm

/-- Let `σ` be a strongly convex rational cone, let `e` be an isomorphism of groups from the split
torus of rank `n` to the dense torus of the affine toric scheme `X_σ`, and let `p` be a
homomorphism from `𝔾ₘ` to the dense torus. Then `X_σ` underlies a toric variety over `Spec ℂ`, and
`p` corresponds to a homomorphism `sub` from `𝔾ₘ` to its split torus acting in the same way. The
dense tori of the two agree. -/
theorem exists_affine_toricVarietyOver_range {N V : Type} [AddCommGroup N] [AddCommGroup V]
    [Module ℝ V] {i : N →+ V} (hi : IsIntegralLattice i) {σ : PointedCone ℝ V}
    (hσ : IsToricCone i σ) (n : ℕ)
    (e : (splitTorusOver 𝐒 (ULift.{0} (Fin n))).X ≅ (denseTorusScheme hi).asOver 𝐒)
    (he : IsMonHom e.hom) (p : 𝔾 ⟶ (denseTorusScheme hi).asOver 𝐒) (hp : IsMonHom p) :
    ∃ (Y : ToricVarietyOver 𝐒) (θ : Y.X ≅ (affineToricScheme hi σ).asOver 𝐒)
      (sub : 𝔾 ⟶ (splitTorusOver 𝐒 (ULift.{0} (Fin Y.rank))).X),
      IsMonHom sub ∧ (Mono p → Mono sub) ∧
      (∀ (W : Over 𝐒) (g : W ⟶ 𝔾) (f : W ⟶ Y.X),
        (let := Y.action; ((g ≫ sub) • f)) ≫ θ.hom = ((g ≫ p) • (f ≫ θ.hom))) ∧
      Set.range (Y.embedding ≫ θ.hom).left =
        Set.range (faceAffineToricSchemeMap hi hσ.salient.bot_isFaceOf) := by
  have hbot : (⊥ : PointedCone ℝ V).IsFaceOf σ := hσ.salient.bot_isFaceOf
  have hdom := isDomain_affineCoordinateRing hi σ
  have hdom0 := isDomain_affineCoordinateRing hi (⊥ : PointedCone ℝ V)
  have hint : IsIntegral ((affineToricScheme hi σ).asOver 𝐒).left :=
    inferInstanceAs (IsIntegral (Spec (CommRingCat.of (affineCoordinateRing hi σ))))
  have hno : TauCeti.AlgebraicGeometry.IsNormalScheme ((affineToricScheme hi σ).asOver 𝐒).left :=
    isNormalScheme_affineToricScheme hi σ
  have hopen : IsOpenImmersion (faceAffineToricSchemeMap hi hbot) :=
    hσ.rational.isOpenImmersion_faceAffineToricSchemeMap hi hbot
  have hiso : IsIso e.hom.left := ((Over.forget 𝐒).mapIso e).isIso_hom
  let emb : (splitTorusOver 𝐒 (ULift.{0} (Fin n))).X ⟶ (affineToricScheme hi σ).asOver 𝐒 :=
    e.hom ≫ (faceAffineToricSchemeMap hi hbot).asOver 𝐒
  have hemb : IsOpenImmersion emb.left := by
    change IsOpenImmersion (e.hom.left ≫ faceAffineToricSchemeMap hi hbot)
    exact @IsOpenImmersion.comp _ _ _ e.hom.left (faceAffineToricSchemeMap hi hbot) inferInstance
      hopen
  have hne : Nonempty (splitTorusOver 𝐒 (ULift.{0} (Fin n))).X.left := by
    have : Nonempty (denseTorusScheme hi) :=
      inferInstanceAs (Nonempty (PrimeSpectrum (affineCoordinateRing hi (⊥ : PointedCone ℝ V))))
    exact this.map e.inv.left
  let Y : ToricVarietyOver 𝐒 :=
    { rank := n
      X := (affineToricScheme hi σ).asOver 𝐒
      integral := hint
      separated := inferInstanceAs (IsSeparated (Spec.map _))
      locallyOfFiniteType := locallyOfFiniteType_affineToricScheme hi hσ
      quasiCompact := inferInstanceAs (QuasiCompact (Spec.map _))
      normal := hno
      embedding := emb
      embedding_isOpenImmersion := hemb
      embedding_dense := emb.left.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)
      action := Mod.scalarRestriction e.hom ((affineToricScheme hi σ).asOver 𝐒)
      action_extends_multiplication := by
        change (_ ◁ (e.hom ≫ (faceAffineToricSchemeMap hi hbot).asOver 𝐒)) ≫
          (e.hom ▷ (affineToricScheme hi σ).asOver 𝐒) ≫ γ[(denseTorusScheme hi).asOver 𝐒,
            (affineToricScheme hi σ).asOver 𝐒] =
          μ[(splitTorusOver 𝐒 (ULift.{0} (Fin n))).X] ≫ e.hom ≫
            (faceAffineToricSchemeMap hi hbot).asOver 𝐒
        rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whisker_exchange_assoc,
          whiskerLeft_face_smul, ← Category.assoc, ← tensorHom_def', IsMonHom.mul_hom_assoc] }
  have hinv : IsMonHom e.inv := inferInstance
  refine ⟨Y, Iso.refl _, p ≫ e.inv, ?_, ?_, ?_, ?_⟩
  · exact (inferInstance : IsMonHom (p ≫ e.inv))
  · intro hm
    exact mono_comp p e.inv
  · intro W g f
    change lift (g ≫ p ≫ e.inv) f ≫ ((e.hom ▷ (affineToricScheme hi σ).asOver 𝐒) ≫
      γ[(denseTorusScheme hi).asOver 𝐒, (affineToricScheme hi σ).asOver 𝐒]) ≫ 𝟙 _ =
      lift (g ≫ p) (f ≫ 𝟙 _) ≫ γ[(denseTorusScheme hi).asOver 𝐒, (affineToricScheme hi σ).asOver 𝐒]
    rw [Category.comp_id, Category.comp_id, lift_whiskerRight_assoc]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · change Set.range (emb ≫ 𝟙 _).left = _
    rw [Category.comp_id]
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨e.hom.left y, (Scheme.Hom.comp_apply _ _ _).symm⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨z, rfl⟩ := e.hom.left.surjective y
      exact ⟨z, Scheme.Hom.comp_apply _ _ _⟩

/-- Let `σ` be a strongly convex rational cone, let `e` be an isomorphism of groups from the split
torus of rank `n` to the dense torus of the affine toric scheme `X_σ`, and let `p` be a
homomorphism from `𝔾ₘ` to the dense torus. Then `X_σ` underlies a toric variety over `Spec ℂ`, and
`p` corresponds to a homomorphism `sub` from `𝔾ₘ` to its split torus acting in the same way. -/
theorem exists_affine_toricVarietyOver {N V : Type} [AddCommGroup N] [AddCommGroup V]
    [Module ℝ V] {i : N →+ V} (hi : IsIntegralLattice i) {σ : PointedCone ℝ V}
    (hσ : IsToricCone i σ) (n : ℕ)
    (e : (splitTorusOver 𝐒 (ULift.{0} (Fin n))).X ≅ (denseTorusScheme hi).asOver 𝐒)
    (he : IsMonHom e.hom) (p : 𝔾 ⟶ (denseTorusScheme hi).asOver 𝐒) (hp : IsMonHom p) :
    ∃ (Y : ToricVarietyOver 𝐒) (θ : Y.X ≅ (affineToricScheme hi σ).asOver 𝐒)
      (sub : 𝔾 ⟶ (splitTorusOver 𝐒 (ULift.{0} (Fin Y.rank))).X),
      IsMonHom sub ∧ (Mono p → Mono sub) ∧
      ∀ (W : Over 𝐒) (g : W ⟶ 𝔾) (f : W ⟶ Y.X),
        (let := Y.action; ((g ≫ sub) • f)) ≫ θ.hom = (g ≫ p) • (f ≫ θ.hom) := by
  obtain ⟨Y, θ, sub, h1, h2, h3, -⟩ := exists_affine_toricVarietyOver_range hi hσ n e he p hp
  exact ⟨Y, θ, sub, h1, h2, h3⟩

end HodgeAtoms
