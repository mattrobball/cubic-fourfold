module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».gm_weight_function
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_over_ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.toric_target_points
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.«def».gm_weight_function.api
import HodgeAtoms.Nodes.«def».gm_weight_function.linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.induced_quotient_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.affine_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.toroidal_chart.monoid_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.toroidal_chart.quotient_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.toroidal_chart.toric_target

/-!
# A toric chart from a base change of monoid algebras

Let `V` be an affine scheme with an action of the multiplicative group and a strongly étale morphism
to the spectrum of the algebra of a monoid `E`. Let `V' ⟶ V` be equivariant such that the functions
on `V'` are the base change of those on `V` along a homogeneous homomorphism from the algebra of `E`
to the algebra of a monoid `P'`. Then `V'` has a strongly étale morphism to the toric variety of
`P'`.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝔾" => Grp.X (multiplicativeGroupScheme ℂ)

/-- The composite of an equivariant morphism with an invariant one is invariant. -/
private theorem smul_comp_of_isModHom {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {G A B Q : C} [MonObj G] [actA : ModObj G A] [actB : ModObj G B] (f : A ⟶ B)
    [hf : IsModHom G f] (q : B ⟶ Q) (hq : actB.smul ≫ q = snd G B ≫ q) :
    actA.smul ≫ f ≫ q = snd G A ≫ f ≫ q := by
  have h1 : actA.smul ≫ f = G ◁ f ≫ actB.smul := hf.smul_hom
  rw [← Category.assoc, h1, Category.assoc, hq, ← Category.assoc, whiskerLeft_snd, Category.assoc]

/-- The nonvanishing locus of the pullback of a function on a spectrum. -/
private theorem mem_basicOpen_weightedSpecPullback_iff {V : Scheme.{0}} {R : CommRingCat.{0}}
    (h : V ⟶ Spec R) (r : R) (v : V) :
    v ∈ V.basicOpen (weightedSpecPullback h r) ↔
      h v ∈ (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R)) := by
  rw [weightedSpecPullback_apply, ← Scheme.preimage_basicOpen_top h, basicOpen_eq_of_affine]
  rfl

/-- The pullback along the morphism to a spectrum given by a ring homomorphism. -/
private theorem weightedSpecPullback_isoSpec {V : Scheme.{0}} [IsAffine V] {R : CommRingCat.{0}}
    (ψ : R →+* Γ(V, ⊤)) (r : R) :
    weightedSpecPullback (V.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom ψ)) r = ψ r :=
  (weightedSpecPullback_comp _ _ _).trans (weightedSpecPullback_toSpecΓ _)

/-- The pullback of a constant along a morphism to the spectrum of a monoid algebra over the base is
the constant. -/
private theorem weightedSpecPullback_const {S : Type} [AddCommMonoid S] {X : Over 𝐒}
    (k : X.left ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ S)))
    (hk : k ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ S))) = X.hom) (c : ℂ) :
    weightedSpecPullback k (algebraMap ℂ (AddMonoidAlgebra ℂ S) c) =
      weightedSpecPullback (R := CommRingCat.of ℂ) X.hom c := by
  refine (weightedSpecPullback_comp (R := CommRingCat.of ℂ) k (CommRingCat.ofHom
    (algebraMap ℂ (AddMonoidAlgebra ℂ S))) c).symm.trans ?_
  exact congrArg (fun k : X.left ⟶ Spec (CommRingCat.of ℂ) => weightedSpecPullback k c) hk

/-- Constants pull back to constants. -/
private theorem appTop_const {V X : Over 𝐒} (f : V ⟶ X) (c : ℂ) :
    f.left.appTop (weightedSpecPullback (R := CommRingCat.of ℂ) X.hom c) =
      weightedSpecPullback (R := CommRingCat.of ℂ) V.hom c :=
  (weightedSpecPullback_precomp (R := CommRingCat.of ℂ) f.left X.hom c).symm.trans
    (congrArg (fun k : V.left ⟶ Spec (CommRingCat.of ℂ) => weightedSpecPullback k c) (Over.w f))

/-- A homomorphism from a monoid algebra to the functions on an affine scheme which respects the
constants comes from a morphism over the base to a scheme isomorphic to the spectrum of the monoid
algebra. -/
private theorem exists_hom_of_ringHom {S : Type} [AddCommMonoid S] (V X : Over 𝐒) [IsAffine V.left]
    (κ : X.left ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ S))) [IsIso κ]
    (hκ : κ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ S))) = X.hom)
    (ψ : AddMonoidAlgebra ℂ S →+* Γ(V.left, ⊤))
    (hc : ∀ c, ψ (algebraMap ℂ (AddMonoidAlgebra ℂ S) c) =
      weightedSpecPullback (R := CommRingCat.of ℂ) V.hom c) :
    ∃ θ : V ⟶ X, θ.left ≫ κ = V.left.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom ψ) := by
  have h1 : V.left.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom ψ) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ S))) = V.hom := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    refine hom_ext_weightedSpecPullback (R := CommRingCat.of ℂ) fun c => ?_
    exact (weightedSpecPullback_isoSpec (R := CommRingCat.of ℂ)
      (ψ.comp (algebraMap ℂ (AddMonoidAlgebra ℂ S))) c).trans (hc c)
  have h2 : (V.left.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom ψ) ≫ inv κ) ≫ X.hom = V.hom := by
    rw [← hκ, Category.assoc, Category.assoc, IsIso.inv_hom_id_assoc]
    exact h1
  refine ⟨Over.homMk (V.left.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom ψ) ≫ inv κ) h2, ?_⟩
  change (V.left.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom ψ) ≫ inv κ) ≫ κ = _
  rw [Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- The pullback along a composite equal to the morphism given by a ring homomorphism. -/
private theorem appTop_weightedSpecPullback_of_eq {V X : Scheme.{0}} [IsAffine V]
    {R : CommRingCat.{0}} (ψ : R →+* Γ(V, ⊤)) (θ : V ⟶ X) (κ : X ⟶ Spec R)
    (h : θ ≫ κ = V.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom ψ)) (r : R) :
    θ.appTop (weightedSpecPullback κ r) = ψ r := by
  rw [← weightedSpecPullback_precomp, h, weightedSpecPullback_isoSpec]

/-- Functions of the weights of the monomials on an affine scheme define an equivariant morphism to
the spectrum of a monoid algebra. -/
private theorem exists_equivariant_of_monomials {S : Type} [AddCommMonoid S] (V X : Over 𝐒)
    [IsAffine V.left] [ModObj 𝔾 V] [ModObj 𝔾 X]
    (κ : X.left ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ S))) [IsIso κ]
    (hκ : κ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ S))) = X.hom)
    (w : S → ℤ)
    (hX : ∀ x, IsWeightFunction ℂ X (w x) (weightedSpecPullback κ (AddMonoidAlgebra.single x 1)))
    (ψ : AddMonoidAlgebra ℂ S →+* Γ(V.left, ⊤))
    (hc : ∀ c, ψ (algebraMap ℂ (AddMonoidAlgebra ℂ S) c) =
      weightedSpecPullback (R := CommRingCat.of ℂ) V.hom c)
    (hψ : ∀ x, IsWeightFunction ℂ V (w x) (ψ (AddMonoidAlgebra.single x 1))) :
    ∃ θ : V ⟶ X, IsModHom 𝔾 θ ∧
      θ.left ≫ κ = V.left.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom ψ) := by
  obtain ⟨θ, hθ⟩ := exists_hom_of_ringHom V X κ hκ ψ hc
  refine ⟨θ, isModHom_of_weight_monomials V X κ hκ w hX θ fun x => ?_, hθ⟩
  have h1 := appTop_weightedSpecPullback_of_eq (R := CommRingCat.of (AddMonoidAlgebra ℂ S)) ψ θ.left
    κ hθ (AddMonoidAlgebra.single x 1)
  rw [h1]
  exact hψ x

/-- A homogeneous homomorphism of monoid algebras defines an equivariant morphism of their
spectra. -/
private theorem exists_equivariant_of_homogeneous {S S₀ : Type} [AddCommMonoid S]
    [AddCommMonoid S₀] (Y Y₀ : Over 𝐒) [IsAffine Y.left] [ModObj 𝔾 Y] [ModObj 𝔾 Y₀]
    (κ : Y.left ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ S)))
    (hκ : κ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ S))) = Y.hom)
    (κ₀ : Y₀.left ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ S₀))) [IsIso κ₀]
    (hκ₀ : κ₀ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ S₀))) = Y₀.hom)
    (w : S → ℤ) (w₀ : S₀ → ℤ)
    (hY : ∀ x, IsWeightFunction ℂ Y (w x) (weightedSpecPullback κ (AddMonoidAlgebra.single x 1)))
    (hY₀ : ∀ x, IsWeightFunction ℂ Y₀ (w₀ x)
      (weightedSpecPullback κ₀ (AddMonoidAlgebra.single x 1)))
    (J : AddMonoidAlgebra ℂ S₀ →ₐ[ℂ] AddMonoidAlgebra ℂ S)
    (hJ : ∀ x, J (AddMonoidAlgebra.single x 1) ∈ AddMonoidAlgebra.gradeBy ℂ w (w₀ x)) :
    ∃ σ : Y ⟶ Y₀, IsModHom 𝔾 σ ∧
      σ.left ≫ κ₀ = κ ≫ Spec.map (CommRingCat.ofHom J.toRingHom) := by
  let h : AddMonoidAlgebra ℂ S →+* Γ(Y.left, ⊤) := κ.appTop.hom.comp
    (Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra ℂ S))).inv.hom
  have hh : ∀ r, h r = weightedSpecPullback κ r := fun r => (weightedSpecPullback_apply κ r).symm
  have hhc : ∀ c, h (algebraMap ℂ (AddMonoidAlgebra ℂ S) c) =
      weightedSpecPullback (R := CommRingCat.of ℂ) Y.hom c := fun c =>
    (hh _).trans (weightedSpecPullback_const κ hκ c)
  obtain ⟨σ, hσ, hσκ⟩ := exists_equivariant_of_monomials Y Y₀ κ₀ hκ₀ w₀ hY₀
    (h.comp J.toRingHom) (fun c => (congrArg h (J.commutes c)).trans (hhc c)) fun x =>
      isWeightFunction_of_mem_gradeBy w h
        (fun c => (hhc c).trans (weightedSpecPullback_apply (R := CommRingCat.of ℂ) Y.hom c))
        (fun y => (hh (AddMonoidAlgebra.single y 1)).symm ▸ hY y) (hJ x)
  refine ⟨σ, hσ, hom_ext_weightedSpecPullback fun r => ?_⟩
  have h1 := appTop_weightedSpecPullback_of_eq (R := CommRingCat.of (AddMonoidAlgebra ℂ S₀))
    (h.comp J.toRingHom) σ.left κ₀ hσκ r
  refine (weightedSpecPullback_precomp σ.left κ₀ r).trans (h1.trans ((hh _).trans ?_))
  exact (weightedSpecPullback_comp κ (CommRingCat.ofHom J.toRingHom) r).symm

/-- A cocartesian square of the coordinate rings gives a cartesian square of affine schemes. -/
private theorem isPullback_of_isPushout_coordinates {V V' Y Y₀ : Scheme.{0}} [IsAffine V]
    [IsAffine V'] {R R' : Type} [CommRing R] [CommRing R'] (χ : R →+* Γ(V, ⊤)) (ψ : R' →+* Γ(V', ⊤))
    (J : R →+* R') (f : V' ⟶ V) (h : IsPushout (CommRingCat.ofHom χ) (CommRingCat.ofHom J) f.appTop
      (CommRingCat.ofHom ψ)) (κ : Y ⟶ Spec (CommRingCat.of R')) [IsIso κ]
    (κ₀ : Y₀ ⟶ Spec (CommRingCat.of R)) [IsIso κ₀] {θ : V' ⟶ Y} {φ : V ⟶ Y₀} {σ : Y ⟶ Y₀}
    (hθ : θ ≫ κ = V'.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom ψ))
    (hφ : φ ≫ κ₀ = V.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom χ))
    (hσ : σ ≫ κ₀ = κ ≫ Spec.map (CommRingCat.ofHom J)) : IsPullback f θ φ σ := by
  refine (isPullback_SpecMap_of_isPushout _ _ _ _ h).of_iso V'.isoSpec.symm V.isoSpec.symm
    (asIso κ).symm (asIso κ₀).symm (Scheme.isoSpec_inv_naturality f) ?_ ?_ ?_
  · change Spec.map (CommRingCat.ofHom ψ) ≫ inv κ = V'.isoSpec.inv ≫ θ
    rw [IsIso.comp_inv_eq, Category.assoc, hθ, Iso.inv_hom_id_assoc]
  · change Spec.map (CommRingCat.ofHom χ) ≫ inv κ₀ = V.isoSpec.inv ≫ φ
    rw [IsIso.comp_inv_eq, Category.assoc, hφ, Iso.inv_hom_id_assoc]
  · change Spec.map (CommRingCat.ofHom J) ≫ inv κ₀ = inv κ ≫ σ
    rw [IsIso.comp_inv_eq, Category.assoc, hσ, IsIso.inv_hom_id_assoc]

/-- Let `V` be an affine scheme with an action of `𝔾ₘ` and a quotient `QV`, and let `φ : V ⟶ Y₀` be
the base change of an étale morphism `QV ⟶ QY₀`, where `Y₀` is the spectrum of the algebra of a
monoid `E` of integral vectors, with the action for which the monomial of `x` has weight
`∑ i, x i * w i`. Let `V' ⟶ V` be an equivariant morphism of affine schemes, `P'` a monoid of
integral vectors cut out by finitely many linear forms and generating the lattice, and let the
functions on `V'` be the base change of the functions on `V` along a homogeneous homomorphism `J`
from the algebra of `E` to the algebra of `P'`. Then `V'` has an equivariant étale morphism to the
toric variety of `P'`, which is the base change of an étale morphism of the quotients. The preimage
of the torus is the locus where all monomials of `P'` are invertible. -/
theorem exists_toric_chart_of_isPushout (V QV Y₀ QY₀ V' QV' : Over 𝐒) [IsAffine V.left]
    [IsAffine QV.left] [IsAffine Y₀.left] [IsAffine QY₀.left] [IsAffine V'.left] [IsAffine QV'.left]
    [actV : ModObj 𝔾 V] [actY₀ : ModObj 𝔾 Y₀] [actV' : ModObj 𝔾 V'] (π : V ⟶ QV)
    (hπ : actV.smul ≫ π = snd 𝔾 V ≫ π) (q₀ : Y₀ ⟶ QY₀)
    (hq₀ : actY₀.smul ≫ q₀ = snd 𝔾 Y₀ ≫ q₀) (π' : V' ⟶ QV')
    (hπ' : actV'.smul ≫ π' = snd 𝔾 V' ≫ π') (hgood' : affineGoodQuotient 𝔾 V' QV' actV' π' hπ')
    (φ : V ⟶ Y₀) (g₀ : QV ⟶ QY₀) [hg₀ : Etale g₀.left]
    (hP₀ : IsPullback φ.left π.left q₀.left g₀.left) (f : V' ⟶ V) [hf : IsModHom 𝔾 f] {n : ℕ}
    (E P' : AddSubmonoid (Fin n → ℤ)) (w : Fin n → ℤ) (L : Finset (Fin n → ℤ))
    (hL : ∀ x, x ∈ P' ↔ ∀ l ∈ L, 0 ≤ ∑ i, l i * x i) (hP' : ∀ x, ∃ a ∈ P', a + x ∈ P')
    (κ₀ : Y₀.left ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ E))) [IsIso κ₀]
    (hκ₀ : κ₀ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ E))) = Y₀.hom)
    (hw₀ : ∀ x : E, IsWeightFunction ℂ Y₀ (∑ i, (x : Fin n → ℤ) i * w i)
      (weightedSpecPullback κ₀ (AddMonoidAlgebra.single x 1)))
    (J : AddMonoidAlgebra ℂ E →ₐ[ℂ] AddMonoidAlgebra ℂ P')
    (hJ : ∀ x : E, J (AddMonoidAlgebra.single x 1) ∈ AddMonoidAlgebra.gradeBy ℂ
      (fun y : P' => ∑ i, (y : Fin n → ℤ) i * w i) (∑ i, (x : Fin n → ℤ) i * w i))
    (ψ : AddMonoidAlgebra ℂ P' →+* Γ(V'.left, ⊤))
    (hψ : ∀ x : P', IsWeightFunction ℂ V' (∑ i, (x : Fin n → ℤ) i * w i)
      (ψ (AddMonoidAlgebra.single x 1)))
    (χ : AddMonoidAlgebra ℂ E →+* Γ(V.left, ⊤))
    (hχ : ∀ r, χ r = φ.left.appTop (weightedSpecPullback κ₀ r))
    (hpush : IsPushout (CommRingCat.ofHom χ) (CommRingCat.ofHom J.toRingHom) f.left.appTop
      (CommRingCat.ofHom ψ)) :
    ∃ (Y : ToricVarietyOver 𝐒) (_ : IsAffine Y.X.left)
      (sub : 𝔾 ⟶ (splitTorusOver 𝐒 (ULift.{0} (Fin Y.rank))).X) (_ : IsMonHom sub)
      (QY : Over 𝐒) (_ : IsAffine QY.left) (_ : IsIntegral QY.left)
      (_ : LocallyOfFiniteType QY.hom) (actY : ModObj 𝔾 Y.X)
      (_ : actY = (let := Y.action; Mod.scalarRestriction sub Y.X))
      (qY : Y.X ⟶ QY) (hqY : actY.smul ≫ qY = snd 𝔾 Y.X ≫ qY)
      (_ : affineGoodQuotient 𝔾 Y.X QY actY qY hqY) (θ : V' ⟶ Y.X) (g : QV' ⟶ QY),
      ((∀ t : ℂˣ, (∀ i, t ^ w i = 1) → t = 1) → Mono sub) ∧ IsModHom 𝔾 θ ∧ Etale θ.left ∧
      Etale g.left ∧ IsPullback θ.left π'.left qY.left g.left ∧
      (∀ v : V'.left, θ.left v ∈ Set.range Y.embedding.left ↔
        ∀ x : P', v ∈ V'.left.basicOpen (ψ (AddMonoidAlgebra.single x 1))) ∧
      ∃ κ : Y.X.left ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ P')), IsIso κ ∧
        κ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ P'))) = Y.X.hom ∧
        (∀ x : P', IsWeightFunction ℂ Y.X (∑ i, (x : Fin n → ℤ) i * w i)
          (weightedSpecPullback κ (AddMonoidAlgebra.single x 1))) ∧
        ∀ y : Y.X.left, y ∈ Set.range Y.embedding.left ↔ ∀ x : P',
          κ y ∈ (PrimeSpectrum.basicOpen (AddMonoidAlgebra.single x (1 : ℂ)) :
            Set (PrimeSpectrum (AddMonoidAlgebra ℂ P'))) := by
  obtain ⟨Y, hYa, sub, hsub, κ, hκi, hκS, hwY, hmono, htor⟩ :=
    exists_toric_target_of_submonoid n w P' L hL hP'
  obtain ⟨actY, hactY⟩ : ∃ actY : ModObj 𝔾 Y.X,
      actY = (let := Y.action; Mod.scalarRestriction sub Y.X) := ⟨_, rfl⟩
  have hwY' := hwY actY hactY
  have hYint := Y.integral
  have hYlft := Y.locallyOfFiniteType
  obtain ⟨QY, qY, hinvY, hQa, hQlft, hQint, hgoodY⟩ := exists_affineGoodQuotient_of_isAffine ℂ Y.X
  have hqY : actY.smul ≫ qY = snd 𝔾 Y.X ≫ qY := Over.OverMorphism.ext hinvY
  have hψc : ∀ c, ψ (algebraMap ℂ (AddMonoidAlgebra ℂ P') c) =
      weightedSpecPullback (R := CommRingCat.of ℂ) V'.hom c := fun c => by
    have h1 : f.left.appTop (χ (algebraMap ℂ (AddMonoidAlgebra ℂ E) c)) =
        ψ (J (algebraMap ℂ (AddMonoidAlgebra ℂ E) c)) :=
      ConcreteCategory.congr_hom hpush.w (algebraMap ℂ (AddMonoidAlgebra ℂ E) c)
    rw [J.commutes, hχ, weightedSpecPullback_const κ₀ hκ₀] at h1
    refine h1.symm.trans ((congrArg f.left.appTop (appTop_const φ c)).trans (appTop_const f c))
  -- the chart
  obtain ⟨θ, hθmod, hθκ⟩ := exists_equivariant_of_monomials V' Y.X κ hκS _ hwY' ψ hψc hψ
  have hθpull : ∀ r, weightedSpecPullback (θ.left ≫ κ) r = ψ r := fun r =>
    (weightedSpecPullback_precomp θ.left κ r).trans
      (appTop_weightedSpecPullback_of_eq (R := CommRingCat.of (AddMonoidAlgebra ℂ P')) ψ θ.left κ
        hθκ r)
  -- the morphism of toric varieties
  obtain ⟨σ, hσmod, hσκ⟩ := exists_equivariant_of_homogeneous Y.X Y₀ κ hκS κ₀ hκ₀ _ _ hwY' hw₀ J hJ
  -- the induced morphisms of the quotients
  obtain ⟨r, hr, -⟩ := lunaInducedQuotientMorphism ℂ 𝔾 Y.X QY QY₀ actY qY hqY hgoodY (σ ≫ q₀)
    (smul_comp_of_isModHom σ q₀ hq₀)
  obtain ⟨a, ha, -⟩ := lunaInducedQuotientMorphism ℂ 𝔾 V' QV' QV actV' π' hπ' hgood' (f ≫ π)
    (smul_comp_of_isModHom f π hπ)
  have hφχ : φ.left ≫ κ₀ = V.left.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom χ) :=
    hom_ext_weightedSpecPullback fun r => (weightedSpecPullback_precomp φ.left κ₀ r).trans
      ((hχ r).symm.trans (weightedSpecPullback_isoSpec χ r).symm)
  have hP₁ : IsPullback f.left θ.left φ.left σ.left :=
    isPullback_of_isPushout_coordinates χ ψ J.toRingHom f.left hpush κ κ₀ hθκ hφχ hσκ
  have hP₂ : IsPullback θ.left (π'.left ≫ a.left) (qY.left ≫ r.left) g₀.left := by
    have h1 : π'.left ≫ a.left = f.left ≫ π.left := congrArg CommaMorphism.left ha
    have h2 : qY.left ≫ r.left = σ.left ≫ q₀.left := congrArg CommaMorphism.left hr
    rw [h1, h2]
    exact hP₁.flip.paste_vert hP₀
  obtain ⟨g, hg, hP₃, hP₄⟩ := exists_quotient_base_change ℂ V' Y.X QV' QY π' hπ' hgood' qY hqY
    hgoodY θ g₀.left a.left r.left hP₂
  have hget : Etale g.left := MorphismProperty.of_isPullback (P := @Etale) hP₃.flip hg₀
  have hθet : Etale θ.left := MorphismProperty.of_isPullback (P := @Etale) hP₄.flip hget
  refine ⟨Y, hYa, sub, hsub, QY, hQa, hQint hYint, hQlft, actY, hactY, qY, hqY, hgoodY, θ, g, hmono,
    hθmod, hθet, hget, hP₄, fun v => (htor _).trans (forall_congr' fun x => ?_), κ, hκi, hκS, hwY',
    htor⟩
  rw [← hθpull, mem_basicOpen_weightedSpecPullback_iff, Scheme.Hom.comp_apply]

end HodgeAtoms
