module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.EtaleCoordinates
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.JacobiZariski
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree

public section

open CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct

namespace HodgeAtoms.Stack

universe u

/-- An opaque copy of `ULift ℤ` so that `Algebra ZBase R` has no `ULift.smulLeft` diamond. -/
private def ZBase : Type u := ULift.{u} ℤ

@[local instance_reducible]
private def zbaseCommRing : CommRing ZBase := ULift.commRing

attribute [local instance] zbaseCommRing

private def zbaseRingEquiv : ZBase.{u} ≃+* ℤ := ULift.ringEquiv

private def zbaseToULiftEquiv : ZBase.{u} ≃+* ULift.{u} ℤ := RingEquiv.refl (ULift.{u} ℤ)

/-- If `T` is finitely presented over `S`, `H¹(T/R) = 0`, and `T ⊗_S Ω[S/R] → Ω[T/R]` is bijective,
then `T` is étale over `S` (via the Jacobi–Zariski exact sequence). -/
private lemma algebra_etale_of_bijective_mapBaseChange
    {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [Algebra.FinitePresentation S T] [Subsingleton (Algebra.H1Cotangent R T)]
    (hbij : Function.Bijective (KaehlerDifferential.mapBaseChange R S T)) :
    Algebra.Etale S T := by
  have hsub_Ω : Subsingleton Ω[T⁄S] := by
    refine ⟨fun x y => ?_⟩
    suffices h0 : ∀ z : Ω[T⁄S], z = 0 by rw [h0 x, h0 y]
    intro z
    obtain ⟨w, rfl⟩ := KaehlerDifferential.map_surjective R S T z
    obtain ⟨v, rfl⟩ := hbij.2 w
    exact (KaehlerDifferential.exact_mapBaseChange_map R S T _).mpr ⟨v, rfl⟩
  have hsub_H1 : Subsingleton (Algebra.H1Cotangent S T) := by
    refine ⟨fun x y => ?_⟩
    suffices h0 : ∀ z : Algebra.H1Cotangent S T, z = 0 by rw [h0 x, h0 y]
    intro z
    have hδ0 : Algebra.H1Cotangent.δ R S T z = 0 := by
      apply hbij.1
      rw [map_zero]
      exact (Algebra.H1Cotangent.exact_δ_mapBaseChange R S T _).mpr ⟨z, rfl⟩
    obtain ⟨u, rfl⟩ := (Algebra.H1Cotangent.exact_map_δ R S T z).mp hδ0
    rw [Subsingleton.elim u 0, map_zero]
  have : Algebra.FormallyUnramified S T := ⟨hsub_Ω⟩
  have : Module.Projective T Ω[T⁄S] :=
    Module.Projective.of_basis (Module.Basis.empty (ι := Empty) Ω[T⁄S])
  have : Algebra.FormallySmooth S T :=
    (Algebra.formallySmooth_iff S T).mpr ⟨inferInstance, hsub_H1⟩
  have : Algebra.FormallyEtale S T :=
    Algebra.FormallyEtale.of_formallyUnramified_and_formallySmooth
  exact ⟨inferInstance, inferInstance⟩

/-- If `ψ : A ⊗[Z] R →+* B` is formally unramified, then the differentials `d(φ_t(a))`
for `a ∈ A` span `Ω[B/R]` as a `B`-module. -/
private lemma span_kaehler_eq_top_of_formallyUnramified_tensor
    {Z R A B : Type u} [CommRing Z] [CommRing R] [CommRing A] [CommRing B]
    [Algebra Z R] [Algebra Z A] [Algebra Z B]
    [Algebra R B] [IsScalarTower Z R B]
    (φ_t : A →ₐ[Z] B)
    (hfu : (Algebra.TensorProduct.lift φ_t
      ((Algebra.ofId R B).restrictScalars Z)
      (fun _ _ => Commute.all _ _)).toRingHom.FormallyUnramified) :
    Submodule.span B (Set.range fun a : A => KaehlerDifferential.D R B (φ_t a)) = ⊤ := by
  let S : Submodule B Ω[B⁄R] :=
    Submodule.span B (Set.range fun a : A => KaehlerDifferential.D R B (φ_t a))
  let δ : Derivation R B (Ω[B⁄R] ⧸ S) := S.mkQ.compDer (KaehlerDifferential.D R B)
  let ψ_alg : A ⊗[Z] R →ₐ[Z] B :=
    Algebra.TensorProduct.lift φ_t
      ((Algebra.ofId R B).restrictScalars Z)
      (fun _ _ => Commute.all _ _)
  let : Algebra (A ⊗[Z] R) B := ψ_alg.toRingHom.toAlgebra
  have : Algebra.FormallyUnramified (A ⊗[Z] R) B :=
    (RingHom.formallyUnramified_algebraMap).mp hfu
  have hδ_zero_on_ψ : ∀ c : A ⊗[Z] R, δ (algebraMap (A ⊗[Z] R) B c) = 0 := by
    intro c
    induction c using TensorProduct.inductionOn with
    | tmul a r =>
      have hval : algebraMap (A ⊗[Z] R) B (a ⊗ₜ[Z] r) = φ_t a * algebraMap R B r := by
        change ψ_alg (a ⊗ₜ[Z] r) = _
        simp [ψ_alg]
      rw [hval, δ.leibniz, δ.map_algebraMap, smul_zero, zero_add]
      have ha : δ (φ_t a) = 0 := by
        change S.mkQ (KaehlerDifferential.D R B (φ_t a)) = 0
        exact (Submodule.Quotient.mk_eq_zero S).mpr (Submodule.subset_span ⟨a, rfl⟩)
      rw [ha, smul_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  let δ' : Derivation (A ⊗[Z] R) B (Ω[B⁄R] ⧸ S) :=
    { toAddHom := δ.toAddHom
      map_one_eq_zero' := δ.map_one_eq_zero
      leibniz' := δ.leibniz
      map_smul' := fun c b => by
        change δ (algebraMap (A ⊗[Z] R) B c * b) =
          algebraMap (A ⊗[Z] R) B c • δ b
        rw [δ.leibniz, hδ_zero_on_ψ c, smul_zero, add_zero] }
  have hδ'_zero : ∀ b : B, δ' b = 0 := fun b => by
    have hsub : Subsingleton Ω[B⁄(A ⊗[Z] R)] :=
      Algebra.FormallyUnramified.subsingleton_kaehlerDifferential
    have hfac : δ' b =
        δ'.liftKaehlerDifferential (KaehlerDifferential.D (A ⊗[Z] R) B b) :=
      (δ'.liftKaehlerDifferential_comp_D b).symm
    rw [hfac, Subsingleton.elim (KaehlerDifferential.D (A ⊗[Z] R) B b) 0, map_zero]
  rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation R B, Submodule.span_le]
  rintro _ ⟨b, rfl⟩
  exact (Submodule.Quotient.mk_eq_zero S).mp (hδ'_zero b)

/-- Given a standard smooth `R`-algebra `B`, a prime `q` of `B`, and `φ_t : A →+* B` whose
differentials span `Ω[B/R]`, there exist `n`, `a : Fin n → A`, and `d ∉ q` such that
`R[X_1, ..., X_n] → B[1/d]` sending `X_i ↦ φ_t(a_i)` is étale. -/
private lemma exists_etale_mvPolynomial_from_generators
    {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R B] [Algebra.IsStandardSmooth R B]
    (q : Ideal B) [q.IsPrime]
    (φ_t : A →+* B)
    (hspan : Submodule.span B (Set.range fun a : A => KaehlerDifferential.D R B (φ_t a)) = ⊤) :
    ∃ (n : ℕ) (a : Fin n → A) (d : B) (_ : d ∉ q),
      (MvPolynomial.aeval (R := R) fun i : ULift.{u} (Fin n) =>
        algebraMap B (Localization.Away d) (φ_t (a i.down))).toRingHom.Etale := by
  classical
  obtain ⟨ι, σ, hι, hσ, ⟨P⟩⟩ := Algebra.IsStandardSmooth.out (R := R) (S := B)
  let : Fintype ι := Fintype.ofFinite ι
  let : Fintype σ := Fintype.ofFinite σ
  let : DecidableEq ι := Classical.decEq ι
  let b0 : Module.Basis (↑(Set.range P.map)ᶜ : Type _) B Ω[B⁄R] := P.basisKaehler
  let : Fintype (↑(Set.range P.map)ᶜ : Type _) := Fintype.ofFinite _
  let n : ℕ := Fintype.card (↑(Set.range P.map)ᶜ : Type _)
  let eFin : (↑(Set.range P.map)ᶜ : Type _) ≃ Fin n := Fintype.equivFin _
  let e : Module.Basis (Fin n) B Ω[B⁄R] := b0.reindex eFin
  let κ := q.ResidueField
  let e_κ : Module.Basis (Fin n) κ (κ ⊗[B] Ω[B⁄R]) := e.baseChange κ
  have hspan_κ : Submodule.span κ (Set.range fun a : A =>
      (1 : κ) ⊗ₜ[B] KaehlerDifferential.D R B (φ_t a)) = ⊤ := by
    rw [eq_top_iff]
    rintro z -
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => exact Submodule.add_mem _ hx hy
    | tmul c ω =>
      have hω : ω ∈ Submodule.span B (Set.range fun a : A => KaehlerDifferential.D R B (φ_t a)) := by
        rw [hspan]; trivial
      induction hω using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a, rfl⟩ := hx
        have : c ⊗ₜ[B] KaehlerDifferential.D R B (φ_t a) =
            c • ((1 : κ) ⊗ₜ[B] KaehlerDifferential.D R B (φ_t a)) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [this]
        exact Submodule.smul_mem _ c (Submodule.subset_span ⟨a, rfl⟩)
      | zero => simp
      | add x y _ _ hx hy => rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ hx hy
      | smul r x _ hx =>
        have hr : c ⊗ₜ[B] (r • x) = (algebraMap B κ r) • (c ⊗ₜ[B] x) := by
          rw [← TensorProduct.smul_tmul, Algebra.smul_def, ← smul_eq_mul, TensorProduct.smul_tmul']
        rw [hr]
        exact Submodule.smul_mem _ _ hx
  obtain ⟨s, hs_sub, hspan_s, hlin_s⟩ :=
    exists_linearIndependent κ (Set.range fun a : A => (1 : κ) ⊗ₜ[B] KaehlerDifferential.D R B (φ_t a))
  let hs_basis : Module.Basis s κ (κ ⊗[B] Ω[B⁄R]) :=
    Module.Basis.mk hlin_s (by rw [Subtype.range_coe, hspan_s, hspan_κ])
  have : Module.Finite κ (κ ⊗[B] Ω[B⁄R]) := Module.Finite.of_basis e_κ
  have : Finite s := Module.Finite.finite_basis hs_basis
  let : Fintype s := Fintype.ofFinite s
  have hcard_s : Fintype.card s = n := by
    have h1 := Module.finrank_eq_card_basis e_κ
    have h2 := Module.finrank_eq_card_basis hs_basis
    exact (h2.symm.trans h1).trans (Fintype.card_fin n)
  let eq_s : Fin n ≃ s := (Equiv.cast (congrArg Fin hcard_s.symm)).trans (Fintype.equivFin s).symm
  let b_κ : Module.Basis (Fin n) κ (κ ⊗[B] Ω[B⁄R]) := hs_basis.reindex eq_s.symm
  have hb_κ_mem : ∀ j : Fin n, ∃ a : A, (1 : κ) ⊗ₜ[B] KaehlerDifferential.D R B (φ_t a) = b_κ j := by
    intro j
    obtain ⟨a, ha⟩ := hs_sub (eq_s j).2
    refine ⟨a, ha.trans ?_⟩
    simp [b_κ, hs_basis]
  let a : Fin n → A := fun j => (hb_κ_mem j).choose
  have ha_eq : ∀ j : Fin n, (1 : κ) ⊗ₜ[B] KaehlerDifferential.D R B (φ_t (a j)) = b_κ j :=
    fun j => (hb_κ_mem j).choose_spec
  let M : Matrix (Fin n) (Fin n) B := fun i j => e.repr (KaehlerDifferential.D R B (φ_t (a j))) i
  let d : B := M.det
  have hd_notMem : d ∉ q := by
    intro hdq
    have hdet0 : algebraMap B κ d = 0 := by
      have : d ∈ RingHom.ker (algebraMap B κ) := by rwa [Ideal.ker_algebraMap_residueField]
      exact this
    have hMκ : M.map (algebraMap B κ) = e_κ.toMatrix b_κ := by
      ext i j
      simp only [M, Module.Basis.toMatrix_apply, ← ha_eq j, e_κ,
        Module.Basis.baseChange_repr_tmul]
      rw [Algebra.smul_def, mul_one]
      rfl
    have hunit : IsUnit (M.map (algebraMap B κ)).det := by
      rw [hMκ]
      exact isUnit_iff_exists_inv.mpr ⟨(b_κ.toMatrix e_κ).det, by
        rw [← Matrix.det_mul, e_κ.toMatrix_mul_toMatrix_flip, Matrix.det_one]⟩
    change IsUnit ((algebraMap B κ).mapMatrix M).det at hunit
    rw [← RingHom.map_det, hdet0] at hunit
    exact not_isUnit_zero hunit
  let T := Localization.Away d
  let S := MvPolynomial (ULift.{u} (Fin n)) R
  let θ : S →ₐ[R] T :=
    MvPolynomial.aeval (R := R) fun i : ULift.{u} (Fin n) =>
      algebraMap B T (φ_t (a i.down))
  let : Algebra S T := θ.toRingHom.toAlgebra
  have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun r => by
    change algebraMap R T r = θ (MvPolynomial.C r)
    exact (MvPolynomial.aeval_C _ r).symm
  refine ⟨n, a, d, hd_notMem, ?_⟩
  change (algebraMap S T).Etale
  rw [RingHom.etale_algebraMap]
  have : Algebra.IsStandardSmooth B T := Algebra.IsStandardSmooth.localization_away d
  have : Algebra.IsStandardSmooth R T := Algebra.IsStandardSmooth.trans R B T
  have : Subsingleton (Algebra.H1Cotangent R T) := inferInstance
  have : Algebra.FinitePresentation R T := inferInstance
  have : Algebra.FiniteType R S := inferInstance
  have : Algebra.FinitePresentation S T :=
    Algebra.FinitePresentation.of_restrict_scalars_finitePresentation R S T
  apply algebra_etale_of_bijective_mapBaseChange (R := R) (S := S) (T := T)
  let bS : Module.Basis (ULift.{u} (Fin n)) T (T ⊗[S] Ω[S⁄R]) :=
    (KaehlerDifferential.mvPolynomialBasis R (ULift.{u} (Fin n))).baseChange T
  let eqΩ : T ⊗[B] Ω[B⁄R] ≃ₗ[T] Ω[T⁄R] :=
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R B T
  let bT : Module.Basis (Fin n) T Ω[T⁄R] := (e.baseChange T).map eqΩ
  let bS' : Module.Basis (Fin n) T (T ⊗[S] Ω[S⁄R]) := bS.reindex Equiv.ulift
  have hmat : LinearMap.toMatrix bS' bT (KaehlerDifferential.mapBaseChange R S T) =
      M.map (algebraMap B T) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    have hbS' : bS' j = (1 : T) ⊗ₜ[S] KaehlerDifferential.D R S (MvPolynomial.X ⟨j⟩) := by
      simp only [bS', bS, Module.Basis.reindex_apply,
        Module.Basis.baseChange_apply, KaehlerDifferential.mvPolynomialBasis_apply]
      rfl
    rw [hbS', KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
    have hθX : algebraMap S T (MvPolynomial.X ⟨j⟩) = algebraMap B T (φ_t (a j)) := by
      change θ (MvPolynomial.X ⟨j⟩) = _
      exact MvPolynomial.aeval_X _ _
    rw [hθX]
    simp only [bT, eqΩ, Module.Basis.map_repr, LinearEquiv.trans_apply,
      KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
      Module.Basis.baseChange_repr_tmul, M]
    rw [Algebra.smul_def, mul_one]
    rfl
  have hdet_unit : IsUnit (M.map (algebraMap B T)).det := by
    change IsUnit ((algebraMap B T).mapMatrix M).det
    rw [← RingHom.map_det]
    exact IsLocalization.Away.algebraMap_isUnit d
  have hf_eq : KaehlerDifferential.mapBaseChange R S T = Matrix.toLin bS' bT (M.map (algebraMap B T)) := by
    rw [← hmat, Matrix.toLin_toMatrix]
  rw [hf_eq]
  let u := ((Matrix.isUnit_iff_isUnit_det _).mpr hdet_unit).unit
  have hu : (u : Matrix (Fin n) (Fin n) T) = M.map (algebraMap B T) := rfl
  rw [← hu]
  exact ⟨fun x y hxy => by
      have := congrArg (Matrix.toLin bT bS' (u⁻¹ : Matrix (Fin n) (Fin n) T)) hxy
      simpa [← LinearMap.comp_apply, ← Matrix.toLin_mul] using this,
    fun y => ⟨Matrix.toLin bT bS' (u⁻¹ : Matrix (Fin n) (Fin n) T) y, by
      simp [← LinearMap.comp_apply, ← Matrix.toLin_mul]⟩⟩

/-- Canonical isomorphism `𝔸(σ; U) ≅ U ⨯ 𝔸(σ; Spec (ULift ℤ))`. -/
private noncomputable def affineSpaceIsoProd (σ : Type u) (U : Scheme.{u}) :
    AffineSpace σ U ≅ U ⨯ AffineSpace σ (Spec (CommRingCat.of (ULift.{u} ℤ))) := by
  let Z0 : Scheme.{u} := Spec (CommRingCat.of (ULift.{u} ℤ))
  let hTerm : IsTerminal Z0 := AlgebraicGeometry.specULiftZIsTerminal
  refine
    { hom := prod.lift (𝔸(σ; U) ↘ U) (AffineSpace.map σ (hTerm.from U))
      inv := AffineSpace.homOfVector prod.fst
        (fun i => Scheme.Hom.appTop prod.snd (AffineSpace.coord Z0 i))
      hom_inv_id := by
        apply AffineSpace.hom_ext
        · rw [Category.assoc, AffineSpace.homOfVector_over, prod.lift_fst, Category.id_comp]
        · intro i
          rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.homOfVector_appTop_coord,
            ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, prod.lift_snd,
            AffineSpace.map_appTop_coord, Scheme.Hom.id_appTop, CommRingCat.id_apply]
      inv_hom_id := by
        apply prod.hom_ext
        · rw [Category.assoc, prod.lift_fst, AffineSpace.homOfVector_over, Category.id_comp]
        · rw [Category.assoc, prod.lift_snd, Category.id_comp]
          apply AffineSpace.hom_ext
          · exact hTerm.hom_ext _ _
          · intro i
            rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.map_appTop_coord,
              AffineSpace.homOfVector_appTop_coord] }

/-- Formal unramifiedness lets smooth coordinates be chosen on a neighborhood of `t w`. -/
@[blueprint "def.stack_layer.users.dm_realization.v1.dm_etale_atlas_criterion.smooth_unramified_slicing.etale_chart"]
theorem smooth_unramified_pair_etale_chart {U W : Scheme.{u}} (s t : W ⟶ U)
    [Smooth s] [FormallyUnramified (prod.lift t s)] [LocallyOfFiniteType (prod.lift t s)]
    (w : W) :
    ∃ (U' : U.Opens) (ht : t w ∈ U') (V : W.Opens) (hw : w ∈ V) (n : ℕ)
      (f : U'.toScheme ⟶ AffineSpace (ULift.{u} (Fin n)) (Spec (CommRingCat.of (ULift.{u} ℤ))))
      (g : V.toScheme ⟶ U ⨯ AffineSpace (ULift.{u} (Fin n)) (Spec (CommRingCat.of (ULift.{u} ℤ)))),
      ∃ (t' : V.toScheme ⟶ U'.toScheme),
      t' ≫ U'.ι = V.ι ≫ t ∧
        Etale g ∧
          g ≫ prod.fst = V.ι ≫ s ∧
          g ≫ prod.snd = t' ≫ f := by
  classical
  -- Step 1: Pick an affine open `U'` around `t w`.
  obtain ⟨_, ⟨U'₀, hU', rfl⟩, htw', -⟩ :=
    U.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (t w)) isOpen_univ
  let U' : U.Opens := U'₀
  have hU' : IsAffineOpen U' := hU'
  -- Step 2: Restrict `s` to `t ⁻¹ᵁ U'` and get affine opens `U_s` around `s w`, `V₁' ⊆ t ⁻¹ᵁ U'` around `w`
  -- on which `s` is standard smooth.
  let W_pre : W.Opens := t ⁻¹ᵁ U'
  have hw_pre : w ∈ W_pre := htw'
  have : Smooth (W_pre.ι ≫ s) := inferInstance
  obtain ⟨U_s, hU_s, V₁', hV₁', hw₁', hle_s₁', hstd₁'⟩ :=
    (Smooth.iff_forall_exists_isStandardSmooth (W_pre.ι ≫ s)).mp inferInstance ⟨w, hw_pre⟩
  let V₁ : W.Opens := W_pre.ι ''ᵁ V₁'
  have hV₁_aff : IsAffineOpen V₁ := hV₁'.image_of_isOpenImmersion W_pre.ι
  have hw₁ : w ∈ V₁ := ⟨⟨w, hw_pre⟩, hw₁', rfl⟩
  have hV₁_le_pre : V₁ ≤ W_pre := fun x ⟨y, _, hy⟩ => hy ▸ y.2
  have hle_t₁ : V₁ ≤ t ⁻¹ᵁ U' := hV₁_le_pre
  have hle_s₁ : V₁ ≤ s ⁻¹ᵁ U_s := fun x ⟨y, hy, hyx⟩ => hyx ▸ hle_s₁' hy
  let R := Γ(U, U_s)
  let A := Γ(U, U')
  let B := Γ(W, V₁)
  let : Algebra R B := (s.appLE U_s V₁ hle_s₁).hom.toAlgebra
  have hstd₁ : RingHom.IsStandardSmooth (s.appLE U_s V₁ hle_s₁).hom := by
    have hcomp : (W_pre.ι ≫ s).appLE U_s V₁' hle_s₁' =
        s.appLE U_s V₁ hle_s₁ ≫ (W_pre.ι.appIso V₁').hom := by
      rw [Scheme.Hom.appIso_hom', Scheme.Hom.appLE_comp_appLE]
    have hinv : s.appLE U_s V₁ hle_s₁ =
        (W_pre.ι ≫ s).appLE U_s V₁' hle_s₁' ≫ (W_pre.ι.appIso V₁').inv := by
      rw [hcomp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hinv, CommRingCat.hom_comp]
    exact RingHom.isStandardSmooth_respectsIso.1 _
      (W_pre.ι.appIso V₁').symm.commRingCatIsoToRingEquiv hstd₁'
  have : Algebra.IsStandardSmooth R B := (RingHom.isStandardSmooth_algebraMap).mp hstd₁
  -- Step 3: `A ⊗[ZBase] R →+* B` is `FormallyUnramified`, so `{D R B (φ_t a)}` spans `Ω[B/R]`.
  let : Algebra ZBase.{u} R := ((algebraMap ℤ R).comp zbaseRingEquiv.toRingHom).toAlgebra
  let : Algebra ZBase.{u} A := ((algebraMap ℤ A).comp zbaseRingEquiv.toRingHom).toAlgebra
  let : Algebra ZBase.{u} B := ((algebraMap ℤ B).comp zbaseRingEquiv.toRingHom).toAlgebra
  have : IsScalarTower ZBase.{u} R B := IsScalarTower.of_algebraMap_eq fun z => by
    change algebraMap ℤ B (zbaseRingEquiv z) = (s.appLE U_s V₁ hle_s₁).hom (algebraMap ℤ R (zbaseRingEquiv z))
    simp
  let φ_t_alg : A →ₐ[ZBase.{u}] B :=
    { toRingHom := (t.appLE U' V₁ hle_t₁).hom
      commutes' := fun z => by
        change (t.appLE U' V₁ hle_t₁).hom (algebraMap ℤ A (zbaseRingEquiv z)) =
          algebraMap ℤ B (zbaseRingEquiv z)
        simp }
  let t₁ : V₁.toScheme ⟶ U'.toScheme := t.resLE U' V₁ hle_t₁
  let s₁ : V₁.toScheme ⟶ U_s.toScheme := s.resLE U_s V₁ hle_s₁
  have hts₁_fu : FormallyUnramified (prod.lift t₁ s₁) := by
    have hcomp : prod.lift t₁ s₁ ≫ prod.map U'.ι U_s.ι = V₁.ι ≫ prod.lift t s := by
      apply prod.hom_ext
      · simp [t₁]
      · simp [s₁]
    have : FormallyUnramified V₁.ι := inferInstance
    have : FormallyUnramified (V₁.ι ≫ prod.lift t s) :=
      MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
    rw [← hcomp] at this
    exact FormallyUnramified.of_comp _ (prod.map U'.ι U_s.ι)
  have hψ_fu : (Algebra.TensorProduct.lift φ_t_alg
      ((Algebra.ofId R B).restrictScalars ZBase.{u})
      (fun _ _ => Commute.all _ _)).toRingHom.FormallyUnramified := by
    let ψ_hom := (Algebra.TensorProduct.lift φ_t_alg
      ((Algebra.ofId R B).restrictScalars ZBase.{u})
      (fun _ _ => Commute.all _ _)).toRingHom
    let ψ : CommRingCat.of (A ⊗[ZBase.{u}] R) ⟶ CommRingCat.of B := CommRingCat.ofHom ψ_hom
    change ψ.hom.FormallyUnramified
    rw [← HasRingHomProperty.Spec_iff (P := @FormallyUnramified)]
    let eZBase : Spec (CommRingCat.of ZBase.{u}) ≅ Spec (CommRingCat.of (ULift.{u} ℤ)) :=
      Scheme.Spec.mapIso zbaseToULiftEquiv.toCommRingCatIso.symm.op
    let hTermZ : IsTerminal (Spec (CommRingCat.of ZBase.{u})) :=
      AlgebraicGeometry.specULiftZIsTerminal.ofIso eZBase.symm
    let ePb : U'.toScheme ⨯ U_s.toScheme ≅ Spec (.of (A ⊗[ZBase.{u}] R)) :=
      (Limits.prod.mapIso hU'.isoSpec hU_s.isoSpec) ≪≫
        { hom := pullback.lift prod.fst prod.snd (hTermZ.hom_ext _ _)
          inv := prod.lift (pullback.fst _ _) (pullback.snd _ _)
          hom_inv_id := by apply prod.hom_ext <;> simp
          inv_hom_id := by apply pullback.hom_ext <;> simp } ≪≫
        pullbackSpecIso ZBase.{u} A R
    have hSpec_eq : Spec.map ψ = hV₁_aff.isoSpec.inv ≫ prod.lift t₁ s₁ ≫ ePb.hom := by
      rw [← cancel_mono ePb.inv, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      apply prod.hom_ext
      · rw [Category.assoc, Category.assoc, prod.lift_fst]
        rw [← cancel_mono U'.ι, Category.assoc, Category.assoc, Category.assoc hV₁_aff.isoSpec.inv]
        dsimp only [t₁]
        rw [Scheme.Hom.resLE_comp_ι, IsAffineOpen.isoSpec_inv_ι_assoc]
        have hfst : ePb.inv ≫ prod.fst ≫ U'.ι =
            Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) ≫ hU'.fromSpec := by
          simp only [ePb, Iso.trans_inv, Category.assoc, Limits.prod.mapIso_inv,
            Limits.prod.map_fst_assoc, prod.lift_fst_assoc, pullbackSpecIso_inv_fst_assoc,
            IsAffineOpen.isoSpec_inv_ι]
        rw [hfst, ← Spec.map_comp_assoc]
        have hcomp_t : CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom ≫ ψ =
            t.appLE U' V₁ hle_t₁ := by
          ext a
          change ψ_hom (a ⊗ₜ[ZBase.{u}] 1) = (t.appLE U' V₁ hle_t₁).hom a
          simp [ψ_hom, φ_t_alg]
        rw [hcomp_t, IsAffineOpen.SpecMap_appLE_fromSpec t hU' hV₁_aff hle_t₁]
      · rw [Category.assoc, Category.assoc, prod.lift_snd]
        rw [← cancel_mono U_s.ι, Category.assoc, Category.assoc, Category.assoc hV₁_aff.isoSpec.inv]
        dsimp only [s₁]
        rw [Scheme.Hom.resLE_comp_ι, IsAffineOpen.isoSpec_inv_ι_assoc]
        have hsnd : ePb.inv ≫ prod.snd ≫ U_s.ι =
            Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := ZBase.{u}) (A := A) (B := R)).toRingHom) ≫
              hU_s.fromSpec := by
          simp only [ePb, Iso.trans_inv, Category.assoc, Limits.prod.mapIso_inv,
            Limits.prod.map_snd_assoc, prod.lift_snd_assoc, pullbackSpecIso_inv_snd_assoc,
            IsAffineOpen.isoSpec_inv_ι]
          rfl
        rw [hsnd, ← Spec.map_comp_assoc]
        have hcomp_s : CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := ZBase.{u}) (A := A) (B := R)).toRingHom ≫ ψ =
            s.appLE U_s V₁ hle_s₁ := by
          ext r
          change ψ_hom (1 ⊗ₜ[ZBase.{u}] r) = (s.appLE U_s V₁ hle_s₁).hom r
          simp [ψ_hom]
          rfl
        rw [hcomp_s, IsAffineOpen.SpecMap_appLE_fromSpec s hU_s hV₁_aff hle_s₁]
    rw [hSpec_eq]
    have : FormallyUnramified (prod.lift t₁ s₁ ≫ ePb.hom) :=
      MorphismProperty.comp_mem _ _ _ hts₁_fu inferInstance
    exact MorphismProperty.comp_mem _ _ _ inferInstance this
  have hspan : Submodule.span B (Set.range fun a : A =>
      KaehlerDifferential.D R B (φ_t_alg a)) = ⊤ :=
    span_kaehler_eq_top_of_formallyUnramified_tensor φ_t_alg hψ_fu
  -- Step 4: Apply `exists_etale_mvPolynomial_from_generators` at `q := (hV₁_aff.isoSpec.hom w₁).asIdeal`.
  let w₁ : V₁.toScheme := ⟨w, hw₁⟩
  let q : Ideal B := (hV₁_aff.isoSpec.hom w₁).asIdeal
  have : q.IsPrime := (hV₁_aff.isoSpec.hom w₁).isPrime
  obtain ⟨n, a, d, hd_notMem, hθ_et⟩ :=
    exists_etale_mvPolynomial_from_generators q φ_t_alg.toRingHom hspan
  -- Step 5: Set `V := W.basicOpen d`, build `f`, `t'`, `g`, and prove `Etale g`.
  let V : W.Opens := W.basicOpen d
  have hV_le_V₁ : V ≤ V₁ := W.basicOpen_le d
  have hwV : w ∈ V := by
    rw [Scheme.mem_basicOpen]
    by_contra hnot
    apply hd_notMem
    change d ∈ (hV₁_aff.isoSpec.hom w₁).asIdeal
    rw [hV₁_aff.isoSpec_hom_apply]
    change (W.presheaf.germ V₁ w hw₁).hom d ∈ IsLocalRing.maximalIdeal _
    rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  have hV_aff : IsAffineOpen V := hV₁_aff.basicOpen d
  have hle_tV : V ≤ t ⁻¹ᵁ U' := hV_le_V₁.trans hle_t₁
  have hle_sV : V ≤ s ⁻¹ᵁ U_s := hV_le_V₁.trans hle_s₁
  let t' : V.toScheme ⟶ U'.toScheme := t.resLE U' V hle_tV
  let σ := ULift.{u} (Fin n)
  let Zsch : Scheme.{u} := Spec (CommRingCat.of (ULift.{u} ℤ))
  let f : U'.toScheme ⟶ AffineSpace σ Zsch :=
    AffineSpace.homOfVector (AlgebraicGeometry.specULiftZIsTerminal.from U'.toScheme)
      (fun i => U'.topIso.inv (a i.down))
  let g : V.toScheme ⟶ U ⨯ AffineSpace σ Zsch := prod.lift (V.ι ≫ s) (t' ≫ f)
  refine ⟨U', htw', V, hwV, n, f, g, t', t.resLE_comp_ι hle_tV, ?_,
    prod.lift_fst _ _, prod.lift_snd _ _⟩
  -- Factor `g` through `Spec (Localization.Away d) ⟶ Spec (MvPolynomial σ R)`.
  let T := Localization.Away d
  let θ : CommRingCat.of (MvPolynomial σ R) ⟶ CommRingCat.of T :=
    CommRingCat.ofHom (MvPolynomial.aeval (R := R) fun i : σ =>
      algebraMap B T (φ_t_alg (a i.down))).toRingHom
  have hEt_θ : Etale (Spec.map θ) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr hθ_et
  have : IsLocalization.Away d Γ(W, V) := hV₁_aff.isLocalization_basicOpen d
  let eLoc : Γ(W, V) ≃ₐ[B] T := IsLocalization.algEquiv (.powers d) Γ(W, V) T
  let eLocIso : Γ(W, V) ≅ CommRingCat.of T := eLoc.toRingEquiv.toCommRingCatIso
  let eT : V.toScheme ≅ Spec (.of T) := hV_aff.isoSpec ≪≫ Scheme.Spec.mapIso eLocIso.symm.op
  have heLoc_res : W.presheaf.map (homOfLE hV_le_V₁).op ≫ eLocIso.hom =
      CommRingCat.ofHom (algebraMap B T) := by
    ext b
    exact eLoc.commutes b
  let g_fact : V.toScheme ⟶ U ⨯ AffineSpace σ Zsch :=
    eT.hom ≫ Spec.map θ ≫ (AffineSpace.SpecIso σ R).inv ≫
      AffineSpace.map σ hU_s.fromSpec ≫ (affineSpaceIsoProd σ U).hom
  have hg_eq : g = g_fact := by
    apply prod.hom_ext
    · rw [prod.lift_fst]
      have hfst_iso : (affineSpaceIsoProd σ U).hom ≫ prod.fst = 𝔸(σ; U) ↘ U :=
        prod.lift_fst _ _
      dsimp only [g_fact, Zsch]
      rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
        hfst_iso, AffineSpace.map_over, AffineSpace.SpecIso_inv_over_assoc,
        ← Spec.map_comp_assoc]
      have hθC : CommRingCat.ofHom MvPolynomial.C ≫ θ =
          s.appLE U_s V hle_sV ≫ eLocIso.hom := by
        ext r
        have h1 : (CommRingCat.ofHom MvPolynomial.C ≫ θ).hom r =
            algebraMap B T ((s.appLE U_s V₁ hle_s₁).hom r) := by
          change MvPolynomial.aeval (R := R) _ (MvPolynomial.C r) = _
          rw [MvPolynomial.aeval_C]
          rfl
        rw [h1]
        have h2 : s.appLE U_s V hle_sV =
            s.appLE U_s V₁ hle_s₁ ≫ W.presheaf.map (homOfLE hV_le_V₁).op := by
          simp [Scheme.Hom.appLE_map]
        rw [h2, Category.assoc, heLoc_res]
        rfl
      rw [hθC, Spec.map_comp_assoc, IsAffineOpen.SpecMap_appLE_fromSpec s hU_s hV_aff hle_sV]
      simp only [eT, Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, Iso.symm_hom,
        Scheme.Spec_map, Quiver.Hom.unop_op, Category.assoc, ← Spec.map_comp_assoc,
        Iso.hom_inv_id, Spec.map_id, Category.id_comp, IsAffineOpen.isoSpec_hom_fromSpec_assoc]
    · rw [prod.lift_snd]
      apply AffineSpace.hom_ext
      · exact AlgebraicGeometry.specULiftZIsTerminal.hom_ext _ _
      · intro i
        rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.homOfVector_appTop_coord]
        have hsnd_iso : (affineSpaceIsoProd σ U).hom ≫ prod.snd =
            AffineSpace.map σ (AlgebraicGeometry.specULiftZIsTerminal.from U) :=
          prod.lift_snd _ _
        dsimp only [g_fact, Zsch]
        rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, hsnd_iso]
        simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
          AffineSpace.map_appTop_coord, AffineSpace.SpecIso_inv_appTop_coord]
        have hSpecθ : (Spec.map θ).appTop ((Scheme.ΓSpecIso _).inv (.X i)) =
            (Scheme.ΓSpecIso (.of T)).inv (algebraMap B T (φ_t_alg (a i.down))) := by
          rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
          congr 1
          exact MvPolynomial.aeval_X _ _
        rw [hSpecθ]
        have heT_app : eT.hom.appTop =
            (Scheme.ΓSpecIso (.of T)).hom ≫ eLocIso.inv ≫ V.topIso.inv := by
          simp only [eT, Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, Iso.symm_hom,
            Scheme.Spec_map, Quiver.Hom.unop_op, Scheme.Hom.comp_appTop,
            IsAffineOpen.isoSpec_hom_appTop, ← Category.assoc]
          congr 1
          exact Scheme.ΓSpecIso_naturality eLocIso.inv
        rw [heT_app, CommRingCat.comp_apply, CommRingCat.comp_apply,
          ← CommRingCat.comp_apply (Scheme.ΓSpecIso (.of T)).inv, Iso.inv_hom_id,
          CommRingCat.id_apply]
        have heLoc_val : eLocIso.inv (algebraMap B T (φ_t_alg (a i.down))) =
            W.presheaf.map (homOfLE hV_le_V₁).op (φ_t_alg (a i.down)) := by
          have := congrArg (fun k => (k ≫ eLocIso.inv).hom (φ_t_alg (a i.down))) heLoc_res
          simpa [Category.assoc] using this.symm
        rw [heLoc_val]
        have ht'_eq : t' = hV_aff.isoSpec.hom ≫ Spec.map (t.appLE U' V hle_tV) ≫ hU'.isoSpec.inv := by
          rw [← cancel_mono U'.ι, Category.assoc, Category.assoc, IsAffineOpen.isoSpec_inv_ι,
            IsAffineOpen.SpecMap_appLE_fromSpec t hU' hV_aff hle_tV,
            IsAffineOpen.isoSpec_hom_fromSpec_assoc]
          exact t.resLE_comp_ι hle_tV
        have ht'_app : U'.topIso.inv ≫ t'.appTop = t.appLE U' V hle_tV ≫ V.topIso.inv := by
          rw [ht'_eq]
          simp only [Scheme.Hom.comp_appTop, IsAffineOpen.isoSpec_inv_appTop,
            IsAffineOpen.isoSpec_hom_appTop, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
          rw [← Scheme.ΓSpecIso_inv_naturality]
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
        have hcomp_tV : t.appLE U' V hle_tV (a i.down) =
            W.presheaf.map (homOfLE hV_le_V₁).op (φ_t_alg (a i.down)) := by
          have : t.appLE U' V hle_tV =
              t.appLE U' V₁ hle_t₁ ≫ W.presheaf.map (homOfLE hV_le_V₁).op := by
            simp [Scheme.Hom.appLE_map]
          rw [this]
          rfl
        rw [← hcomp_tV]
        exact congrArg (fun k => k.hom (a i.down)) ht'_app
  rw [hg_eq]
  have : Etale (AffineSpace.map σ hU_s.fromSpec) :=
    MorphismProperty.of_isPullback (AffineSpace.isPullback_map hU_s.fromSpec).flip inferInstance
  infer_instance

end HodgeAtoms.Stack
