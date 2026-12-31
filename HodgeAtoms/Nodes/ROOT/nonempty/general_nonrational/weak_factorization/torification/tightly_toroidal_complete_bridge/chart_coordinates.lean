module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points
public import Mathlib.Algebra.MonoidAlgebra.Basic
import TauCeti.Algebra.MonoidAlgebra.Units
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Category.Grp.Basic
import TauCeti.Algebra.Category.CommGrpCat.FiniteGeneration
import Mathlib.GroupTheory.QuotientGroup.Basic

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj TensorProduct

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)

/-- Torus coordinates on a toric variety with an affine chart `Spec ℂ[S]` in which the torus
avoids every monomial: the lattice of the chart is the character lattice of the torus, torus
points have monomial coordinates up to fixed constants, and the action scales a monomial by the
corresponding character. -/
theorem exists_torus_chart_coordinates (X : ToricVariety) {r : ℕ} (S : AddSubmonoid (Fin r → ℤ))
    (hspan : ∀ x, ∃ a ∈ S, ∃ b ∈ S, x = a - b)
    (φ : X.X.left ≅ Spec (CommRingCat.of (AddMonoidAlgebra ℂ S)))
    (hφ : φ.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ S))) = X.X.hom)
    (hT : ∀ p ∈ Set.range X.embedding.left, ∀ x : S,
      AddMonoidAlgebra.single x (1 : ℂ) ∉ (φ.hom p).asIdeal) :
    ∃ (α : (Fin r → ℤ) ≃+ (Fin X.rank →₀ ℤ)) (c : Multiplicative (Fin r → ℤ) →* ℂˣ),
      ∀ (A : Type) [CommRing A] [Algebra ℂ A]
        (t : (Spec (CommRingCat.of A)).asOver 𝐒 ⟶
          (TauCeti.SplitTorus.groupScheme ℂ (Fin X.rank)).X) (x : S),
        (∀ h : AddMonoidAlgebra ℂ S →ₐ[ℂ] A,
          (t ≫ X.embedding).left ≫ φ.hom = Spec.map (CommRingCat.ofHom h.toRingHom) →
          h (AddMonoidAlgebra.single x 1) =
            algebraMap ℂ A (c (Multiplicative.ofAdd x.1)) *
              (schemePointsMulEquiv (R := ℂ) (A := A)
                (TauCeti.SplitTorus.characterGroup (Fin X.rank)) t
                (Multiplicative.ofAdd (α x.1)) : A)) ∧
        (∀ (g : (Spec (CommRingCat.of A)).asOver 𝐒 ⟶ X.X)
          (h h' : AddMonoidAlgebra ℂ S →ₐ[ℂ] A),
          g.left ≫ φ.hom = Spec.map (CommRingCat.ofHom h.toRingHom) →
          (lift t g ≫ X.action.smul).left ≫ φ.hom =
            Spec.map (CommRingCat.ofHom h'.toRingHom) →
          h' (AddMonoidAlgebra.single x 1) =
            (schemePointsMulEquiv (R := ℂ) (A := A)
                (TauCeti.SplitTorus.characterGroup (Fin X.rank)) t
                (Multiplicative.ofAdd (α x.1)) : A) * h (AddMonoidAlgebra.single x 1)) := by
  classical
  have := X.integral
  have := X.embedding_isOpenImmersion
  let := X.action
  let G := TauCeti.SplitTorus.characterGroup (Fin X.rank)
  let T := TauCeti.SplitTorus.groupScheme ℂ (Fin X.rank)
  let M := Multiplicative (Fin X.rank →₀ ℤ)
  let so : ∀ {B C : Type} [CommRing B] [CommRing C] [Algebra ℂ B] [Algebra ℂ C] (_ : B →ₐ[ℂ] C),
      (Spec (CommRingCat.of C)).asOver 𝐒 ⟶ (Spec (CommRingCat.of B)).asOver 𝐒 :=
    fun q => (Spec.map (CommRingCat.ofHom q.toRingHom)).asOver 𝐒
  let pt : ∀ (B : Type) [CommRing B] [Algebra ℂ B] (_ : MonoidAlgebra ℂ M →ₐ[ℂ] B),
      (Spec (CommRingCat.of B)).asOver 𝐒 ⟶ T.X :=
    fun B _ _ p => (groupSchemePointsMulEquiv (R := ℂ) (A := B) G).symm (WithConv.toConv p)
  have pt_left : ∀ (B : Type) [CommRing B] [Algebra ℂ B] (p : MonoidAlgebra ℂ M →ₐ[ℂ] B),
      (pt B p).left = Spec.map (CommRingCat.ofHom p.toRingHom) ≫
        eqToHom (groupScheme_X_left ℂ G).symm :=
    fun B _ _ p => groupSchemePointsMulEquiv_symm_apply_left (R := ℂ) (A := B) G
      (WithConv.toConv p)
  have pt_chi : ∀ (B : Type) [CommRing B] [Algebra ℂ B] (p : MonoidAlgebra ℂ M →ₐ[ℂ] B) (g : M),
      (schemePointsMulEquiv (R := ℂ) (A := B) (TauCeti.SplitTorus.characterGroup (Fin X.rank))
        (pt B p) g : B) = p (MonoidAlgebra.single g 1) := by
    intro B _ _ p g
    rw [schemePointsMulEquiv_eq_pointsMulEquiv_groupSchemePointsMulEquiv,
      pointsMulEquiv_apply, charOfPoint_apply_coe]
    have h := (groupSchemePointsMulEquiv (R := ℂ) (A := B)
      (TauCeti.SplitTorus.characterGroup (Fin X.rank))).apply_symm_apply (WithConv.toConv p)
    exact congrArg (fun z => z.ofConv (MonoidAlgebra.single g 1)) h
  have pt_mul : ∀ (B : Type) [CommRing B] [Algebra ℂ B]
      (t₁ t₂ : (Spec (CommRingCat.of B)).asOver 𝐒 ⟶ T.X) (g : M),
      (schemePointsMulEquiv (R := ℂ) (A := B) (TauCeti.SplitTorus.characterGroup (Fin X.rank))
        (t₁ * t₂) g : B) =
      (schemePointsMulEquiv (R := ℂ) (A := B) (TauCeti.SplitTorus.characterGroup (Fin X.rank))
        t₁ g : B) *
      (schemePointsMulEquiv (R := ℂ) (A := B) (TauCeti.SplitTorus.characterGroup (Fin X.rank))
        t₂ g : B) := by
    intro B _ _ t₁ t₂ g
    rw [MulEquiv.map_mul]
    rfl
  have pt_comp : ∀ {B C : Type} [CommRing B] [CommRing C] [Algebra ℂ B] [Algebra ℂ C]
      (q : B →ₐ[ℂ] C) (p : MonoidAlgebra ℂ M →ₐ[ℂ] B), so q ≫ pt B p = pt C (q.comp p) := by
    intro B C _ _ _ _ q p
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom q.toRingHom) ≫ (pt B p).left = (pt C (q.comp p)).left
    rw [pt_left, pt_left, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  have pt_surj : ∀ (B : Type) [CommRing B] [Algebra ℂ B]
      (t : (Spec (CommRingCat.of B)).asOver 𝐒 ⟶ T.X), ∃ p, t = pt B p :=
    fun B _ _ t => ⟨(groupSchemePointsMulEquiv (R := ℂ) (A := B) G t).ofConv,
      ((groupSchemePointsMulEquiv (R := ℂ) (A := B) G).symm_apply_apply t).symm⟩
  have coords : ∀ (B : Type) [CommRing B] [Algebra ℂ B]
      (g : (Spec (CommRingCat.of B)).asOver 𝐒 ⟶ X.X),
      ∃ h : AddMonoidAlgebra ℂ S →ₐ[ℂ] B,
        g.left ≫ φ.hom = Spec.map (CommRingCat.ofHom h.toRingHom) := by
    intro B _ _ g
    let k := Spec.preimage (g.left ≫ φ.hom)
    have hk : Spec.map k = g.left ≫ φ.hom := Spec.map_preimage _
    have hcomp : CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ S)) ≫ k =
        CommRingCat.ofHom (algebraMap ℂ B) := by
      apply Spec.map_injective
      rw [Spec.map_comp, hk]
      exact (Category.assoc _ _ _).trans ((congrArg (g.left ≫ ·) hφ).trans (Over.w g))
    refine ⟨{ toRingHom := k.hom, commutes' := fun a => ?_ }, hk.symm⟩
    exact ConcreteCategory.congr_hom hcomp a
  have uniq : ∀ {B : Type} [CommRing B] [Algebra ℂ B] (h₁ h₂ : AddMonoidAlgebra ℂ S →ₐ[ℂ] B),
      Spec.map (CommRingCat.ofHom h₁.toRingHom) = Spec.map (CommRingCat.ofHom h₂.toRingHom) →
      h₁ = h₂ := by
    intro B _ _ h₁ h₂ e
    exact AlgHom.ext fun a => ConcreteCategory.congr_hom (Spec.map_injective e) a
  let u := pt (MonoidAlgebra ℂ M) (AlgHom.id ℂ _)
  obtain ⟨ψ, hψ⟩ := coords _ (u ≫ X.embedding)
  have tu : ∀ (B : Type) [CommRing B] [Algebra ℂ B] (p : MonoidAlgebra ℂ M →ₐ[ℂ] B),
      pt B p = so p ≫ u := by
    intro B _ _ p
    rw [show so p ≫ u = pt B (p.comp (AlgHom.id ℂ _)) from pt_comp p _, AlgHom.comp_id]
  have torus_coords : ∀ (B : Type) [CommRing B] [Algebra ℂ B] (p : MonoidAlgebra ℂ M →ₐ[ℂ] B),
      (pt B p ≫ X.embedding).left ≫ φ.hom =
        Spec.map (CommRingCat.ofHom (p.comp ψ).toRingHom) := by
    intro B _ _ p
    rw [tu B p, Category.assoc, Over.comp_left, Category.assoc, hψ]
    change Spec.map (CommRingCat.ofHom p.toRingHom) ≫
      Spec.map (CommRingCat.ofHom ψ.toRingHom) = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  have hunit : ∀ x : S, IsUnit (ψ (AddMonoidAlgebra.single x 1)) := by
    intro x
    by_contra hx
    obtain ⟨P, hP, hxP⟩ := exists_max_ideal_of_mem_nonunits hx
    let pM : Spec (CommRingCat.of (MonoidAlgebra ℂ M)) := ⟨P, hP.isPrime⟩
    have h1 : φ.hom ((u ≫ X.embedding).left pM) =
        Spec.map (CommRingCat.ofHom ψ.toRingHom) pM := by
      rw [← hψ]
      rfl
    have h2 := hT ((u ≫ X.embedding).left pM) ⟨u.left pM, rfl⟩ x
    rw [h1] at h2
    exact h2 hxP
  have hmono : ∀ x : S, ∃ (m : M) (c : ℂ), IsUnit c ∧
      ψ (AddMonoidAlgebra.single x 1) = MonoidAlgebra.single m c := by
    intro x
    obtain ⟨m, c, -, hc, e⟩ := (MonoidAlgebra.isUnit_iff_exists_single _).mp (hunit x)
    exact ⟨m, c, hc, e⟩
  choose m c₀ hc₀ hm using hmono
  have single_inj : ∀ {N : Type} {a a' : N} {b b' : ℂ}, b ≠ 0 →
      MonoidAlgebra.single a b = MonoidAlgebra.single a' b' → a = a' ∧ b = b' := by
    intro N a a' b b' hb e
    have e' := congrArg MonoidAlgebra.coeff e
    rw [MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single, Finsupp.single_eq_single_iff] at e'
    rcases e' with e' | e'
    · exact e'
    · exact absurd e'.1 hb
  have hadd : ∀ x y : S, m (x + y) = m x * m y ∧ c₀ (x + y) = c₀ x * c₀ y := by
    intro x y
    refine single_inj (hc₀ (x + y)).ne_zero ?_
    rw [← hm, ← MonoidAlgebra.single_mul_single, ← hm, ← hm, ← map_mul,
      AddMonoidAlgebra.single_mul_single, one_mul]
  let e : S → M × ℂˣ := fun x => (m x, (hc₀ x).unit)
  have he : ∀ x y : S, e (x + y) = e x * e y := by
    intro x y
    refine Prod.ext (hadd x y).1 (Units.ext ?_)
    exact (hadd x y).2
  have he0 : e 0 = 1 := by
    have h := he 0 0
    rw [add_zero] at h
    exact mul_eq_left.mp h.symm
  choose a ha b hb hab using hspan
  let E : (Fin r → ℤ) → M × ℂˣ := fun z => e ⟨a z, ha z⟩ / e ⟨b z, hb z⟩
  have hE : ∀ (z : Fin r → ℤ) (p q : S), z = p.1 - q.1 → E z = e p / e q := by
    intro z p q hz
    refine div_eq_div_iff_mul_eq_mul.mpr ?_
    rw [← he, ← he]
    congr 1
    apply Subtype.ext
    change a z + q.1 = p.1 + b z
    have := (hab z).symm.trans hz
    rwa [sub_eq_sub_iff_add_eq_add] at this
  have hES : ∀ x : S, E x.1 = e x := by
    intro x
    rw [hE x.1 x 0 (by simp), he0, div_one]
  have hEadd : ∀ z w, E (z + w) = E z * E w := by
    intro z w
    rw [hE (z + w) (⟨a z, ha z⟩ + ⟨a w, ha w⟩) (⟨b z, hb z⟩ + ⟨b w, hb w⟩), he, he,
      mul_div_mul_comm]
    change z + w = (a z + a w) - (b z + b w)
    conv_lhs => rw [hab z, hab w]
    abel
  let α₀ : (Fin r → ℤ) →+ (Fin X.rank →₀ ℤ) :=
    AddMonoidHom.mk' (fun z => Multiplicative.toAdd (E z).1) fun z w => by
      rw [hEadd]; rfl
  let c : Multiplicative (Fin r → ℤ) →* ℂˣ :=
    MonoidHom.mk' (fun z => (E (Multiplicative.toAdd z)).2) fun z w => by
      rw [show Multiplicative.toAdd (z * w) = Multiplicative.toAdd z + Multiplicative.toAdd w
        from rfl, hEadd]
      rfl
  have hψx : ∀ x : S, ψ (AddMonoidAlgebra.single x 1) =
      MonoidAlgebra.single (Multiplicative.ofAdd (α₀ x.1))
        ((c (Multiplicative.ofAdd x.1) : ℂˣ) : ℂ) := by
    intro x
    have h1 : Multiplicative.ofAdd (α₀ x.1) = m x := congrArg Prod.fst (hES x)
    have h2 : ((c (Multiplicative.ofAdd x.1) : ℂˣ) : ℂ) = c₀ x :=
      congrArg (fun z : M × ℂˣ => (z.2 : ℂ)) (hES x)
    rw [h1, h2]
    exact hm x
  have hsurj : Function.Surjective α₀ := by
    intro g
    let N := (Fin X.rank →₀ ℤ) ⧸ α₀.range
    let q₁ : MonoidAlgebra ℂ M →ₐ[ℂ] MonoidAlgebra ℂ (Multiplicative N) :=
      MonoidAlgebra.mapDomainAlgHom ℂ ℂ (AddMonoidHom.toMultiplicative
        (QuotientAddGroup.mk' α₀.range))
    let q₂ : MonoidAlgebra ℂ M →ₐ[ℂ] MonoidAlgebra ℂ (Multiplicative N) :=
      MonoidAlgebra.mapDomainAlgHom ℂ ℂ (1 : M →* Multiplicative N)
    have hq : q₁.comp ψ = q₂.comp ψ := by
      refine AddMonoidAlgebra.algHom_ext (fun x => ?_) (Subsingleton.elim _ _)
      have h0 : (QuotientAddGroup.mk (α₀ x.1) : N) = 0 :=
        (QuotientAddGroup.eq_zero_iff _).mpr ⟨x.1, rfl⟩
      change q₁ (ψ (AddMonoidAlgebra.single x 1)) = q₂ (ψ (AddMonoidAlgebra.single x 1))
      rw [hψx]
      simp only [q₁, q₂, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]
      exact congrArg (fun z : N => MonoidAlgebra.single (Multiplicative.ofAdd z)
        ((c (Multiplicative.ofAdd x.1) : ℂˣ) : ℂ)) h0
    have hpt : pt _ q₁ ≫ X.embedding = pt _ q₂ ≫ X.embedding := by
      apply Over.OverMorphism.ext
      rw [← cancel_mono φ.hom, torus_coords, torus_coords, hq]
    have hpt' : pt _ q₁ = pt _ q₂ := by
      apply Over.OverMorphism.ext
      rw [← cancel_mono X.embedding.left]
      exact congrArg CommaMorphism.left hpt
    have hq12 : q₁ = q₂ :=
      WithConv.toConv_injective
        ((groupSchemePointsMulEquiv (R := ℂ) (A := _) G).symm.injective hpt')
    have h := DFunLike.congr_fun hq12 (MonoidAlgebra.single (Multiplicative.ofAdd g) 1)
    simp only [q₁, q₂, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single] at h
    have h' := (single_inj one_ne_zero h).1
    have h0 : (QuotientAddGroup.mk g : N) = 0 := congrArg Multiplicative.toAdd h'
    exact (QuotientAddGroup.eq_zero_iff _).mp h0
  have hψinj : Function.Injective ψ := by
    have hred : IsReduced (AddMonoidAlgebra ℂ S) := by
      have : IsReduced (Spec (CommRingCat.of (AddMonoidAlgebra ℂ S))) :=
        isReduced_of_isOpenImmersion φ.inv
      exact (affine_isReduced_iff (CommRingCat.of (AddMonoidAlgebra ℂ S))).mp this
    have hu : IsIso u.left := by
      have h : u.left = eqToHom (groupScheme_X_left ℂ G).symm := by
        rw [pt_left]
        change Spec.map (𝟙 (CommRingCat.of (MonoidAlgebra ℂ M))) ≫ _ = _
        rw [Spec.map_id, Category.id_comp]
      rw [h]
      exact (eqToIso (groupScheme_X_left ℂ G).symm).isIso_hom
    have hd : DenseRange (Spec.map (CommRingCat.ofHom ψ.toRingHom)) := by
      rw [← hψ]
      have h1 : DenseRange (u ≫ X.embedding).left := by
        have h2 : Function.Surjective u.left := u.left.surjective
        change DenseRange (X.embedding.left ∘ u.left)
        exact X.embedding_dense.comp h2.denseRange X.embedding.left.continuous
      exact φ.hom.surjective.denseRange.comp h1 φ.hom.continuous
    have hker := (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical ψ.toRingHom).mp hd
    rw [nilradical_eq_zero] at hker
    exact (RingHom.injective_iff_ker_eq_bot ψ.toRingHom).mpr (le_bot_iff.mp hker)
  have hinj : Function.Injective α₀ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    let p : S := ⟨a z, ha z⟩
    let q : S := ⟨b z, hb z⟩
    have hzpq : z = p.1 - q.1 := hab z
    have hα : α₀ p.1 = α₀ q.1 := by
      rw [hzpq, map_sub, sub_eq_zero] at hz
      exact hz
    let cp : ℂ := (c (Multiplicative.ofAdd p.1) : ℂˣ)
    let cq : ℂ := (c (Multiplicative.ofAdd q.1) : ℂˣ)
    have h : AddMonoidAlgebra.single p cq = AddMonoidAlgebra.single q cp := by
      apply hψinj
      have hs : ∀ (s : S) (d : ℂ), ψ (AddMonoidAlgebra.single s d) =
          d • ψ (AddMonoidAlgebra.single s 1) := by
        intro s d
        rw [← map_smul, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hs, hs q, hψx, hψx, MonoidAlgebra.smul_single, MonoidAlgebra.smul_single, hα,
        smul_eq_mul, smul_eq_mul, mul_comm]
    have hpq : p = q := by
      have e' := congrArg AddMonoidAlgebra.coeff h
      rw [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_single_iff] at e'
      rcases e' with e' | e'
      · exact e'.1
      · exact absurd e'.1 (Units.ne_zero _)
    rw [hzpq, hpq, sub_self]
  let α := AddEquiv.ofBijective α₀ ⟨hinj, hsurj⟩
  have torus_formula : ∀ (B : Type) [CommRing B] [Algebra ℂ B] (p : MonoidAlgebra ℂ M →ₐ[ℂ] B)
      (x : S), (p.comp ψ) (AddMonoidAlgebra.single x 1) =
        algebraMap ℂ B (c (Multiplicative.ofAdd x.1)) *
          p (MonoidAlgebra.single (Multiplicative.ofAdd (α₀ x.1)) 1) := by
    intro B _ _ p x
    rw [AlgHom.comp_apply, hψx, ← AlgHom.commutes p, ← map_mul]
    congr 1
    rw [← Algebra.smul_def, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  refine ⟨α, c, fun A _ _ t x => ⟨fun h hh => ?_, fun g h h' hg hh' => ?_⟩⟩
  · obtain ⟨p, rfl⟩ := pt_surj A t
    rw [torus_coords] at hh
    erw [pt_chi]
    rw [← uniq _ _ hh]
    exact torus_formula A p x
  · obtain ⟨p, rfl⟩ := pt_surj A t
    erw [pt_chi]
    let A₀ := MonoidAlgebra ℂ M ⊗[ℂ] AddMonoidAlgebra ℂ S
    let iL : MonoidAlgebra ℂ M →ₐ[ℂ] A₀ := Algebra.TensorProduct.includeLeft
    let iR : AddMonoidAlgebra ℂ S →ₐ[ℂ] A₀ := Algebra.TensorProduct.includeRight
    let f₁ : (Spec (CommRingCat.of A₀)).asOver 𝐒 ⟶ X.X :=
      Over.homMk (Spec.map (CommRingCat.ofHom iR.toRingHom) ≫ φ.inv) (by
        refine (Category.assoc _ _ _).trans ?_
        rw [← hφ, Iso.inv_hom_id_assoc]
        refine (Spec.map_comp _ _).symm.trans ?_
        exact congrArg (fun q => Spec.map (CommRingCat.ofHom q)) (RingHom.ext iR.commutes))
    obtain ⟨δ, hδ⟩ := coords A₀ (lift (pt A₀ iL) f₁ ≫ X.action.smul)
    let k : A₀ →ₐ[ℂ] A := Algebra.TensorProduct.lift p h fun _ _ => Commute.all _ _
    have hkL : k.comp iL = p :=
      Algebra.TensorProduct.lift_comp_includeLeft p h fun _ _ => Commute.all _ _
    have hkR : k.comp iR = h :=
      Algebra.TensorProduct.lift_comp_includeRight p h fun _ _ => Commute.all _ _
    have ht : so k ≫ pt A₀ iL = pt A p := by rw [pt_comp, hkL]
    have hf : so k ≫ f₁ = g := by
      apply Over.OverMorphism.ext
      rw [← cancel_mono φ.hom, hg]
      change (Spec.map (CommRingCat.ofHom k.toRingHom) ≫
        Spec.map (CommRingCat.ofHom iR.toRingHom) ≫ φ.inv) ≫ φ.hom = _
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp, ← hkR]
      rfl
    have hh'' : h' = k.comp δ := by
      apply uniq
      rw [← hh', ← ht, ← hf, ← comp_lift, Category.assoc, Over.comp_left, Category.assoc, hδ]
      change Spec.map (CommRingCat.ofHom k.toRingHom) ≫
        Spec.map (CommRingCat.ofHom δ.toRingHom) = _
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      rfl
    let mx : MonoidAlgebra ℂ M := MonoidAlgebra.single (Multiplicative.ofAdd (α₀ x.1)) 1
    have hδx : δ (AddMonoidAlgebra.single x 1) = mx ⊗ₜ[ℂ] AddMonoidAlgebra.single x 1 := by
      let A₂ := MonoidAlgebra ℂ M ⊗[ℂ] MonoidAlgebra ℂ M
      let jL : MonoidAlgebra ℂ M →ₐ[ℂ] A₂ := Algebra.TensorProduct.includeLeft
      let jR : MonoidAlgebra ℂ M →ₐ[ℂ] A₂ := Algebra.TensorProduct.includeRight
      let j : A₀ →ₐ[ℂ] A₂ := Algebra.TensorProduct.map (AlgHom.id ℂ _) ψ
      have jinj : Function.Injective j := by
        have h := Module.Flat.lTensor_preserves_injective_linearMap (M := MonoidAlgebra ℂ M)
          ψ.toLinearMap hψinj
        exact h
      have jt : so j ≫ pt A₀ iL = pt A₂ jL := by
        rw [pt_comp]
        refine congrArg (pt A₂) (AlgHom.ext fun z => ?_)
        change z ⊗ₜ[ℂ] ψ 1 = z ⊗ₜ[ℂ] (1 : MonoidAlgebra ℂ M)
        rw [map_one]
      have jf : so j ≫ f₁ = pt A₂ jR ≫ X.embedding := by
        apply Over.OverMorphism.ext
        rw [← cancel_mono φ.hom, torus_coords]
        change (Spec.map (CommRingCat.ofHom j.toRingHom) ≫
          Spec.map (CommRingCat.ofHom iR.toRingHom) ≫ φ.inv) ≫ φ.hom = _
        rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, ← Spec.map_comp,
          ← CommRingCat.ofHom_comp]
        congr 2
      have hact : so j ≫ lift (pt A₀ iL) f₁ ≫ X.action.smul =
          (pt A₂ jL * pt A₂ jR) ≫ X.embedding := by
        rw [← Category.assoc, comp_lift, jt, jf, ← lift_whiskerLeft, Category.assoc,
          X.action_extends_multiplication, ← Category.assoc]
        rfl
      obtain ⟨p₃, hp₃⟩ := pt_surj A₂ (pt A₂ jL * pt A₂ jR)
      have hjδ : j.comp δ = p₃.comp ψ := by
        apply uniq
        rw [← torus_coords, ← hp₃, ← hact, Over.comp_left, Category.assoc, hδ]
        change _ = Spec.map (CommRingCat.ofHom j.toRingHom) ≫
          Spec.map (CommRingCat.ofHom δ.toRingHom)
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
        rfl
      apply jinj
      rw [← AlgHom.comp_apply, hjδ, torus_formula]
      have hp₃x : p₃ (MonoidAlgebra.single (Multiplicative.ofAdd (α₀ x.1)) 1) =
          mx ⊗ₜ[ℂ] mx := by
        rw [← pt_chi, ← hp₃]
        rw [pt_mul]
        change (schemePointsMulEquiv (R := ℂ) (A := A₂)
              (TauCeti.SplitTorus.characterGroup (Fin X.rank)) (pt A₂ jL)
              (Multiplicative.ofAdd (α₀ x.1)) : A₂) *
            (schemePointsMulEquiv (R := ℂ) (A := A₂)
              (TauCeti.SplitTorus.characterGroup (Fin X.rank)) (pt A₂ jR)
              (Multiplicative.ofAdd (α₀ x.1)) : A₂) = _
        erw [pt_chi, pt_chi]
        change (mx ⊗ₜ[ℂ] (1 : MonoidAlgebra ℂ M)) * ((1 : MonoidAlgebra ℂ M) ⊗ₜ[ℂ] mx) = _
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      have hjx : j (mx ⊗ₜ[ℂ] AddMonoidAlgebra.single x 1) =
          mx ⊗ₜ[ℂ] ψ (AddMonoidAlgebra.single x 1) := Algebra.TensorProduct.map_tmul _ _ _ _
      have hsm : MonoidAlgebra.single (Multiplicative.ofAdd (α₀ x.1))
          ((c (Multiplicative.ofAdd x.1) : ℂˣ) : ℂ) =
          ((c (Multiplicative.ofAdd x.1) : ℂˣ) : ℂ) • mx := by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hp₃x, hjx, hψx, hsm, TensorProduct.tmul_smul]
      exact (Algebra.smul_def _ _).symm
    rw [hh'', AlgHom.comp_apply, hδx]
    exact Algebra.TensorProduct.lift_tmul _ _ _ _ _

end HodgeAtoms
