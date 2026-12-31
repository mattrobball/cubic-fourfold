module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_sumihiro_chart.weight_support
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_sumihiro_chart.monomial_localization
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.RingTheory.FiniteType
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_sumihiro_chart.boundary_twist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_sumihiro_chart.glue_translates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_sumihiro_chart.spread_out_stalk_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_sumihiro_chart.semigroup_of_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_sumihiro_chart.torus_point_local_ring

/-!
# An affine toric chart at a point

Let a torus with coordinate ring `ℂ[M]` be an open subscheme of an integral separated scheme `X` of
finite type to which its translations extend. If the local ring at a point `q` is the localization of
the ring of a semigroup `S` of characters, then the spectrum of this ring is an open neighbourhood
of `q`.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- The restriction of a complex point of a torus to a semigroup of characters. -/
private noncomputable def restrictPoint {M : Type} [AddCommGroup M] (S : AddSubmonoid M)
    (t : Multiplicative M →* ℂˣ) : Multiplicative S →* ℂˣ :=
  { toFun := fun m => t (Multiplicative.ofAdd (m.toAdd : M))
    map_one' := t.map_one
    map_mul' := fun m m' => t.map_mul (Multiplicative.ofAdd (m.toAdd : M))
      (Multiplicative.ofAdd (m'.toAdd : M)) }

/-- Translations are compatible with the inclusion of the algebra of a semigroup of characters. -/
private theorem submonoidAlgebraMap_torusTwist {M : Type} [AddCommGroup M] (S : AddSubmonoid M)
    (t : Multiplicative M →* ℂˣ) :
    (submonoidAlgebraMap S).comp (torusTwist (restrictPoint S t)) =
      (torusTwist t).comp (submonoidAlgebraMap S) := by
  apply MonoidAlgebra.algHom_ext (single_one_left := Subsingleton.elim _ _)
  intro m
  rw [AlgHom.comp_apply, AlgHom.comp_apply, torusTwist_single, submonoidAlgebraMap_single,
    submonoidAlgebraMap_single, torusTwist_single]
  rfl

/-- The translates of an open neighbourhood of a point `p` cover the spectrum of the ring of a
semigroup of characters, if `p` contains all characters which are not invertible. -/
private theorem exists_torusTwist_mem {M : Type} [AddCommGroup M] [Module.Free ℤ M]
    [Module.Finite ℤ M] (S : AddSubmonoid M)
    (p : PrimeSpectrum (MonoidAlgebra ℂ (Multiplicative S)))
    (hp : ∀ m : S, MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : ℂ) ∈ p.asIdeal ↔ -m.1 ∉ S)
    {U : Set (PrimeSpectrum (MonoidAlgebra ℂ (Multiplicative S)))} (hU : IsOpen U) (hpU : p ∈ U)
    (w : PrimeSpectrum (MonoidAlgebra ℂ (Multiplicative S))) :
    ∃ t : Multiplicative M →* ℂˣ,
      PrimeSpectrum.comap (torusTwist (restrictPoint S t)).toRingHom w ∈ U := by
  by_contra hcon
  push Not at hcon
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal Uᶜ).1 hU.isClosed_compl
  have hpI : ¬ (I : Set _) ⊆ p.asIdeal := fun h => by
    have h1 : p ∈ Uᶜ := by
      rw [hI]
      exact h
    exact h1 hpU
  obtain ⟨h, hhI, hhp⟩ := Set.not_subset.1 hpI
  have htw : ∀ t : Multiplicative M →* ℂˣ, torusTwist (restrictPoint S t) h ∈ w.asIdeal := by
    intro t
    have h1 : PrimeSpectrum.comap (torusTwist (restrictPoint S t)).toRingHom w ∈ Uᶜ := hcon t
    rw [hI] at h1
    exact h1 hhI
  -- all monomials of `h` lie in `w`
  have hmono : ∀ m, h.coeff m ≠ 0 → MonoidAlgebra.single m (1 : ℂ) ∈ w.asIdeal := by
    intro m hm
    let V : Submodule ℂ (MonoidAlgebra ℂ (Multiplicative M)) :=
      (w.asIdeal.restrictScalars ℂ).map (submonoidAlgebraMap S).toLinearMap
    have h1 : ∀ t : Multiplicative M →* ℂˣ, torusTwist t (submonoidAlgebraMap S h) ∈ V := by
      intro t
      refine ⟨torusTwist (restrictPoint S t) h, htw t, ?_⟩
      exact congrArg (fun k : MonoidAlgebra ℂ (Multiplicative S) →ₐ[ℂ]
        MonoidAlgebra ℂ (Multiplicative M) => k h) (submonoidAlgebraMap_torusTwist S t)
    have h2 : (submonoidAlgebraMap S h).coeff (Multiplicative.ofAdd (m.toAdd : M)) ≠ 0 := by
      rw [coeff_submonoidAlgebraMap]
      exact hm
    obtain ⟨b, hb, hbm⟩ := single_mem_of_forall_torusTwist_mem eq_of_forall_torusPoint_eq V h1 h2
    have h3 : b = MonoidAlgebra.single m (1 : ℂ) := by
      apply submonoidAlgebraMap_injective S
      rw [submonoidAlgebraMap_single]
      exact hbm
    rw [← h3]
    exact hb
  -- one of them does not lie in `p`
  obtain ⟨m, hm, hmp⟩ : ∃ m, h.coeff m ≠ 0 ∧ MonoidAlgebra.single m (1 : ℂ) ∉ p.asIdeal := by
    by_contra hcon'
    push Not at hcon'
    refine hhp ?_
    rw [← MonoidAlgebra.sum_coeff_single h, Finsupp.sum]
    refine sum_mem fun m hm => ?_
    have h1 : MonoidAlgebra.single m (h.coeff m) =
        algebraMap ℂ _ (h.coeff m) * MonoidAlgebra.single m (1 : ℂ) := by
      rw [← Algebra.smul_def, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [h1]
    exact Ideal.mul_mem_left _ _ (hcon' m (Finsupp.mem_support_iff.1 hm))
  have hneg : -(m.toAdd : M) ∈ S := by
    by_contra hneg
    exact hmp ((hp m.toAdd).2 hneg)
  refine w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
  have h1 : (1 : MonoidAlgebra ℂ (Multiplicative S)) =
      MonoidAlgebra.single (Multiplicative.ofAdd (⟨_, hneg⟩ : S)) 1 * MonoidAlgebra.single m 1 := by
    rw [MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.one_def]
    congr 1
    exact congrArg Multiplicative.ofAdd (Subtype.ext (neg_add_cancel (m.toAdd : M)).symm)
  rw [h1]
  exact Ideal.mul_mem_left _ _ (hmono m hm)

/-- Translation by a complex point of a torus is invertible on the ring of a semigroup. -/
private theorem isIso_specMap_torusTwist {G : Type} [CommMonoid G] (t : G →* ℂˣ) :
    IsIso (Spec.map (CommRingCat.ofHom (torusTwist t).toRingHom)) := by
  have h1 : ∀ s : G →* ℂˣ, (torusTwist s⁻¹).comp (torusTwist s) = AlgHom.id ℂ _ := by
    intro s
    apply MonoidAlgebra.algHom_ext (single_one_left := Subsingleton.elim _ _)
    intro m
    have h3 : (1 : ℂ) * (s m : ℂ) * ((s⁻¹ : G →* ℂˣ) m : ℂ) = 1 := by
      rw [one_mul]
      exact Units.mul_inv (s m)
    rw [AlgHom.comp_apply, torusTwist_single, torusTwist_single, h3, AlgHom.id_apply]
  have h2 : ∀ s : G →* ℂˣ, CommRingCat.ofHom (torusTwist s).toRingHom ≫
      CommRingCat.ofHom (torusTwist s⁻¹).toRingHom = 𝟙 _ := fun s =>
    CommRingCat.hom_ext (congrArg AlgHom.toRingHom (h1 s))
  refine ⟨Spec.map (CommRingCat.ofHom (torusTwist t⁻¹).toRingHom), ?_, ?_⟩
  · have h3 := h2 t⁻¹
    rw [show (t⁻¹)⁻¹ = t from MonoidHom.ext fun m => inv_inv (t m)] at h3
    rw [← Spec.map_comp, h3, Spec.map_id]
  · rw [← Spec.map_comp, h2, Spec.map_id]

/-- The morphism of spectra given by an injective homomorphism of domains is dominant. -/
theorem isDominant_specMap_of_injective {A B : Type} [CommRing A] [CommRing B]
    (φ : A →+* B) (hφ : Function.Injective φ) :
    IsDominant (Spec.map (CommRingCat.ofHom φ)) :=
  ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical φ).2 (by
    rw [(RingHom.injective_iff_ker_eq_bot φ).1 hφ]
    exact bot_le)⟩

/-- Translations of a torus are compatible with the projection to the spectrum of the ring of a
semigroup of characters. -/
private theorem specMap_torusTwist_comp {M : Type} [AddCommGroup M] (S : AddSubmonoid M)
    (t : Multiplicative M →* ℂˣ) :
    Spec.map (CommRingCat.ofHom (torusTwist t).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (submonoidAlgebraMap S).toRingHom) =
      Spec.map (CommRingCat.ofHom (submonoidAlgebraMap S).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (torusTwist (restrictPoint S t)).toRingHom) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext
    (congrArg AlgHom.toRingHom (submonoidAlgebraMap_torusTwist S t)).symm)

/-- If the local ring at a point `q` is the localization of a ring `A` at a prime ideal, then it is
isomorphic to the local ring of the spectrum of `A` at this prime ideal. -/
private theorem exists_stalk_iso_of_isLocalization {A O : Type} [CommRing A] [CommRing O]
    (l : A →+* O) (y : PrimeSpectrum A)
    (hl : @IsLocalization.AtPrime A _ O _ l.toAlgebra y.asIdeal _) :
    ∃ e : CommRingCat.of O ≅ (Spec (CommRingCat.of A)).presheaf.stalk y,
      (Spec (CommRingCat.of A)).fromSpecStalk y =
        Spec.map e.hom ≫ Spec.map (CommRingCat.ofHom l) := by
  let alg : Algebra A O := l.toAlgebra
  have h1 : IsLocalization.AtPrime ((Spec.structureSheaf A).presheaf.stalk y) y.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk A y
  let e' := IsLocalization.algEquiv y.asIdeal.primeCompl O
    ((Spec.structureSheaf A).presheaf.stalk y)
  refine ⟨e'.toRingEquiv.toCommRingCatIso, ?_⟩
  have h2 : (Spec (CommRingCat.of A)).fromSpecStalk y =
      Spec.map (StructureSheaf.toStalk A y) := Spec.fromSpecStalk_eq' (CommRingCat.of A) y
  rw [h2, ← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext fun a => (e'.commutes a).symm)

/-- Let `X` be an integral scheme locally of finite type over a field, whose local ring at `q` is the
localization of a domain `A` of finite type at a prime ideal `y`. Then an open neighbourhood of `y`
in the spectrum of `A` is an open subscheme of `X`, compatibly with the generic points. -/
private theorem exists_local_chart {X : Scheme.{0}} [IsIntegral X] {k A : Type} [Field k]
    [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    (sX : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType sX] (q : X)
    (l : A →+* X.presheaf.stalk q)
    (hlk : Spec.map (CommRingCat.ofHom (l.comp (algebraMap k A))) = X.fromSpecStalk q ≫ sX)
    (y : PrimeSpectrum A) (hloc : @IsLocalization.AtPrime A _ _ _ l.toAlgebra y.asIdeal _)
    (φ : A →+* X.functionField)
    (hφ : ∀ a, algebraMap (X.presheaf.stalk q) X.functionField (l a) = φ a) :
    ∃ (U : (Spec (CommRingCat.of A)).Opens) (hy : y ∈ U) (f : U.toScheme ⟶ X)
      (e₀ : Spec X.functionField ⟶ U.toScheme), IsOpenImmersion f ∧ f ⟨y, hy⟩ = q ∧
      e₀ ≫ U.ι = Spec.map (CommRingCat.ofHom φ) ∧
      e₀ ≫ f = X.fromSpecStalk (genericPoint X) := by
  obtain ⟨e, he⟩ := exists_stalk_iso_of_isLocalization l y hloc
  let sY := Spec.map (CommRingCat.ofHom (algebraMap k A))
  have hsY : LocallyOfFiniteType sY := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.2 inferInstance
  have hint : IsIntegral (Spec (CommRingCat.of A)) := inferInstance
  obtain ⟨U, hy, f, hf, hfy, hfe⟩ := exists_isOpenImmersion_of_stalk_iso sX sY q y e (by
    rw [he, Category.assoc, ← Spec.map_comp, ← hlk]
    rfl)
  have hsp : genericPoint X ⤳ q := (genericPoint_spec X).specializes trivial
  have h1 : Spec.map e.inv ≫ Spec.map e.hom = 𝟙 _ := by
    rw [← Spec.map_comp, e.hom_inv_id, Spec.map_id]
  refine ⟨U, hy, f, Spec.map (X.presheaf.stalkSpecializes hsp) ≫ Spec.map e.inv ≫
      U.fromSpecStalkOfMem y hy, hf, hfy, ?_, ?_⟩
  · have h2 : U.fromSpecStalkOfMem y hy ≫ U.ι =
        Spec.map e.hom ≫ Spec.map (CommRingCat.ofHom l) :=
      (Scheme.Opens.fromSpecStalkOfMem_ι U y hy).trans he
    rw [Category.assoc, Category.assoc]
    refine (congrArg (fun k => Spec.map (X.presheaf.stalkSpecializes hsp) ≫
      Spec.map e.inv ≫ k) h2).trans ?_
    rw [reassoc_of% h1, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext hφ)
  · rw [Category.assoc, Category.assoc, ← hfe, reassoc_of% h1,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk]

/-- A translation of `X` which extends a translation of the torus is compatible with this
translation on the generic point. -/
private theorem exists_genericPoint_translation {X T : Scheme.{0}} [IsIntegral X] (j : T ⟶ X)
    [IsOpenImmersion j] (F : Spec X.functionField ⟶ T)
    (hF : F ≫ j = X.fromSpecStalk (genericPoint X)) (s : T ⟶ T) (τ : X ≅ X)
    (hτ : s ≫ j = j ≫ τ.hom) :
    ∃ θ : Spec X.functionField ⟶ Spec X.functionField, θ ≫ F = F ≫ s ∧
      θ ≫ X.fromSpecStalk (genericPoint X) = X.fromSpecStalk (genericPoint X) ≫ τ.hom := by
  have hgen : τ.hom (genericPoint X) = genericPoint X := by
    have h1 : IsGenericPoint (τ.hom (genericPoint X)) Set.univ := by
      have h2 := (genericPoint_spec X).image τ.hom.continuous
      rwa [Set.image_univ, Set.range_eq_univ.2 τ.hom.surjective, closure_univ] at h2
    exact h1.eq (genericPoint_spec X)
  obtain ⟨θ, hθ⟩ := exists_stalk_hom τ.hom hgen
  refine ⟨Spec.map θ, ?_, hθ⟩
  rw [← cancel_mono j, Category.assoc, Category.assoc, hτ, hF, hθ, reassoc_of% hF]

/-- Let a torus with coordinate ring `ℂ[M]` be an open subscheme of a normal integral separated
scheme `X` of finite type over `ℂ` to which its translations extend, let `q` be a point of `X` and
let `S` be the semigroup of the characters in the local ring at `q`. If the ring of `S` is of finite
type, then its spectrum is an open neighbourhood of `q` in `X`, compatibly with the torus, and `q`
is a zero of exactly the characters of `S` which are not invertible in `S`. -/
theorem exists_isOpenImmersion_spec_of_point {X : Scheme.{0}} [IsIntegral X] [IsNoetherian X]
    [X.IsSeparated] [TauCeti.AlgebraicGeometry.IsNormalScheme X] {M : Type} [AddCommGroup M]
    [Module.Free ℤ M] [Module.Finite ℤ M] (sX : X ⟶ Spec (CommRingCat.of ℂ))
    [LocallyOfFiniteType sX]
    (j : Spec (CommRingCat.of (MonoidAlgebra ℂ (Multiplicative M))) ⟶ X) [IsOpenImmersion j]
    (hj : j ≫ sX =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (MonoidAlgebra ℂ (Multiplicative M)))))
    (τ : (Multiplicative M →* ℂˣ) →* Aut X)
    (hτ : ∀ t, Spec.map (CommRingCat.ofHom (torusTwist t).toRingHom) ≫ j = j ≫ (τ t).asIso.hom)
    (ι : MonoidAlgebra ℂ (Multiplicative M) →+* X.functionField)
    (hι : Spec.map (CommRingCat.ofHom ι) ≫ j = X.fromSpecStalk (genericPoint X)) (q : X)
    (S : AddSubmonoid M) [Algebra.FiniteType ℂ (MonoidAlgebra ℂ (Multiplicative S))]
    (hS : ∀ m : M, m ∈ S ↔ ι (MonoidAlgebra.single (Multiplicative.ofAdd m) 1) ∈
      (algebraMap (X.presheaf.stalk q) X.functionField).range) :
    ∃ (h : Spec (CommRingCat.of (MonoidAlgebra ℂ (Multiplicative S))) ⟶ X)
      (p : PrimeSpectrum (MonoidAlgebra ℂ (Multiplicative S))), IsOpenImmersion h ∧
      Spec.map (CommRingCat.ofHom (submonoidAlgebraMap S).toRingHom) ≫ h = j ∧ h p = q ∧
      ∀ m : S, MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : ℂ) ∈ p.asIdeal ↔ -m.1 ∉ S := by
  have hdomR := isDomain_monoidAlgebra_of_free M
  have hinj := injective_of_specMap_comp_eq_fromSpecStalk j ι hι
  have hstalkinj : Function.Injective (algebraMap (X.presheaf.stalk q) X.functionField) :=
    IsFractionRing.injective _ _
  obtain ⟨κ, hκ, hκι⟩ := exists_const_stalk sX j hj ι hι q
  obtain ⟨l, p, hp, hl, hloc, hpm⟩ := exists_isLocalization_atPrime_of_monomials hstalkinj ι hinj
    (fun c => ⟨κ.hom c, hκι c⟩) S hS
    (fun z hz => exists_eq_mul_inv_of_mem_range_stalk sX j hj τ hτ ι hι q hz)
  have hdomA : IsDomain (MonoidAlgebra ℂ (Multiplicative S)) :=
    (submonoidAlgebraMap_injective S).isDomain (submonoidAlgebraMap S)
  obtain ⟨U, hy, f, e₀, hf, hfy, he₀, he₀f⟩ := exists_local_chart sX q l (by
      rw [← hκ]
      congr 1
      refine CommRingCat.hom_ext (RingHom.ext fun c => hstalkinj ?_)
      refine (hl _).trans (Eq.trans (congrArg ι ?_) (hκι c).symm)
      exact (submonoidAlgebraMap S).commutes c)
    ⟨p, hp⟩ hloc (ι.comp (submonoidAlgebraMap S).toRingHom) hl
  have hcomp : Spec.map (CommRingCat.ofHom (ι.comp (submonoidAlgebraMap S).toRingHom)) =
      Spec.map (CommRingCat.ofHom ι) ≫
        Spec.map (CommRingCat.ofHom (submonoidAlgebraMap S).toRingHom) := by
    rw [← Spec.map_comp]
    rfl
  have hFdom : IsDominant (Spec.map (CommRingCat.ofHom ι)) :=
    isDominant_specMap_of_injective ι hinj
  have hγdom := isDominant_specMap_of_injective (ι.comp (submonoidAlgebraMap S).toRingHom)
    (hinj.comp (submonoidAlgebraMap_injective S))
  obtain ⟨h, hh, hγh, hUh⟩ := exists_isOpenImmersion_of_translates _ _ U f e₀ he₀ he₀f
    (fun t : Multiplicative M →* ℂˣ =>
      Spec.map (CommRingCat.ofHom (torusTwist (restrictPoint S t)).toRingHom))
    (fun t => isIso_specMap_torusTwist _) (fun t => (τ t).asIso)
    (fun t => by
      obtain ⟨θ, hθ, hθ'⟩ := exists_genericPoint_translation j _ hι _ (τ t).asIso (hτ t)
      refine ⟨θ, ?_, hθ'⟩
      rw [hcomp, reassoc_of% hθ, Category.assoc, specMap_torusTwist_comp])
    (fun w => exists_torusTwist_mem S ⟨p, hp⟩ hpm U.isOpen hy w)
  refine ⟨h, ⟨p, hp⟩, hh, ?_, ?_, hpm⟩
  · refine ext_of_isDominant (Spec.map (CommRingCat.ofHom ι)) ?_
    rw [← Category.assoc, ← hcomp, hγh, hι]
  · exact (congrArg (fun k' : U.toScheme ⟶ X => k' ⟨_, hy⟩) hUh).trans hfy

end HodgeAtoms
