module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.koszul_top_ext_carrying_theta_natural
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Algebra.Epi
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Homology.Ext.Equivalence
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.CategoryTheory.Abelian.Projective.Ext
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import TauCeti.Algebra.Homology.Ext.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.Regular.RegularSequence
import HodgeAtoms.Nodes.«def».koszul_complex_public.koszulSequenceIdeal_eq_functionalRange
import TauCeti.LinearAlgebra.Basis.Semilinear

public section

open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

universe u

section AlgEquivMaps

variable {A : Type u} [CommRing A]
variable {R : Type u} [CommRing R] [Algebra A R]
variable {S : Type u} [CommRing S] [Algebra A S]
variable {T : Type u} [CommRing T] [Algebra A T]

/-- The inverse image of `J : Ideal S` along `e : R ≃ₐ[A] S` is `I` when `J` is the
`e`-image of `I`. Ideal transport along algebra isomorphisms. -/
theorem Ideal.comap_map_of_algebraMap (I : Ideal R) (J : Ideal S) (e : R ≃ₐ[A] S)
    (hIJ : J = I.map (e : R →+* S)) :
    J.comap (e : R →+* S) = I := by
  rw [hIJ]
  have hker : Ideal.comap (e : R →+* S) ⊥ = ⊥ := by
    rw [← RingHom.ker_eq_comap_bot]
    exact AlgHom.ker_coe_equiv e
  rw [Ideal.comap_map_of_surjective (e : R →+* S) e.surjective I, hker, sup_bot_eq]

/-- The cotangent maps commute with composition of algebra maps. -/
theorem Ideal.mapCotangent_comp (I : Ideal R) (J : Ideal S) (K : Ideal T)
    (f : R →ₐ[A] S) (g : S →ₐ[A] T)
    (hle : I ≤ J.comap f) (hle' : J ≤ K.comap g)
    (hcomp : I ≤ K.comap (g.comp f)) :
    (Ideal.mapCotangent J K g hle').comp (Ideal.mapCotangent I J f hle) =
      Ideal.mapCotangent I K (g.comp f) hcomp := by
  apply LinearMap.ext
  intro z
  obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective I z
  rfl

/-- The cotangent map attached to an `A`-algebra isomorphism is an `A`-linear
equivalence of cotangent modules. -/
def Ideal.cotangentEquiv (I : Ideal R) (J : Ideal S) (e : R ≃ₐ[A] S)
    (hIJ : J = I.map (e : R →+* S)) :
    I.Cotangent ≃ₗ[A] J.Cotangent :=
  have hle : I ≤ J.comap e.toAlgHom := by
    rw [hIJ]
    exact Ideal.le_comap_map
  have hle' : J ≤ I.comap e.symm.toAlgHom := by
    rw [hIJ]
    exact Ideal.map_le_comap_of_inverse e.toAlgHom e.symm.toAlgHom I (fun x => e.symm_apply_apply x)
  { toLinearMap := Ideal.mapCotangent I J e.toAlgHom hle
    invFun := Ideal.mapCotangent J I e.symm.toAlgHom hle'
    left_inv := by
      intro z
      obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective I z
      exact congrArg I.toCotangent (Subtype.ext (e.symm_apply_apply (x : R)))
    right_inv := by
      intro z
      obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective J z
      exact congrArg J.toCotangent (Subtype.ext (e.apply_symm_apply (x : S))) }

/-- The algebra equivalence between quotients of corresponding ideals, over the
common scalar ring `A`. -/
def Ideal.quotientAlgEquiv (I : Ideal R) (J : Ideal S) (e : R ≃ₐ[A] S)
    (hIJ : J = I.map (e : R →+* S)) :
    (R ⧸ I) ≃ₐ[A] (S ⧸ J) :=
  Ideal.quotientEquivAlg I J e hIJ

@[simp] theorem Ideal.quotientAlgEquiv_mk (I : Ideal R) (J : Ideal S) (e : R ≃ₐ[A] S)
    (hIJ : J = I.map (e : R →+* S)) (x : R) :
    Ideal.quotientAlgEquiv I J e hIJ (Ideal.Quotient.mk I x) =
      Ideal.Quotient.mk J (e x) := by
  unfold Ideal.quotientAlgEquiv
  rw [Ideal.quotientEquivAlg_mk]

end AlgEquivMaps

section InvertibleTransport

variable {R : Type u} {S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S)

/-- Invertibility of a module is preserved by restriction of scalars along a ring
isomorphism. -/
theorem moduleInvertibleCompHom (M : Type u) [AddCommGroup M] [Module R M]
    [Module.Invertible R M] :
    letI : Module S M := Module.compHom M e.symm.toRingHom
    Module.Invertible S M := by
  letI : Module S M := Module.compHom M e.symm.toRingHom
  letI : Algebra R S := e.toRingHom.toAlgebra
  have hmap : algebraMap R S = e.toRingHom := rfl
  haveI : IsScalarTower R S M := by
    refine ⟨fun r s m => ?_⟩
    show (e.symm (e r * s)) • m = r • (e.symm s • m)
    rw [map_mul, RingEquiv.symm_apply_apply, mul_smul]
  haveI : Algebra.IsEpi R S :=
    Algebra.isEpi_of_surjective_algebraMap (R := R) (A := S) (by rw [hmap]; exact e.surjective)
  haveI : Module.Invertible S (TensorProduct R S M) :=
    Module.Invertible.instTensorProduct_1 R M S
  exact Module.Invertible.congr (TensorProduct.lid' R S M)

end InvertibleTransport

section ExtTransport

variable {R S : Type u} [CommRing R] [CommRing S]

/-- The equivalence of module categories induced by restriction of scalars along
a ring isomorphism, with its functor definitionally the restriction functor. -/
noncomputable def restrictScalarsEquivRingIso (e : R ≃+* S) :
    ModuleCat S ≌ ModuleCat R :=
  { functor := ModuleCat.restrictScalars e.toRingHom
    inverse := ModuleCat.restrictScalars e.symm.toRingHom
    unitIso := (ModuleCat.restrictScalarsId S).symm ≪≫
      ModuleCat.restrictScalarsComp' _ _ _ e.toRingHom_comp_symm_toRingHom.symm
    counitIso := (ModuleCat.restrictScalarsComp' _ _ _
      e.symm_toRingHom_comp_toRingHom.symm).symm ≪≫
      ModuleCat.restrictScalarsId R }

/-- Restriction of scalars along a ring isomorphism identifies `Ext` groups. -/
noncomputable def extRestrictScalarsEquiv (e : R ≃+* S)
    (X Y : ModuleCat S) (c : ℕ) :
    Abelian.Ext X Y c ≃+ Abelian.Ext
      ((ModuleCat.restrictScalars e.toRingHom).obj X)
      ((ModuleCat.restrictScalars e.toRingHom).obj Y) c :=
  letI : (restrictScalarsEquivRingIso e).functor.Additive :=
    inferInstanceAs (ModuleCat.restrictScalars e.toRingHom).Additive
  (restrictScalarsEquivRingIso e).extAddEquiv X Y c

@[simp] theorem extRestrictScalarsEquiv_apply (e : R ≃+* S)
    (X Y : ModuleCat S) (c : ℕ) (α : Abelian.Ext X Y c) :
    extRestrictScalarsEquiv e X Y c α =
      α.mapExactFunctor (ModuleCat.restrictScalars e.toRingHom) := by
  unfold extRestrictScalarsEquiv
  letI : (restrictScalarsEquivRingIso e).functor.Additive :=
    inferInstanceAs (ModuleCat.restrictScalars e.toRingHom).Additive
  exact CategoryTheory.Equivalence.extAddEquiv_apply (restrictScalarsEquivRingIso e) α

/-- The `Ext` transport along a ring isomorphism is semilinear for the ring map. -/
theorem extRestrictScalarsEquiv_smul (e : R ≃+* S)
    {X Y : ModuleCat S} {c : ℕ} (s : S) (α : Abelian.Ext X Y c) :
    extRestrictScalarsEquiv e X Y c (s • α) =
      (e.symm s) • extRestrictScalarsEquiv e X Y c α := by
  rw [extRestrictScalarsEquiv_apply, extRestrictScalarsEquiv_apply]
  rw [CategoryTheory.Abelian.Ext.smul_eq_comp_mk₀ α s,
    CategoryTheory.Abelian.Ext.mapExactFunctor_comp,
    CategoryTheory.Abelian.Ext.mapExactFunctor_mk₀]
  have hmap : (ModuleCat.restrictScalars e.toRingHom).map (s • 𝟙 Y) =
      (e.symm s) • 𝟙 ((ModuleCat.restrictScalars e.toRingHom).obj Y) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    let hy : ↑Y := y
    change (ModuleCat.Hom.hom (s • 𝟙 Y)) hy =
      (ModuleCat.Hom.hom ((e.symm s) • 𝟙
        ((ModuleCat.restrictScalars e.toRingHom).obj Y)))
          (show ((ModuleCat.restrictScalars e.toRingHom).obj Y) from hy)
    rw [ModuleCat.hom_smul, ModuleCat.hom_smul]
    rw [LinearMap.smul_apply, LinearMap.smul_apply]
    change s • (show Y from hy) = (e.symm s) •
      (show ((ModuleCat.restrictScalars e.toRingHom).obj Y) from hy)
    rw [ModuleCat.restrictScalars.smul_def' e.toRingHom (e.symm s)
      (show ((ModuleCat.restrictScalars e.toRingHom).obj Y) from hy)]
    change s • hy = e (e.symm s) • hy
    rw [RingEquiv.apply_symm_apply]
  rw [hmap]
  exact (CategoryTheory.Abelian.Ext.smul_eq_comp_mk₀
    (α.mapExactFunctor (ModuleCat.restrictScalars e.toRingHom)) (e.symm s)).symm

end ExtTransport

section KoszulClassIndependence

universe w

/-- Independence of the top Koszul Ext class from the chosen projective resolution and
Koszul comparison, when the quotient identifications agree on elements. -/
theorem koszulClass_resolution_independent
    {A : Type w} [CommRing A] {c : ℕ} (f : Fin c → A)
    (L : Type w) [AddCommGroup L] [Module A L] :
    let I : Ideal A := Ideal.ofList (List.ofFn f)
    let B := A ⧸ I
    let topS : Set.powersetCard (Fin c) c :=
      ⟨Finset.univ, by
        rw [Set.powersetCard.mem_iff]
        simp [Finset.card_univ, Fintype.card_fin]⟩
    let φf : Module.Dual A (Fin c → A) := dotProductEquiv A (Fin c) f
    let Z := ModuleCat.of A (ULift.{w} (A ⧸ Ideal.span (Set.range φf)))
    ∀ (res res' : ProjectiveResolution Z)
      (isoK : res.complex ≅ TauCeti.koszulComplex φf)
      (isoK' : res'.complex ≅ TauCeti.koszulComplex φf)
      (eIJ eIJ' : (A ⧸ Ideal.span (Set.range φf)) ≃ₗ[A] B),
      (∀ a, eIJ (Ideal.Quotient.mk (Ideal.span (Set.range φf)) a) =
          Ideal.Quotient.mk I a) →
      (∀ a, eIJ' (Ideal.Quotient.mk (Ideal.span (Set.range φf)) a) =
          Ideal.Quotient.mk I a) →
      res.π = isoK.hom ≫ koszulAugmentationChainMap A (Fin c → A) φf →
      res'.π = isoK'.hom ≫ koszulAugmentationChainMap A (Fin c → A) φf →
      ∀ (l : L)
      (hd : res.complex.d (c + 1) c ≫ (isoK.hom.f c ≫ ModuleCat.ofHom
        (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) l)) = 0)
      (hd' : res'.complex.d (c + 1) c ≫ (isoK'.hom.f c ≫ ModuleCat.ofHom
        (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) l)) = 0),
      Abelian.Ext.precompOfLinear
          (Abelian.Ext.mk₀ (ModuleCat.ofHom
            ((ULift.moduleEquiv (R := A)
                (M := A ⧸ Ideal.span (Set.range φf))).symm.toLinearMap.comp
              eIJ.symm.toLinearMap)))
          A (ModuleCat.of A L) (zero_add c)
          (res.extMk (isoK.hom.f c ≫ ModuleCat.ofHom
            (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) l))
            (c + 1) rfl hd) =
        Abelian.Ext.precompOfLinear
          (Abelian.Ext.mk₀ (ModuleCat.ofHom
            ((ULift.moduleEquiv (R := A)
                (M := A ⧸ Ideal.span (Set.range φf))).symm.toLinearMap.comp
              eIJ'.symm.toLinearMap)))
          A (ModuleCat.of A L) (zero_add c)
          (res'.extMk (isoK'.hom.f c ≫ ModuleCat.ofHom
            (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) l))
            (c + 1) rfl hd') := by
  intro I B topS φf Z res res' isoK isoK' eIJ eIJ' heIJ heIJ' hπ hπ' l hd hd'
  have heIJeq : eIJ = eIJ' := by
    apply LinearEquiv.ext
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [heIJ a, heIJ' a]
  have hindep : ∀ (g : (TauCeti.koszulComplex φf).X c ⟶ ModuleCat.of A L)
      (hd : res.complex.d (c + 1) c ≫ (isoK.hom.f c ≫ g) = 0)
      (hd' : res'.complex.d (c + 1) c ≫ (isoK'.hom.f c ≫ g) = 0),
      res.extMk (isoK.hom.f c ≫ g) (c + 1) rfl hd =
        res'.extMk (isoK'.hom.f c ≫ g) (c + 1) rfl hd' := by
    intro g hd hd'
    let φ : ProjectiveResolution.Hom res res' (𝟙 Z) :=
      ⟨ProjectiveResolution.lift (𝟙 Z) res res',
        by simpa using ProjectiveResolution.lift_commutes_zero (𝟙 Z) res res'⟩
    have hΨ : (isoK.hom ≫ isoK'.inv) ≫ res'.π =
        res.π ≫ (ChainComplex.single₀ (ModuleCat.{w} A)).map (𝟙 Z) := by
      have e1 : (isoK.hom ≫ isoK'.inv) ≫ res'.π =
          isoK.hom ≫ koszulAugmentationChainMap A (Fin c → A) φf := by
        rw [Category.assoc, hπ', ← Category.assoc isoK'.inv isoK'.hom
          (koszulAugmentationChainMap A (Fin c → A) φf), Iso.inv_hom_id, Category.id_comp]
      rw [e1, ← hπ]
      simp
    let h : Homotopy φ.hom (isoK.hom ≫ isoK'.inv) :=
      ProjectiveResolution.liftHomotopy (𝟙 Z) φ.hom (isoK.hom ≫ isoK'.inv)
        φ.hom_comp_π hΨ
    have hdΦ : res.complex.d (c + 1) c ≫ (φ.hom.f c ≫ (isoK'.hom.f c ≫ g)) = 0 := by
      rw [← Category.assoc, ← φ.hom.comm (c + 1) c, Category.assoc, hd']
      simp
    have hmk := ProjectiveResolution.mk₀_comp_extMk (R := res') (R' := res) (g := 𝟙 Z)
      (isoK'.hom.f c ≫ g) (c + 1) rfl hd' φ
    have hid : (Abelian.Ext.mk₀ (𝟙 Z)).comp
          (res'.extMk (isoK'.hom.f c ≫ g) (c + 1) rfl hd') (zero_add c) =
        res'.extMk (isoK'.hom.f c ≫ g) (c + 1) rfl hd' := by
      simp
    have hΨg : (isoK.hom ≫ isoK'.inv).f c ≫ (isoK'.hom.f c ≫ g) =
        isoK.hom.f c ≫ g := by
      have hinv : (isoK.hom ≫ isoK'.inv).f c ≫ isoK'.hom.f c = isoK.hom.f c := by
        rw [HomologicalComplex.comp_f, Category.assoc, ← HomologicalComplex.comp_f,
          Iso.inv_hom_id, HomologicalComplex.id_f, Category.comp_id]
      calc (isoK.hom ≫ isoK'.inv).f c ≫ (isoK'.hom.f c ≫ g)
          = ((isoK.hom ≫ isoK'.inv).f c ≫ isoK'.hom.f c) ≫ g := (Category.assoc _ _ _).symm
        _ = isoK.hom.f c ≫ g := by rw [hinv]
    have hdΨ : res.complex.d (c + 1) c ≫
        ((isoK.hom ≫ isoK'.inv).f c ≫ (isoK'.hom.f c ≫ g)) = 0 := by
      rw [hΨg]
      exact hd
    have hΦΨ : res.extMk (φ.hom.f c ≫ (isoK'.hom.f c ≫ g)) (c + 1) rfl hdΦ =
        res.extMk ((isoK.hom ≫ isoK'.inv).f c ≫ (isoK'.hom.f c ≫ g)) (c + 1) rfl hdΨ := by
      have hcomm := h.comm c
      rw [dNext_nat,
        prevD_eq _ (show (ComplexShape.down ℕ).Rel (c + 1) c from rfl)] at hcomm
      have hprev : h.hom c (c + 1) ≫ res'.complex.d (c + 1) c ≫
          isoK'.hom.f c ≫ g = 0 := by
        rw [hd']
        simp
      have hdiff : (φ.hom.f c ≫ (isoK'.hom.f c ≫ g)) -
            ((isoK.hom ≫ isoK'.inv).f c ≫ (isoK'.hom.f c ≫ g)) =
          res.complex.d c (c - 1) ≫ (h.hom (c - 1) c ≫ (isoK'.hom.f c ≫ g)) := by
        have h2 := congrArg (fun u => u ≫ (isoK'.hom.f c ≫ g)) hcomm
        simp only [Preadditive.add_comp, Category.assoc] at h2
        rw [hprev, add_zero] at h2
        rw [h2, add_sub_cancel_right]
      rcases Nat.eq_zero_or_pos c with rfl | hc
      · have hd0 : res.complex.d 0 (0 - 1) = 0 := by
          have hnot : ¬ (ComplexShape.down ℕ).Rel 0 0 := by simp
          exact HomologicalComplex.shape _ _ _ hnot
        have hcoc : φ.hom.f 0 ≫ (isoK'.hom.f 0 ≫ g) =
            (isoK.hom ≫ isoK'.inv).f 0 ≫ (isoK'.hom.f 0 ≫ g) := by
          have h0 : (φ.hom.f 0 ≫ (isoK'.hom.f 0 ≫ g)) -
              ((isoK.hom ≫ isoK'.inv).f 0 ≫ (isoK'.hom.f 0 ≫ g)) = 0 := by
            rw [hdiff, hd0]
            simp
          exact sub_eq_zero.mp h0
        exact ProjectiveResolution.extMk.congr_simp res _ _ hcoc _ _ rfl rfl hdΦ
      · obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hc)
        have hsub := ProjectiveResolution.sub_extMk (R := res)
          (φ.hom.f (p + 1) ≫ (isoK'.hom.f (p + 1) ≫ g))
          ((isoK.hom ≫ isoK'.inv).f (p + 1) ≫ (isoK'.hom.f (p + 1) ≫ g))
          (p + 1 + 1) rfl hdΦ hdΨ
        apply sub_eq_zero.mp
        rw [hsub]
        refine (res.extMk_eq_zero_iff _ _ _ _ p rfl).mpr ⟨h.hom p (p + 1) ≫
          (isoK'.hom.f (p + 1) ≫ g), ?_⟩
        exact hdiff.symm
    have hΨeq : res.extMk ((isoK.hom ≫ isoK'.inv).f c ≫ (isoK'.hom.f c ≫ g))
          (c + 1) rfl hdΨ =
        res.extMk (isoK.hom.f c ≫ g) (c + 1) rfl hd :=
      ProjectiveResolution.extMk.congr_simp res _ _ hΨg _ _ rfl rfl hdΨ
    calc res.extMk (isoK.hom.f c ≫ g) (c + 1) rfl hd
        = res.extMk ((isoK.hom ≫ isoK'.inv).f c ≫ (isoK'.hom.f c ≫ g))
            (c + 1) rfl hdΨ := hΨeq.symm
      _ = res.extMk (φ.hom.f c ≫ (isoK'.hom.f c ≫ g)) (c + 1) rfl hdΦ := hΦΨ.symm
      _ = res'.extMk (isoK'.hom.f c ≫ g) (c + 1) rfl hd' := by
          rw [← hmk, hid]
  let g : (TauCeti.koszulComplex φf).X c ⟶ ModuleCat.of A L :=
    ModuleCat.ofHom (LinearMap.smulRight
      (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) l)
  rw [heIJeq, hindep g hd hd']

end KoszulClassIndependence

section KoszulTopDifferential

/-- The top differential `d (c+1) c` of the Koszul complex of a length `c` sequence is zero. -/
theorem koszulComplex_top_differential_eq_zero
    {A : Type u} [CommRing A] {c : ℕ} (f : Fin c → A)
    (φf : Module.Dual A (Fin c → A)) :
    (TauCeti.koszulComplex φf).d (c + 1) c = 0 := by
  have hsub : Subsingleton (⋀[A]^(c + 1) (Fin c → A)) :=
    exteriorPower.subsingleton_of_span_eq_top_of_card_lt
      (⇑(Pi.basisFun A (Fin c))) (Pi.basisFun A (Fin c)).span_eq (c + 1)
      (by simp)
  haveI := hsub
  have hkd : TauCeti.koszulDifferential φf c = 0 :=
    LinearMap.ext fun x => by rw [Subsingleton.elim x 0]; simp
  rw [TauCeti.koszulComplex_d, hkd]
  rfl

end KoszulTopDifferential

section KoszulFormulaAnyData

/-- The Koszul formula of a family holds for every valid realization of the top Koszul
class (basis, quotient comparison, projective resolution and Koszul comparison). -/
theorem koszul_formula_of_data
    {A : Type u} [CommRing A] {c : ℕ} (f : Fin c → A)
    (hf : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn f))
    (F : KoszulTopExtFamily f)
    (L : Type u) [AddCommGroup L] [Module A L] [Module.Invertible A L] :
    let I : Ideal A := Ideal.ofList (List.ofFn f)
    let B := A ⧸ I
    let topS : Set.powersetCard (Fin c) c :=
      ⟨Finset.univ, by
        rw [Set.powersetCard.mem_iff]
        simp [Finset.card_univ, Fintype.card_fin]⟩
    let φf : Module.Dual A (Fin c → A) := dotProductEquiv A (Fin c) f
    let Z := ModuleCat.of A (ULift.{u} (A ⧸ Ideal.span (Set.range φf)))
    ∀ (bh : Module.Basis (Fin c) B I.Cotangent)
      (eIJ : (A ⧸ Ideal.span (Set.range φf)) ≃ₗ[A] B)
      (res : ProjectiveResolution Z)
      (isoK : res.complex ≅ TauCeti.koszulComplex φf),
      (∀ i, bh i = I.toCotangent ⟨f i, by
        apply Ideal.subset_span
        change f i ∈ List.ofFn f
        rw [List.mem_ofFn']
        exact ⟨i, rfl⟩⟩) →
      (∀ a, eIJ (Ideal.Quotient.mk (Ideal.span (Set.range φf)) a) =
          Ideal.Quotient.mk I a) →
      res.π = isoK.hom ≫ koszulAugmentationChainMap A (Fin c → A) φf →
      ∀ (l : L)
      (hf0 : res.complex.d (c + 1) c ≫ (isoK.hom.f c ≫ ModuleCat.ofHom
        (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) l)) = 0),
      F.toFun L B
        (Abelian.Ext.precompOfLinear
          (Abelian.Ext.mk₀ (ModuleCat.ofHom
            ((ULift.moduleEquiv (R := A)
                (M := A ⧸ Ideal.span (Set.range φf))).symm.toLinearMap.comp
              eIJ.symm.toLinearMap)))
          A (ModuleCat.of A L) (zero_add c)
          (res.extMk (isoK.hom.f c ≫ ModuleCat.ofHom
            (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) l))
            (c + 1) rfl hf0)) =
      ((LinearMap.id : B →ₗ[B] B) ⊗ₜ[B]
        (exteriorPower.ιMultiDual B c bh topS)) ⊗ₜ[A] l := by
  intro I B topS φf Z bh eIJ res isoK hbh heIJ hres l hf0
  obtain ⟨bh0, hbh0, eIJ0, res0, isoK0, heIJ0, hres0, _hz0, hform0⟩ :=
    F.koszul_formula L f hf rfl
  have hbhEq : bh = bh0 := by
    apply Module.Basis.eq_of_apply_eq
    intro i
    exact (hbh i).trans (hbh0 i).symm
  let g : (TauCeti.koszulComplex φf).X c ⟶ ModuleCat.of A L :=
    ModuleCat.ofHom (LinearMap.smulRight
      (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) l)
  have hzero0 : res0.complex.d (c + 1) c ≫ (isoK0.hom.f c ≫ g) = 0 := by
    calc res0.complex.d (c + 1) c ≫ (isoK0.hom.f c ≫ g)
        = (res0.complex.d (c + 1) c ≫ isoK0.hom.f c) ≫ g :=
            (Category.assoc _ _ _).symm
      _ = (isoK0.hom.f (c + 1) ≫ (TauCeti.koszulComplex φf).d (c + 1) c) ≫ g := by
            rw [isoK0.hom.comm (c + 1) c]
      _ = 0 := by
            rw [koszulComplex_top_differential_eq_zero f φf]
            simp
  have hclass := koszulClass_resolution_independent f L res res0 isoK isoK0 eIJ eIJ0
    heIJ heIJ0 hres hres0 l hf0 hzero0
  have hform0' := hform0 l hzero0
  rw [← hbhEq] at hform0'
  exact (congrArg (F.toFun L B) hclass).trans hform0'

end KoszulFormulaAnyData

section DataTransportHelpers

variable {A₀ R S : Type u} [CommRing A₀] [CommRing R] [CommRing S]
  [Algebra A₀ R] [Algebra A₀ S]

/-- The dot product equivalence is compatible with an algebra isomorphism. -/
theorem dotProductEquiv_algEquiv_map (e : R ≃ₐ[A₀] S) {c : ℕ} (f : Fin c → R)
    (x : Fin c → R) :
    dotProductEquiv S (Fin c) (fun i => e (f i)) (fun i => e (x i)) =
      e (dotProductEquiv R (Fin c) f x) := by
  simp only [dotProductEquiv_apply_apply, dotProduct, map_sum, map_mul]

/-- The ideal of a sequence carries along an algebra isomorphism. -/
theorem ideal_ofList_algEquiv_map (e : R ≃ₐ[A₀] S) {c : ℕ} (f : Fin c → R) :
    Ideal.ofList (List.ofFn (fun i => e (f i))) =
      (Ideal.ofList (List.ofFn f)).map (e : R →+* S) := by
  have h := Ideal.map_ofList (e : R →+* S) (List.ofFn f)
  rw [List.map_ofFn] at h
  exact h.symm

/-- The span of the dot product map carries along an algebra isomorphism. -/
theorem ideal_span_dotProduct_algEquiv (e : R ≃ₐ[A₀] S) {c : ℕ} (f : Fin c → R) :
    Ideal.span (Set.range (dotProductEquiv S (Fin c) (fun i => e (f i)))) =
      (Ideal.span (Set.range (dotProductEquiv R (Fin c) f))).map (e : R →+* S) := by
  rw [koszulSequenceIdeal_eq_functionalRange, koszulSequenceIdeal_eq_functionalRange,
    ideal_ofList_algEquiv_map e f]

end DataTransportHelpers

section CotangentTransport

variable {A₀ R S : Type u} [CommRing A₀] [CommRing R] [CommRing S]
  [Algebra A₀ R] [Algebra A₀ S]

/-- The cotangent equivalence along an algebra isomorphism is semilinear for the induced
quotient-ring isomorphism. -/
theorem ideal_cotangentEquiv_quotient_smul (e : R ≃ₐ[A₀] S) {I_R : Ideal R} {I_S : Ideal S}
    (hI : I_S = I_R.map (e : R →+* S))
    (b : R ⧸ I_R) (x : I_R.Cotangent) :
    Ideal.cotangentEquiv I_R I_S e hI (b • x) =
      ((Ideal.quotientAlgEquiv I_R I_S e hI).toRingEquiv b) •
        Ideal.cotangentEquiv I_R I_S e hI x := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective b
  have hle : I_R ≤ I_S.comap e.toAlgHom := by
    rw [hI]
    exact Ideal.le_comap_map
  rw [← Ideal.Quotient.algebraMap_eq (I := I_R), IsScalarTower.algebraMap_smul]
  obtain ⟨y, rfl⟩ := Ideal.toCotangent_surjective I_R x
  rw [← map_smul I_R.toCotangent r y]
  change Ideal.mapCotangent I_R I_S e.toAlgHom hle (I_R.toCotangent (r • y)) =
    Ideal.Quotient.mk I_S (e r) • Ideal.cotangentEquiv I_R I_S e hI (I_R.toCotangent y)
  rw [Ideal.mapCotangent_toCotangent]
  change I_S.toCotangent ⟨e (r • y), _⟩ =
    Ideal.Quotient.mk I_S (e r) • Ideal.cotangentEquiv I_R I_S e hI (I_R.toCotangent y)
  change I_S.toCotangent ⟨e (r • y), _⟩ = Ideal.Quotient.mk I_S (e r) • _
  rw [show Ideal.cotangentEquiv I_R I_S e hI (I_R.toCotangent y) =
      I_S.toCotangent ⟨e y, hle y.property⟩ from by
    change Ideal.mapCotangent I_R I_S e.toAlgHom hle (I_R.toCotangent y) = _
    rw [Ideal.mapCotangent_toCotangent]
    rfl]
  rw [← Ideal.Quotient.algebraMap_eq (I := I_S), IsScalarTower.algebraMap_smul]
  rw [show (⟨e (r • ↑y), hle (r • y).property⟩ : I_S) =
      e r • (⟨e ↑y, hle y.property⟩ : I_S) from by
    apply Subtype.ext
    change e (r * y) = e r * e y
    rw [map_mul]]
  rw [map_smul]

/-- A cotangent basis transports along an algebra isomorphism, compatible with the
sequence generators. -/
theorem basis_cotangent_map_algEquiv (e : R ≃ₐ[A₀] S) {c : ℕ} (f : Fin c → R) :
    let I_R : Ideal R := Ideal.ofList (List.ofFn f)
    let I_S : Ideal S := Ideal.ofList (List.ofFn (fun i => e (f i)))
    let hI : I_S = I_R.map (e : R →+* S) := ideal_ofList_algEquiv_map e f
    ∀ (bh : Module.Basis (Fin c) (R ⧸ I_R) I_R.Cotangent),
      (∀ i, bh i = I_R.toCotangent ⟨f i, by
        apply Ideal.subset_span
        change f i ∈ List.ofFn f
        rw [List.mem_ofFn']
        exact ⟨i, rfl⟩⟩) →
      ∃ bh' : Module.Basis (Fin c) (S ⧸ I_S) I_S.Cotangent,
        ∀ i, bh' i = I_S.toCotangent ⟨e (f i), by
          apply Ideal.subset_span
          change e (f i) ∈ List.ofFn (fun j => e (f j))
          rw [List.mem_ofFn']
          exact ⟨i, rfl⟩⟩ := by
  intro I_R I_S hI bh hbh
  let qB : (R ⧸ I_R) ≃+* (S ⧸ I_S) := (Ideal.quotientAlgEquiv I_R I_S e hI).toRingEquiv
  haveI : RingHomInvPair qB.toRingHom qB.symm.toRingHom := RingHomInvPair.of_ringEquiv qB
  haveI : RingHomInvPair qB.symm.toRingHom qB.toRingHom :=
    RingHomInvPair.symm _ _
  let coe := Ideal.cotangentEquiv I_R I_S e hI
  let cotEq : I_R.Cotangent ≃ₛₗ[qB.toRingHom] I_S.Cotangent :=
    { toFun := coe.toFun
      invFun := coe.invFun
      map_add' := coe.map_add
      map_smul' := fun b x => by
        have h := ideal_cotangentEquiv_quotient_smul e hI b x
        exact h
      left_inv := coe.left_inv
      right_inv := coe.right_inv }
  refine ⟨bh.mapₛₗ cotEq, ?_⟩
  intro i
  rw [Module.Basis.mapₛₗ_apply]
  change Ideal.cotangentEquiv I_R I_S e hI (bh i) = _
  rw [hbh i]
  have hle : I_R ≤ I_S.comap e.toAlgHom := by
    rw [hI]
    exact Ideal.le_comap_map
  change Ideal.mapCotangent I_R I_S e.toAlgHom hle
      (I_R.toCotangent ⟨f i, _⟩) = _
  rw [Ideal.mapCotangent_toCotangent]
  congr 1

end CotangentTransport

section QuotientDataTransport

variable {A₀ R S : Type u} [CommRing A₀] [CommRing R] [CommRing S]
  [Algebra A₀ R] [Algebra A₀ S]

/-- A quotient algebra equivalence along `e` is semilinear for the algebra maps. -/
theorem quotientAlgEquiv_smul (e : R ≃ₐ[A₀] S) {I : Ideal R} {J : Ideal S}
    (hIJ : J = I.map (e : R →+* S)) (r : R) (x : R ⧸ I) :
    Ideal.quotientAlgEquiv I J e hIJ (r • x) =
      e r • Ideal.quotientAlgEquiv I J e hIJ x := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hsmul : r • (Ideal.Quotient.mk I a : R ⧸ I) =
      Ideal.Quotient.mk I (r * a) := by
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
    rfl
  rw [hsmul]
  change Ideal.quotientEquivAlg I J e hIJ (Ideal.Quotient.mk I (r * a)) =
    e r • Ideal.quotientEquivAlg I J e hIJ (Ideal.Quotient.mk I a)
  rw [Ideal.quotientEquivAlg_mk, Ideal.quotientEquivAlg_mk]
  change Ideal.Quotient.mk J (e (r * a)) = e r • Ideal.Quotient.mk J (e a)
  rw [map_mul, Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
  rfl

/-- The inverse of a quotient algebra equivalence along `e` is semilinear for the inverse
algebra maps. -/
theorem quotientAlgEquiv_symm_smul (e : R ≃ₐ[A₀] S) {I : Ideal R} {J : Ideal S}
    (hIJ : J = I.map (e : R →+* S)) (s : S) (y : S ⧸ J) :
    (Ideal.quotientAlgEquiv I J e hIJ).symm (s • y) =
      e.symm s • (Ideal.quotientAlgEquiv I J e hIJ).symm y := by
  let q := Ideal.quotientAlgEquiv I J e hIJ
  apply q.injective
  rw [q.apply_symm_apply, quotientAlgEquiv_smul e hIJ (e.symm s) (q.symm y),
    q.apply_symm_apply]
  have hs : e (e.symm s) = s := e.apply_symm_apply s
  rw [hs]

/-- The quotient identification used in the Koszul formula transports along an algebra
isomorphism, preserving values on elements. -/
theorem quotient_equiv_transport_algEquiv (e : R ≃ₐ[A₀] S) {c : ℕ} (f : Fin c → R)
    (eIJ : (R ⧸ Ideal.span (Set.range (dotProductEquiv R (Fin c) f))) ≃ₗ[R]
      (R ⧸ Ideal.ofList (List.ofFn f)))
    (heIJ : ∀ a : R,
      eIJ (Ideal.Quotient.mk _ a) =
        Ideal.Quotient.mk (Ideal.ofList (List.ofFn f)) a) :
    ∃ eIJ' : (S ⧸ Ideal.span (Set.range
        (dotProductEquiv S (Fin c) (fun i => e (f i))))) ≃ₗ[S]
        (S ⧸ Ideal.ofList (List.ofFn (fun i => e (f i)))),
      ∀ a : S,
        eIJ' (Ideal.Quotient.mk _ a) =
          Ideal.Quotient.mk (Ideal.ofList (List.ofFn (fun i => e (f i)))) a := by
  let J_R : Ideal R := Ideal.span (Set.range (dotProductEquiv R (Fin c) f))
  let J_S : Ideal S := Ideal.span (Set.range (dotProductEquiv S (Fin c) (fun i => e (f i))))
  let I_R : Ideal R := Ideal.ofList (List.ofFn f)
  let I_S : Ideal S := Ideal.ofList (List.ofFn (fun i => e (f i)))
  have hJ : J_S = J_R.map (e : R →+* S) := ideal_span_dotProduct_algEquiv e f
  have hI : I_S = I_R.map (e : R →+* S) := ideal_ofList_algEquiv_map e f
  let qJ : (R ⧸ J_R) ≃ₐ[A₀] (S ⧸ J_S) := Ideal.quotientAlgEquiv J_R J_S e hJ
  let qI : (R ⧸ I_R) ≃ₐ[A₀] (S ⧸ I_S) := Ideal.quotientAlgEquiv I_R I_S e hI
  let fwd : (S ⧸ J_S) → (S ⧸ I_S) := fun y => qI (eIJ (qJ.symm y))
  let bwd : (S ⧸ I_S) → (S ⧸ J_S) := fun y => qJ (eIJ.symm (qI.symm y))
  have hqJ_symm_mk : ∀ a : S, qJ.symm (Ideal.Quotient.mk J_S a) =
      Ideal.Quotient.mk J_R (e.symm a) := by
    intro a
    apply qJ.injective
    rw [qJ.apply_symm_apply]
    change Ideal.Quotient.mk J_S a =
      Ideal.quotientEquivAlg J_R J_S e hJ (Ideal.Quotient.mk J_R (e.symm a))
    rw [Ideal.quotientEquivAlg_mk, e.apply_symm_apply]
  have hqI_mk : ∀ a : R, qI (Ideal.Quotient.mk I_R a) =
      Ideal.Quotient.mk I_S (e a) := by
    intro a
    change Ideal.quotientEquivAlg I_R I_S e hI (Ideal.Quotient.mk I_R a) = _
    rw [Ideal.quotientEquivAlg_mk]
  let eIJ' : (S ⧸ J_S) ≃ₗ[S] (S ⧸ I_S) :=
    { toFun := fwd
      invFun := bwd
      map_add' := fun y₁ y₂ => by
        simp only [fwd, map_add]
      map_smul' := fun s y => by
        obtain ⟨r, rfl⟩ := e.surjective s
        change qI (eIJ (qJ.symm (e r • y))) = e r • qI (eIJ (qJ.symm y))
        rw [quotientAlgEquiv_symm_smul e hJ (e r) y, AlgEquiv.symm_apply_apply e r]
        rw [eIJ.map_smul]
        have hsmul : qI (r • eIJ (qJ.symm y)) =
            e r • qI (eIJ (qJ.symm y)) :=
          quotientAlgEquiv_smul e hI r (eIJ (qJ.symm y))
        rw [hsmul]
      left_inv := fun y => by
        simp only [fwd, bwd]
        rw [qI.symm_apply_apply, eIJ.symm_apply_apply, qJ.apply_symm_apply]
      right_inv := fun y => by
        simp only [fwd, bwd]
        rw [qJ.symm_apply_apply, eIJ.apply_symm_apply, qI.apply_symm_apply] }
  refine ⟨eIJ', ?_⟩
  intro a
  change qI (eIJ (qJ.symm (Ideal.Quotient.mk J_S a))) = _
  rw [hqJ_symm_mk a]
  have h1 : eIJ (Ideal.Quotient.mk J_R (e.symm a)) =
      Ideal.Quotient.mk I_R (e.symm a) := heIJ (e.symm a)
  rw [h1, hqI_mk, e.apply_symm_apply]

end QuotientDataTransport

end HodgeAtoms
