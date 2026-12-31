module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.deformation_space
import HodgeAtoms.Nodes.«def».chow.deformation_space.api
import TauCeti.AlgebraicGeometry.RelativeSpec.Basic

/-!
# Generators of the deformation space under a comparison map

A morphism of deformation spaces over a morphism `r` of the bases and over the parameter pulls the
generator `x t⁻¹` back to `r^*(x) t⁻¹`.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open scoped LaurentPolynomial

namespace HodgeAtoms

universe u

/-- The generator `x t⁻¹` of the extended Rees algebra of `J`, for `x ∈ J`. -/
private theorem single_mem {R : Type u} [CommRing R] (J : Ideal R) (x : ↥(J ^ 1)) (m : ℤ) :
    (AddMonoidAlgebra.single (-1 : ℤ) x.1 : R[T;T⁻¹]).coeff m ∈ J ^ (-m).toNat := by
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with hm
  · subst hm; simpa using x.2
  · exact Ideal.zero_mem _

/-- A map of extended Rees algebras over a ring map `φ` which preserves the parameter sends `x t⁻¹` to
`φ(x) t⁻¹`. -/
private theorem extendedRees_map_single {R S : Type u} [CommRing R] [CommRing S] {I : Ideal R}
    {J : Ideal S} (φ : R →+* S) (k : extendedReesAlgebra I →+* extendedReesAlgebra J)
    (hφ : ∀ a, k (algebraMap R _ a) = algebraMap S _ (φ a))
    (t : extendedReesAlgebra I) (ht : (t : R[T;T⁻¹]) = LaurentPolynomial.T 1)
    (hk : (k t : S[T;T⁻¹]) = LaurentPolynomial.T 1)
    (x : ↥(I ^ 1)) (y : ↥(J ^ 1)) (hy : y.1 = φ x.1)
    (a : extendedReesAlgebra I) (ha : (a : R[T;T⁻¹]) = AddMonoidAlgebra.single (-1) x.1) :
    (k a : S[T;T⁻¹]) = AddMonoidAlgebra.single (-1) y.1 := by
  have h₁ : t * a = algebraMap R _ x.1 := by
    apply Subtype.ext
    change (t : R[T;T⁻¹]) * (a : R[T;T⁻¹]) = LaurentPolynomial.C x.1
    rw [ht, ha, LaurentPolynomial.T, AddMonoidAlgebra.single_mul_single, one_mul,
      ← LaurentPolynomial.single_eq_C]
    norm_num
  have h₂ : LaurentPolynomial.T 1 * (k a : S[T;T⁻¹]) = LaurentPolynomial.C y.1 := by
    have h := congrArg (fun z => (k z : S[T;T⁻¹])) h₁
    rw [hy, ← hk]
    exact (congrArg Subtype.val (map_mul k t a)).symm.trans (h.trans (congrArg Subtype.val (hφ x.1)))
  have h₃ : LaurentPolynomial.T (-1) * (LaurentPolynomial.T 1 * (k a : S[T;T⁻¹])) =
      (k a : S[T;T⁻¹]) := by
    rw [← mul_assoc, ← LaurentPolynomial.T_add]
    norm_num
  rw [← h₃, h₂, LaurentPolynomial.T, ← LaurentPolynomial.single_eq_C,
    AddMonoidAlgebra.single_mul_single, one_mul]
  norm_num

/-- Pulling a function back along `Spec σ` is applying `σ`. -/
private theorem appTop_comp_specMap {R S : CommRingCat.{u}} (σ : R ⟶ S) {Q : Scheme.{u}}
    (χ : Q ⟶ Spec S) (a : R) :
    (χ ≫ Spec.map σ).appTop ((Scheme.ΓSpecIso R).inv a) =
      χ.appTop ((Scheme.ΓSpecIso S).inv (σ a)) := by
  have h : (Scheme.ΓSpecIso S).inv (σ a) =
      (Spec.map σ).appTop ((Scheme.ΓSpecIso R).inv a) :=
    congrArg (fun q => q.hom a) (Scheme.ΓSpecIso_inv_naturality σ)
  rw [h, Scheme.Hom.comp_appTop]
  rfl

/-- Let `m` be a morphism of deformation spaces over `r` and over the parameter. If a morphism `y` to the
first one lies in the chart of `V` and its composite with `m` in the chart of `W`, with `V` mapping to
`W`, then the pullback of `x t⁻¹` along the composite is the pullback of `r^*(x) t⁻¹` along `y`. -/
theorem Scheme.IdealSheafData.appTop_single_of_comparison {T T' : Scheme.{u}} (r : T' ⟶ T)
    (I : T.IdealSheafData) (J : T'.IdealSheafData)
    (m : (Scheme.IdealSheafData.deformationSpace J).left ⟶
      (Scheme.IdealSheafData.deformationSpace I).left)
    (hm : m ≫ (Scheme.IdealSheafData.deformationSpace I).hom =
      (Scheme.IdealSheafData.deformationSpace J).hom ≫ AffineSpace.map PUnit.{u + 1} r)
    (W : T.AffineZariskiSite) (V : T'.AffineZariskiSite) (hVW : V.1 ≤ r ⁻¹ᵁ W.1) {Q : Scheme.{u}}
    (y : Q ⟶ (Scheme.IdealSheafData.deformationSpace J).left)
    (χ : Q ⟶ Spec (CommRingCat.of (extendedReesAlgebra (I.ideal ⟨W.1, W.2⟩))))
    (χ' : Q ⟶ Spec (CommRingCat.of (extendedReesAlgebra (J.ideal ⟨V.1, V.2⟩))))
    (hχ : y ≫ m = χ ≫ (Scheme.AffineZariskiSite.relativeGluingData
      (Scheme.IdealSheafData.extReesStructureMap_coequifibered I)).cover.f W)
    (hχ' : y = χ' ≫ (Scheme.AffineZariskiSite.relativeGluingData
      (Scheme.IdealSheafData.extReesStructureMap_coequifibered J)).cover.f V)
    (x : ↥(I.ideal ⟨W.1, W.2⟩ ^ 1)) (x' : ↥(J.ideal ⟨V.1, V.2⟩ ^ 1))
    (hx' : (x' : Γ(T', V.1)) = r.appLE W.1 V.1 hVW x)
    (a : extendedReesAlgebra (I.ideal ⟨W.1, W.2⟩))
    (ha : (a : LaurentPolynomial Γ(T, W.1)) = AddMonoidAlgebra.single (-1) x.1)
    (a' : extendedReesAlgebra (J.ideal ⟨V.1, V.2⟩))
    (ha' : (a' : LaurentPolynomial Γ(T', V.1)) = AddMonoidAlgebra.single (-1) x'.1) :
    χ.appTop ((Scheme.ΓSpecIso _).inv a) = χ'.appTop ((Scheme.ΓSpecIso _).inv a') := by
  let HI := Scheme.IdealSheafData.extReesStructureMap_coequifibered I
  let HJ := Scheme.IdealSheafData.extReesStructureMap_coequifibered J
  let E := Scheme.AffineZariskiSite.relativeGluingData HI
  let E' := Scheme.AffineZariskiSite.relativeGluingData HJ
  let αI := (Scheme.IdealSheafData.extReesStructureMap I).app (op W)
  let αJ := (Scheme.IdealSheafData.extReesStructureMap J).app (op V)
  have hb : (Scheme.IdealSheafData.deformationSpace I).hom ≫ (𝔸(PUnit.{u + 1}; T) ↘ T) = E.toBase :=
    Scheme.IdealSheafData.deformationSpace_base I
  have hb' : (Scheme.IdealSheafData.deformationSpace J).hom ≫ (𝔸(PUnit.{u + 1}; T') ↘ T') =
      E'.toBase := Scheme.IdealSheafData.deformationSpace_base J
  have hmb : m ≫ E.toBase = E'.toBase ≫ r :=
    (congrArg (m ≫ ·) hb).symm.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (𝔸(PUnit.{u + 1}; T) ↘ T)) hm).trans ((Category.assoc _ _ _).trans
        ((congrArg ((Scheme.IdealSheafData.deformationSpace J).hom ≫ ·)
          (AffineSpace.map_over (n := PUnit.{u + 1}) r)).trans ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ r) hb'))))))
  have hW : IsPullback (Spec.map αI ≫ W.2.isoSpec.inv) (E.cover.f W) W.1.ι E.toBase :=
    Scheme.AffineZariskiSite.isPullback_relativeGluingData_cover HI W
  have hV : IsPullback (Spec.map αJ ≫ V.2.isoSpec.inv) (E'.cover.f V) V.1.ι E'.toBase :=
    Scheme.AffineZariskiSite.isPullback_relativeGluingData_cover HJ V
  let φ : Γ(T, W.1) ⟶ Γ(T', V.1) := r.appLE W.1 V.1 hVW
  have hφ : V.2.isoSpec.inv ≫ V.1.ι ≫ r = Spec.map φ ≫ W.2.isoSpec.inv ≫ W.1.ι := by
    have h := IsAffineOpen.SpecMap_appLE_fromSpec r W.2 V.2 hVW
    exact (Category.assoc _ _ _).symm.trans h.symm
  have hw : (Spec.map αJ ≫ Spec.map φ ≫ W.2.isoSpec.inv) ≫ W.1.ι =
      (E'.cover.f V ≫ m) ≫ E.toBase := by
    have e₁ : (Spec.map αJ ≫ Spec.map φ ≫ W.2.isoSpec.inv) ≫ W.1.ι =
        Spec.map αJ ≫ V.2.isoSpec.inv ≫ V.1.ι ≫ r :=
      (Category.assoc _ _ _).trans (congrArg (Spec.map αJ ≫ ·) ((Category.assoc _ _ _).trans hφ.symm))
    have e₂ : ((Spec.map αJ ≫ V.2.isoSpec.inv) ≫ V.1.ι) ≫ r =
        Spec.map αJ ≫ V.2.isoSpec.inv ≫ V.1.ι ≫ r :=
      (Category.assoc _ _ _).trans (Category.assoc _ _ _)
    exact e₁.trans (e₂.symm.trans ((congrArg (· ≫ r) hV.w).trans ((Category.assoc _ _ _).trans
      ((congrArg (E'.cover.f V ≫ ·) hmb.symm).trans (Category.assoc _ _ _).symm))))
  let k : Spec (CommRingCat.of (extendedReesAlgebra (J.ideal ⟨V.1, V.2⟩))) ⟶
      Spec (CommRingCat.of (extendedReesAlgebra (I.ideal ⟨W.1, W.2⟩))) := hW.lift _ _ hw
  have hk₁ : k ≫ Spec.map αI ≫ W.2.isoSpec.inv = Spec.map αJ ≫ Spec.map φ ≫ W.2.isoSpec.inv :=
    hW.lift_fst _ _ hw
  have hk₂ : k ≫ E.cover.f W = E'.cover.f V ≫ m := hW.lift_snd _ _ hw
  let ψ := Spec.preimage k
  have hψ : Spec.map ψ = k := Spec.map_preimage k
  have hbase : αI ≫ ψ = φ ≫ αJ := by
    have h : k ≫ Spec.map αI = Spec.map αJ ≫ Spec.map φ :=
      (cancel_mono W.2.isoSpec.inv).1
        ((Category.assoc _ _ _).trans (hk₁.trans (Category.assoc _ _ _).symm))
    exact Spec.map_injective ((Spec.map_comp αI ψ).trans
      ((congrArg (· ≫ Spec.map αI) hψ).trans (h.trans (Spec.map_comp φ αJ).symm)))
  have hpar : Scheme.IdealSheafData.extReesParam I W ≫ ψ = Scheme.IdealSheafData.extReesParam J V := by
    have h₁ : E.cover.f W ≫ (Scheme.IdealSheafData.deformationSpace I).hom ≫
        AffineSpace.toSpecMvPoly PUnit.{u + 1} T =
          Spec.map (Scheme.IdealSheafData.extReesParam I W) :=
      Scheme.IdealSheafData.deformationSpace_chart_parameter I W
    have h₂ : E'.cover.f V ≫ (Scheme.IdealSheafData.deformationSpace J).hom ≫
        AffineSpace.toSpecMvPoly PUnit.{u + 1} T' =
          Spec.map (Scheme.IdealSheafData.extReesParam J V) :=
      Scheme.IdealSheafData.deformationSpace_chart_parameter J V
    let σ := AffineSpace.toSpecMvPoly PUnit.{u + 1} T
    have h₃ : m ≫ (Scheme.IdealSheafData.deformationSpace I).hom ≫ σ =
        (Scheme.IdealSheafData.deformationSpace J).hom ≫ AffineSpace.toSpecMvPoly PUnit.{u + 1} T' :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ σ) hm).trans ((Category.assoc _ _ _).trans
        (congrArg ((Scheme.IdealSheafData.deformationSpace J).hom ≫ ·)
          (AffineSpace.map_toSpecMvPoly (n := PUnit.{u + 1}) r))))
    have h₄ : k ≫ E.cover.f W ≫ (Scheme.IdealSheafData.deformationSpace I).hom ≫ σ =
        E'.cover.f V ≫ m ≫ (Scheme.IdealSheafData.deformationSpace I).hom ≫ σ :=
      (Category.assoc _ _ _).symm.trans ((congrArg
        (· ≫ (Scheme.IdealSheafData.deformationSpace I).hom ≫ σ) hk₂).trans (Category.assoc _ _ _))
    exact Spec.map_injective ((Spec.map_comp (Scheme.IdealSheafData.extReesParam I W) ψ).trans
      ((congrArg (· ≫ Spec.map (Scheme.IdealSheafData.extReesParam I W)) hψ).trans
        ((congrArg (k ≫ ·) h₁).symm.trans (h₄.trans
          ((congrArg (E'.cover.f V ≫ ·) h₃).trans h₂)))))
  have hmono : Mono (E.cover.f W) :=
    (MorphismProperty.monomorphisms Scheme.{u}).of_isPullback hW (inferInstanceAs (Mono W.1.ι))
  have hχχ : χ = χ' ≫ Spec.map ψ := by
    refine (cancel_mono (E.cover.f W)).1 ?_
    refine hχ.symm.trans ((congrArg (· ≫ m) hχ').trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (χ' ≫ ·) hk₂.symm).trans ?_)
    exact (congrArg (fun z => χ' ≫ z ≫ E.cover.f W) hψ.symm).trans (Category.assoc _ _ _).symm
  let t := (Scheme.IdealSheafData.extReesParam I W).hom (MvPolynomial.X PUnit.unit)
  let t' := (Scheme.IdealSheafData.extReesParam J V).hom (MvPolynomial.X PUnit.unit)
  have ht : ψ.hom t = t' := congrArg (fun z => z.hom (MvPolynomial.X PUnit.unit)) hpar
  have hval : ψ.hom a = a' := by
    apply Subtype.ext
    refine (extendedRees_map_single φ.hom ψ.hom
      (fun b => congrArg (fun z => z.hom b) hbase) t
      (Scheme.IdealSheafData.extReesParam_X I W PUnit.unit)
      ((congrArg Subtype.val ht).trans (Scheme.IdealSheafData.extReesParam_X J V PUnit.unit))
      x x' hx' a ha).trans ha'.symm
  rw [hχχ]
  exact (appTop_comp_specMap ψ χ' a).trans
    (congrArg (fun z => χ'.appTop ((Scheme.ΓSpecIso _).inv z)) hval)

end HodgeAtoms
