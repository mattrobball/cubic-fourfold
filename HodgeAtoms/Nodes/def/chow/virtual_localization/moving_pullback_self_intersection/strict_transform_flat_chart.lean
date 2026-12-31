module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_self_intersection.strict_transform_ideal_chart
public import HodgeAtoms.Nodes.def.chow.extended_rees_algebra.saturation_flat.api
public import Hironaka.Scheme.BlowUp.InverseImage
public import Hironaka.Scheme.BlowUp.InvertibleSheaf
public import Hironaka.Manifold.BlowUp.Transform.GermIso
public import Hironaka.Algebra.ColonPow
public import StacksFrontier.AlgebraicGeometry.CartierQuotientChart.AffineSubscheme
public import StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.IdealSheafResolution
public import StacksFrontier.AlgebraicGeometry.Descent.FpqcLocalAtTarget

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Ideal.extendedReesAlgebra
open HodgeAtoms

namespace HodgeAtoms

/-- On an affine chart of the deformation space of an ideal sheaf, the closed subscheme cut out
by the strict transform ideal maps flatly to the affine line. -/
theorem flat_strictTransformIdeal_comap_chart
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    (I V : X.IdealSheafData) (U : X.affineOpens)
    (c : Spec (CommRingCat.of ↥(I.ideal U).extendedReesAlgebra) ⟶
      (Scheme.IdealSheafData.deformationSpace I).left)
    (hc : IsPullback c
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U.1) ↥(I.ideal U).extendedReesAlgebra)))
      ((Scheme.IdealSheafData.deformationSpace I).hom ≫
        (𝔸(PUnit.{u + 1}; X) ↘ X)) U.2.fromSpec)
    (hcoord : ∀ i : PUnit.{u + 1},
      ((c ≫ (Scheme.IdealSheafData.deformationSpace I).hom).appTop
        (AffineSpace.coord X i)) =
        (Scheme.ΓSpecIso (CommRingCat.of ↥(I.ideal U).extendedReesAlgebra)).inv
          (tInv (I.ideal U))) :
    Flat (((strictTransformIdeal I V).comap c).subschemeι ≫ c ≫
      (Scheme.IdealSheafData.deformationSpace I).hom ≫
        AffineSpace.map PUnit.{u + 1} f) := by
  classical
  let d := Scheme.IdealSheafData.deformationSpace I
  let R : CommRingCat := Γ(X, U.1)
  let J0 : Ideal R := I.ideal U
  let q : Ideal R := V.ideal U
  let B := ↥J0.extendedReesAlgebra
  let BH := ↥(HodgeAtoms.extendedReesAlgebra J0)
  let satH : Ideal BH := ⨆ i : ℕ,
    (Ideal.map (algebraMap R BH) q).colon
      {HodgeAtoms.extendedReesAlgebra.param J0 ^ i}
  let satTC : Ideal B := ⨆ i : ℕ,
    (Ideal.map (algebraMap R B) q).colon {tInv J0 ^ i}
  obtain ⟨f', hf'⟩ : ∃ f' : CommRingCat.of k ⟶ R, Spec.map f' = U.2.fromSpec ≫ f :=
    ⟨_, Spec.map_preimage _⟩
  letI : Algebra k ↑R := f'.hom.toAlgebra
  let E : BH ≃ₐ[↑R] B := HodgeAtoms.extendedReesAlgebra.invertEquiv J0
  have hEparam : (E.toRingEquiv : BH → B)
      (HodgeAtoms.extendedReesAlgebra.param J0) = tInv J0 := by
    apply Subtype.ext
    change J0.extendedReesAlgebra.val
      (HodgeAtoms.extendedReesAlgebra.invertEquiv J0
        (HodgeAtoms.extendedReesAlgebra.param J0)) = _
    rw [HodgeAtoms.extendedReesAlgebra.invertEquiv_apply]
    rw [show (HodgeAtoms.extendedReesAlgebra J0).val
        (HodgeAtoms.extendedReesAlgebra.param J0) = LaurentPolynomial.T 1 from
      HodgeAtoms.extendedReesAlgebra.param_coe J0]
    rw [LaurentPolynomial.invert_T]
    exact (Ideal.extendedReesAlgebra.coe_tInv J0).symm
  have hcolonMap : ∀ {A C : Type u} [CommRing A] [CommRing C] (e : A ≃+* C)
      (A0 : Ideal A) (x : A) (i : ℕ),
      Ideal.map (e : A →+* C) (A0.colon {x ^ i}) =
        (Ideal.map (e : A →+* C) A0).colon {e x ^ i} := by
    intro A C _ _ e A0 x i
    rw [← Ideal.colon_coe_span_singleton_pow A0 x i]
    rw [← Ideal.colon_coe_span_singleton_pow (Ideal.map (e : A →+* C) A0) (e x) i]
    have hp : Ideal.span {e x} = Ideal.map (e : A →+* C) (Ideal.span {x}) := by
      rw [Ideal.map_span]
      simp
    rw [hp]
    exact Ideal.map_colon_pow_equiv e A0 (Ideal.span {x}) i
  have hEsat : satH.map (E.toRingEquiv : BH →+* B) = satTC := by
    simp only [satH, satTC, Ideal.map_iSup]
    refine iSup_congr fun i => ?_
    have hme : Ideal.map (E.toRingEquiv : BH →+* B) (Ideal.map (algebraMap R BH) q) =
        Ideal.map (algebraMap R B) q := by
      rw [Ideal.map_map]
      congr 1
      apply RingHom.ext
      intro x
      exact E.commutes x
    have hmap := hcolonMap (E.toRingEquiv) (Ideal.map (algebraMap R BH) q)
      (HodgeAtoms.extendedReesAlgebra.param J0) i
    rw [hmap, hme, hEparam]
  letI : Algebra (Polynomial k) (BH ⧸ satH) := HodgeAtoms.satLineAlgebra J0 q
  have hFlatMod : Module.Flat (Polynomial k) (BH ⧸ satH) :=
    HodgeAtoms.saturation_flat_over_line (k := k) J0 q
  let mkH : ∀ {A C : Type u} [CommRing A] [CommRing C] (g : A →+* C),
      @RingHom A C (CommRing.toCommSemiring.toNonAssocSemiring)
        (CommRing.toCommSemiring.toNonAssocSemiring) := by
    intro A C _ _ g
    exact { toFun := fun x => g x
            map_one' := g.map_one
            map_mul' := g.map_mul
            map_zero' := g.map_zero
            map_add' := g.map_add }
  let φH : @RingHom (Polynomial k) (BH ⧸ satH)
      (CommRing.toCommSemiring.toNonAssocSemiring)
      (CommRing.toCommSemiring.toNonAssocSemiring) :=
    mkH (HodgeAtoms.satLineHom (k := k) J0 q)
  have hFlatH : RingHom.Flat φH := by
    rw [RingHom.Flat]
    exact hFlatMod
  let Ebar : BH ⧸ satH ≃+* B ⧸ satTC :=
    Ideal.quotientEquiv satH satTC (E.toRingEquiv) hEsat.symm
  let φB : @RingHom (Polynomial k) (B ⧸ satTC)
      (CommRing.toCommSemiring.toNonAssocSemiring)
      (CommRing.toCommSemiring.toNonAssocSemiring) :=
    (mkH Ebar.toRingHom).comp φH
  have hFlatB : RingHom.Flat φB :=
    RingHom.Flat.comp hFlatH (RingHom.Flat.of_bijective Ebar.bijective)
  let ΓB := Γ(Spec (CommRingCat.of B), ⊤)
  let e : B ≃+* ΓB := (Scheme.ΓSpecIso (CommRingCat.of B)).commRingCatIsoToRingEquiv.symm
  let K := (strictTransformIdeal I V |>.comap c)
  let Jideal : Ideal ΓB := K.ideal ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of B))⟩
  have hJideal : Jideal =
      Ideal.map (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom satTC := by
    change (strictTransformIdeal I V |>.comap c).ideal ⟨⊤, isAffineOpen_top _⟩ = _
    exact strictTransformIdeal_comap_chart_ideal_top (k := k) I V U c hc hcoord
  have hJideal' : Jideal = Ideal.map (e : B →+* ↑ΓB) satTC := by
    rw [show (e : B →+* ↑ΓB) =
        (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom from rfl]
    exact hJideal
  let QΓ := ΓB ⧸ Jideal
  let eQuot : B ⧸ satTC ≃+* QΓ :=
    Ideal.quotientEquiv satTC Jideal e hJideal'
  let φQ : @RingHom (Polynomial k) QΓ
      (CommRing.toCommSemiring.toNonAssocSemiring)
      (CommRing.toCommSemiring.toNonAssocSemiring) :=
    (mkH eQuot.toRingHom).comp φB
  have hFlatQ : RingHom.Flat φQ :=
    RingHom.Flat.comp hFlatB (RingHom.Flat.of_bijective eQuot.bijective)
  let α : Polynomial k ≃ₐ[k] MvPolynomial PUnit.{u + 1} k :=
    (MvPolynomial.uniqueAlgEquiv k PUnit.{u + 1}).symm
  let ψQ : @RingHom (MvPolynomial PUnit.{u + 1} k) QΓ
      (CommRing.toCommSemiring.toNonAssocSemiring)
      (CommRing.toCommSemiring.toNonAssocSemiring) :=
    φQ.comp (mkH α.symm.toRingHom)
  have hFlatψQ : RingHom.Flat ψQ :=
    RingHom.Flat.comp (RingHom.Flat.of_bijective α.symm.bijective) hFlatQ
  -- geometry
  let Xaff := Spec (CommRingCat.of B)
  let eSub := Stacks.CartierQuotientChart.subschemeIsoSpecQuotient K
  have hKsub : K.subschemeι =
      eSub.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk Jideal)) ≫
        Xaff.isoSpec.inv := by
    rw [← Category.assoc,
      Stacks.CartierQuotientChart.subschemeIsoSpecQuotient_hom_comp,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  let g0 : Xaff ⟶ 𝔸(PUnit.{u + 1}; Spec (CommRingCat.of k)) :=
    c ≫ d.hom ≫ AffineSpace.map PUnit.{u + 1} f
  let qJ : CommRingCat.of ΓB ⟶ CommRingCat.of QΓ :=
    CommRingCat.ofHom (Ideal.Quotient.mk Jideal)
  let gQ : Spec (CommRingCat.of QΓ) ⟶ 𝔸(PUnit.{u + 1}; Spec (CommRingCat.of k)) :=
    Spec.map qJ ≫ Xaff.isoSpec.inv ≫ g0
  have hmapK : K.subschemeι ≫ g0 = eSub.hom ≫ gQ := by
    rw [hKsub]
    simp only [gQ]
    rw [Category.assoc, Category.assoc]
  let eSp := AffineSpace.SpecIso PUnit.{u + 1} (CommRingCat.of k)
  obtain ⟨ψ0, hψ0⟩ :
      ∃ ψ0 : CommRingCat.of (MvPolynomial PUnit.{u + 1} k) ⟶ CommRingCat.of B,
        Spec.map ψ0 = g0 ≫ eSp.hom := ⟨_, Spec.map_preimage _⟩
  have hg0 : g0 = Spec.map ψ0 ≫ eSp.inv := by
    rw [hψ0, Category.assoc, eSp.hom_inv_id, Category.comp_id]
  have hψ0_C : ∀ a : k, ψ0.hom (MvPolynomial.C a) =
      algebraMap R B (f'.hom a) := by
    have h : CommRingCat.ofHom (MvPolynomial.C (σ := PUnit.{u + 1}) (R := k)) ≫ ψ0 =
        f' ≫ CommRingCat.ofHom (algebraMap R B) := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_comp, hf',
        ← AffineSpace.SpecIso_inv_over (n := PUnit.{u + 1}) (CommRingCat.of k)]
      refine (Category.assoc _ _ _).symm.trans ?_
      rw [← hg0]
      dsimp only [g0]
      rw [Category.assoc, Category.assoc, AffineSpace.map_over]
      refine (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans ?_)
      exact congrArg (· ≫ f) ((Category.assoc _ _ _).trans hc.w)
    intro a
    exact congrArg (fun m => m.hom a) h
  have hψ0_X : ψ0.hom (MvPolynomial.X PUnit.unit) = tInv J0 := by
    have h : g0.appTop (AffineSpace.coord (Spec (CommRingCat.of k)) PUnit.unit) =
        (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom (tInv J0) := by
      have h' := hcoord PUnit.unit
      rw [← AffineSpace.map_appTop_coord f] at h'
      simpa only [g0, d, Scheme.Hom.comp_appTop, CommRingCat.comp_apply] using h'
    rw [hg0, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      AffineSpace.SpecIso_inv_appTop_coord] at h
    have hn := congrArg (fun m => m.hom (MvPolynomial.X PUnit.unit))
      (Scheme.ΓSpecIso_inv_naturality ψ0)
    exact (Scheme.ΓSpecIso (CommRingCat.of B)).commRingCatIsoToRingEquiv.symm.injective (hn.trans h)
  obtain ⟨ψ, hψ⟩ :
      ∃ ψ : CommRingCat.of (MvPolynomial PUnit.{u + 1} k) ⟶ CommRingCat.of QΓ,
        Spec.map ψ = gQ ≫ eSp.hom := ⟨_, Spec.map_preimage _⟩
  let invB : CommRingCat.of B ⟶ CommRingCat.of ΓB :=
    (Scheme.ΓSpecIso (CommRingCat.of B)).inv
  have hψ_eq : ψ = ψ0 ≫ invB ≫ qJ := by
    apply Spec.map_injective
    rw [hψ]
    simp only [gQ, Category.assoc]
    rw [← hψ0]
    rw [show Xaff.isoSpec.inv = Spec.map invB from
      Scheme.isoSpec_Spec_inv (CommRingCat.of B)]
    simp only [Spec.map_comp]
    simp only [Category.assoc]
  have hψ_apply : ∀ x : MvPolynomial PUnit.{u + 1} k,
      ψ.hom x = qJ.hom (invB.hom (ψ0.hom x)) := by
    intro x
    have hcomp : ψ.hom = qJ.hom.comp (invB.hom.comp ψ0.hom) := by
      rw [hψ_eq]
      simp only [CommRingCat.hom_comp]
      rfl
    rw [hcomp]
    rfl
  have hψQ_C : ∀ a : k, ψQ (MvPolynomial.C a) =
      Ideal.Quotient.mk Jideal (invB.hom (algebraMap R B (f'.hom a))) := by
    intro a
    have hCα : α.symm (MvPolynomial.C a) = Polynomial.C a := by
      change (MvPolynomial.uniqueAlgEquiv k PUnit.{u + 1})
        (MvPolynomial.C a) = Polynomial.C a
      simp [MvPolynomial.uniqueAlgEquiv_apply]
    have hf'alg : ∀ a : k, algebraMap k ↑R a = f'.hom a := fun a => rfl
    change eQuot (Ebar ((HodgeAtoms.satLineHom (k := k) J0 q)
        (α.symm (MvPolynomial.C a)))) = _
    rw [hCα, HodgeAtoms.satLineHom_C J0 q a, hf'alg a]
    rw [Ideal.quotientEquiv_mk]
    have hEa : E.toRingEquiv (algebraMap R BH (f'.hom a)) =
        algebraMap R B (f'.hom a) := E.commutes _
    rw [hEa]
    rw [Ideal.quotientEquiv_mk]
    rfl
  have hψQ_X : ψQ (MvPolynomial.X PUnit.unit) =
      Ideal.Quotient.mk Jideal (invB.hom (tInv J0)) := by
    have hXα : α.symm (MvPolynomial.X PUnit.unit) = (Polynomial.X : Polynomial k) := by
      change (MvPolynomial.uniqueAlgEquiv k PUnit.{u + 1})
        (MvPolynomial.X PUnit.unit) = Polynomial.X
      simp [MvPolynomial.uniqueAlgEquiv_apply]
    change eQuot (Ebar ((HodgeAtoms.satLineHom (k := k) J0 q)
        (α.symm (MvPolynomial.X PUnit.unit)))) = _
    rw [hXα, HodgeAtoms.satLineHom_X J0 q]
    rw [Ideal.quotientEquiv_mk]
    have hEp : E.toRingEquiv (HodgeAtoms.extendedReesAlgebra.param J0) = tInv J0 :=
      hEparam
    rw [hEp]
    rw [Ideal.quotientEquiv_mk]
    rfl
  have hψψQ : ψ.hom = ψQ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [hψ_apply, hψ0_C a]
      change Ideal.Quotient.mk Jideal
        (invB.hom (algebraMap R B (f'.hom a))) = ψQ (MvPolynomial.C a)
      exact (hψQ_C a).symm
    · intro i
      rw [hψ_apply, hψ0_X]
      rw [show i = PUnit.unit from Subsingleton.elim _ _]
      change Ideal.Quotient.mk Jideal (invB.hom (tInv J0)) =
        ψQ (MvPolynomial.X PUnit.unit)
      exact hψQ_X.symm
  have hFlatψ : RingHom.Flat ψ.hom := by
    rw [hψψQ]
    exact hFlatψQ
  have hFlatSpecψ : Flat (Spec.map ψ) :=
    (HasRingHomProperty.Spec_iff (P := @Flat)).2 hFlatψ
  have hFlatgQ : Flat gQ := by
    have hgQ : gQ = Spec.map ψ ≫ eSp.inv := by
      rw [hψ, Category.assoc, eSp.hom_inv_id, Category.comp_id]
    rw [hgQ]
    infer_instance
  have hFlatMapK : Flat (K.subschemeι ≫ g0) := by
    rw [hmapK]
    infer_instance
  change Flat (K.subschemeι ≫ g0)
  exact hFlatMapK

end HodgeAtoms

end
