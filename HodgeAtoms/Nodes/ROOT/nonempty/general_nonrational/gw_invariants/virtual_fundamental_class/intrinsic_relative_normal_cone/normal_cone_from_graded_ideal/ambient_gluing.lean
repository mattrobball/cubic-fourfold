module
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.RelativeSpec.Basic
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.Sections
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.RingTheory.TensorProduct.Quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.associated_graded_rees_bridge
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal_public.gradedStructureMap_coequifibered

public section

namespace HodgeAtoms
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
open scoped TensorProduct DirectSum
open Polynomial

universe u
variable {R : Type u} [CommRing R] (J : Ideal R)

private theorem associatedGradedQuotientTensor :
    ∃ e : J.AssociatedGraded ≃ₐ[R ⧸ J] ((R ⧸ J) ⊗[R] reesAlgebra J),
      ∀ (n : ℕ) (x : ↥(J ^ n)) (p : reesAlgebra J), (p : R[X]) = monomial n (x : R) →
        e (Ideal.AssociatedGraded.mk J n x) = 1 ⊗ₜ[R] p := by
  obtain ⟨e, he⟩ := associatedGraded_reesQuotient_bridge J
  let eR : J.AssociatedGraded ≃ₐ[R] (reesAlgebra J ⧸ reesShiftIdeal J) :=
    AlgEquiv.ofRingEquiv (e := e) (by
        intro r
        change e (algebraMap R J.AssociatedGraded r) = _
        rw [← Ideal.AssociatedGraded.mk_zero ⟨r, J.mem_pow_zero r⟩]
        rw [he 0 ⟨r, J.mem_pow_zero r⟩
          ⟨monomial 0 r, reesAlgebra.monomial_mem.mpr (J.mem_pow_zero r)⟩ rfl]
        rw [IsScalarTower.algebraMap_apply R (reesAlgebra J)]
        congr 1)
  change J.AssociatedGraded ≃ₐ[R] (reesAlgebra J ⧸ J.map (algebraMap R (reesAlgebra J))) at eR
  let q := Algebra.TensorProduct.quotIdealMapEquivQuotTensor (reesAlgebra J) J
  refine ⟨AlgEquiv.extendScalarsOfSurjective Ideal.Quotient.mk_surjective
    (eR.trans (q.restrictScalars R)), ?_⟩
  intro n x p hp
  change q (e (Ideal.AssociatedGraded.mk J n x)) = _
  rw [he n x p hp]
  exact Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk (reesAlgebra J) J p

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

/-- The associated graded algebra is the pushout of the Rees algebra along the quotient
map. The right coprojection takes each monomial to its homogeneous class. -/
private theorem associatedGraded_isPushout_rees (J : Ideal R) :
    ∃ ρ : CommRingCat.of (reesAlgebra J) ⟶ CommRingCat.of J.AssociatedGraded,
      (∀ (n : ℕ) (x : ↥(J ^ n)) (p : reesAlgebra J), (p : R[X]) = monomial n (x : R) →
        ρ p = Ideal.AssociatedGraded.mk J n x) ∧
      IsPushout
        (CommRingCat.ofHom (Ideal.Quotient.mk J))
        (CommRingCat.ofHom (algebraMap R (reesAlgebra J)))
        (CommRingCat.ofHom (algebraMap (R ⧸ J) J.AssociatedGraded))
        ρ := by
  obtain ⟨e, h⟩ := associatedGradedQuotientTensor J
  let ρ : reesAlgebra J →+* J.AssociatedGraded :=
    e.symm.toRingEquiv.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom
  refine ⟨CommRingCat.ofHom ρ, ?_, ?_⟩
  · intro n x p hp
    change e.symm (1 ⊗ₜ[R] p) = _
    rw [← h n x p hp, e.symm_apply_apply]
  refine (CommRingCat.isPushout_tensorProduct R (R ⧸ J) (reesAlgebra J)).of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _) e.symm.toRingEquiv.toCommRingCatIso (by simp) (by simp)
    ?_ ?_
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro s
    change e.symm (s ⊗ₜ[R] 1) = algebraMap (R ⧸ J) J.AssociatedGraded s
    simpa only [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply] using
      e.symm.commutes (s : R ⧸ J)
  · simp only [Iso.refl_hom, Category.id_comp]
    rfl


open TauCeti.AlgebraicGeometry Opposite

/-- Comparing the two pushouts identifies sections of the pullback of the Rees algebra with
the associated graded ring. The comparison respects the base ring and the Rees quotient map. -/
private theorem closedImmersion_gradedSectionsComparison {U P : Scheme.{u}} (f : U ⟶ P)
    [IsClosedImmersion f] (a : P.affineOpens) :
    let V := f ⁻¹ᵁ a.1
    let A := f.ker.reesAlgebra
    let B := (GradedQuasicoherentAlgebra.pullback f).obj A
    ∃ e : CommRingCat.of ((f.ker.ideal a).AssociatedGraded) ≅
        CommRingCat.of (⨁ n : ℕ, Γ(B.obj.X n, V)),
      (∀ r : Γ(P, a.1), e.hom (algebraMap Γ(P, a.1) (f.ker.ideal a).AssociatedGraded r) =
        algebraMap Γ(U, V) (⨁ n : ℕ, Γ(B.obj.X n, V)) (f.app a.1 r)) ∧
      ∀ (n : ℕ) (x : ↥((f.ker.ideal a) ^ n)) (p : reesAlgebra (f.ker.ideal a)),
        (p : Γ(P, a.1)[X]) = monomial n (x : Γ(P, a.1)) →
        e.hom (Ideal.AssociatedGraded.mk (f.ker.ideal a) n x) =
          GradedQuasicoherentAlgebra.pullbackGradedSections f A (le_refl V)
            ((f.ker.reesAlgebraSectionsEquiv a.2).symm p) := by
  dsimp only
  let V := f ⁻¹ᵁ a.1
  let A := f.ker.reesAlgebra
  let B := (GradedQuasicoherentAlgebra.pullback f).obj A
  let J := f.ker.ideal a
  let g := f.app a.1
  let eBase : (Γ(P, a.1) ⧸ J) ≃+* Γ(U, V) :=
    (Ideal.quotEquivOfEq (f.ker_apply a)).trans
      (g.hom.quotientKerEquivOfSurjective (f.app_surjective a.1 a.2))
  have eBase_mk (r : Γ(P, a.1)) : eBase (Ideal.Quotient.mk J r) = g r := by
    change g.hom.quotientKerEquivOfSurjective (f.app_surjective a.1 a.2)
      ((Ideal.quotEquivOfEq (f.ker_apply a)) (Ideal.Quotient.mk (f.ker.ideal a) r)) = _
    rw [Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]
  obtain ⟨ρ, hρ, h⟩ := associatedGraded_isPushout_rees J
  let reesIso := (f.ker.reesAlgebraSectionsEquiv a.2).toRingEquiv.toCommRingCatIso
  let k := GradedQuasicoherentAlgebra.pullbackGradedSections f A (le_refl V)
  have hNative := GradedQuasicoherentAlgebra.isPushout_pullbackGradedSections
    f A (le_refl V) a.2 (a.2.preimage f)
  rw [Scheme.Hom.appLE_eq_app] at hNative
  have h' : IsPushout g
      (CommRingCat.ofHom (algebraMap Γ(P, a.1) (⨁ n : ℕ, Γ(A.obj.X n, a.1))))
      (CommRingCat.ofHom ((algebraMap (Γ(P, a.1) ⧸ J) J.AssociatedGraded).comp
        eBase.symm.toRingHom)) (reesIso.hom ≫ ρ) := by
    refine h.of_iso (Iso.refl _) eBase.toCommRingCatIso reesIso.symm (Iso.refl _) ?_ ?_ ?_ ?_
    · apply CommRingCat.hom_ext
      exact RingHom.ext eBase_mk
    · apply CommRingCat.hom_ext
      exact RingHom.ext (f.ker.reesAlgebraSectionsEquiv a.2).symm.commutes
    · apply CommRingCat.hom_ext
      apply RingHom.ext
      intro s
      change algebraMap (Γ(P, a.1) ⧸ J) J.AssociatedGraded s =
        algebraMap (Γ(P, a.1) ⧸ J) J.AssociatedGraded (eBase.symm (eBase s))
      rw [RingEquiv.symm_apply_apply]
    · simp
  let e := h'.isoIsPushout _ _ hNative
  refine ⟨e, ?_, ?_⟩
  · intro r
    have hBase := DFunLike.congr_fun
      (congrArg CommRingCat.Hom.hom (h'.inl_isoIsPushout_hom _ _ hNative)) (g r)
    change e.hom (algebraMap (Γ(P, a.1) ⧸ J) J.AssociatedGraded (eBase.symm (g r))) = _
      at hBase
    rw [← eBase_mk r, RingEquiv.symm_apply_apply,
      Ideal.AssociatedGraded.algebraMap_quotient_mk] at hBase
    exact hBase
  · intro n x p hp
    rw [← hρ n x p hp]
    have hRees := DFunLike.congr_fun
      (congrArg CommRingCat.Hom.hom (h'.inr_isoIsPushout_hom _ _ hNative)) (reesIso.inv p)
    change e.hom (ρ (reesIso.hom (reesIso.inv p))) = k (reesIso.inv p) at hRees
    have hpp : reesIso.hom (reesIso.inv p) = p :=
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom reesIso.inv_hom_id) p
    rw [hpp] at hRees
    exact hRees


open MonoidalCategory

set_option backward.isDefEq.respectTransparency false in
private theorem reesSectionsEquiv_restrict {P : Scheme.{u}} (I : P.IdealSheafData)
    {a b : P.affineOpens} (h : a.1 ≤ b.1) (z : ⨁ n : ℕ, Γ(I.reesAlgebra.obj.X n, b.1)) :
    (I.reesAlgebraSectionsEquiv a.2
      (I.reesAlgebra.obj.restrictGradedSections (homOfLE h) z) : Γ(P, a.1)[X]) =
      (I.reesAlgebraSectionsEquiv b.2 z : Γ(P, b.1)[X]).map
        (P.presheaf.map (homOfLE h).op).hom := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, AddMemClass.coe_add, Polynomial.map_add, hx, hy]
  | of n x =>
    rw [CommMon.restrictGradedSections_of, I.coe_reesAlgebraSectionsEquiv_of,
      I.coe_reesAlgebraSectionsEquiv_of, Polynomial.map_monomial]
    let η : I.reesAlgebra.obj.X n ⟶ 𝟙_ P.Modules :=
      eqToHom (congrFun I.reesAlgebra_obj_X n) ≫ (I ^ n).sheafι
    have hn := PresheafOfModules.naturality_apply η.val (homOfLE h).op x
    change η.app a.1 ((I.reesAlgebra.obj.X n).presheaf.map (homOfLE h).op x) =
      (P.presheaf.map (homOfLE h).op).hom (η.app b.1 x) at hn
    change monomial (R := Γ(P, a.1)) n
        (η.app a.1 ((I.reesAlgebra.obj.X n).presheaf.map (homOfLE h).op x)) =
      monomial n ((P.presheaf.map (homOfLE h).op).hom (η.app b.1 x))
    exact congrArg (monomial (R := Γ(P, a.1)) n) hn

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

private noncomputable def coneSectionsIso {U P : Scheme.{u}} (f : U ⟶ P)
    [IsClosedImmersion f] (a : P.affineOpens) :
      CommRingCat.of ((f.ker.ideal a).AssociatedGraded) ≅
        CommRingCat.of (⨁ n : ℕ,
          Γ(((GradedQuasicoherentAlgebra.pullback f).obj f.ker.reesAlgebra).obj.X n, f ⁻¹ᵁ a.1)) :=
  Classical.choose (closedImmersion_gradedSectionsComparison f a)

/-- The chosen comparison sends each homogeneous class to the corresponding
pulled-back Rees section. -/
private theorem coneSectionsIso_mk {U P : Scheme.{u}} (f : U ⟶ P)
    [IsClosedImmersion f] (a : P.affineOpens)
    (n : ℕ) (x : ↥((f.ker.ideal a) ^ n)) (p : reesAlgebra (f.ker.ideal a))
    (hp : (p : Γ(P, a.1)[X]) = monomial n (x : Γ(P, a.1))) :
    (coneSectionsIso f a).hom (Ideal.AssociatedGraded.mk (f.ker.ideal a) n x) =
      GradedQuasicoherentAlgebra.pullbackGradedSections f f.ker.reesAlgebra (le_refl (f ⁻¹ᵁ a.1))
        ((f.ker.reesAlgebraSectionsEquiv a.2).symm p) :=
  (Classical.choose_spec (closedImmersion_gradedSectionsComparison f a)).2 n x p hp

/-- The comparison isomorphisms fixed by the base-ring and homogeneous-generator formulas
commute with restriction to smaller affine opens. -/
private theorem coneSectionsIso_restrict {U P : Scheme.{u}} (f : U ⟶ P)
    [IsClosedImmersion f] {a b : P.affineOpens} (h : a.1 ≤ b.1) :
    let I := f.ker
    let φ := (P.presheaf.map (homOfLE h).op).hom
    let hφ : I.ideal b ≤ (I.ideal a).comap φ :=
      Ideal.map_le_iff_le_comap.mp (le_of_eq (I.map_ideal h))
    let B := (GradedQuasicoherentAlgebra.pullback f).obj I.reesAlgebra
    (B.obj.restrictGradedSections (homOfLE (f.preimage_mono h))).comp (coneSectionsIso f b).hom.hom =
      (coneSectionsIso f a).hom.hom.comp (Ideal.AssociatedGraded.map φ hφ) := by
  dsimp only
  let I := f.ker
  let A := I.reesAlgebra
  let B := (GradedQuasicoherentAlgebra.pullback f).obj A
  let φ := (P.presheaf.map (homOfLE h).op).hom
  let hφ : I.ideal b ≤ (I.ideal a).comap φ :=
    Ideal.map_le_iff_le_comap.mp (le_of_eq (I.map_ideal h))
  apply Ideal.AssociatedGraded.ringHom_ext
  intro n x
  let x' : ↥((I.ideal a) ^ n) := ⟨φ x, by
    apply Ideal.mem_comap.mp
    apply Ideal.map_le_iff_le_comap.mp ?_ x.2
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr hφ) n⟩
  let p : reesAlgebra (I.ideal b) := ⟨monomial n (x : Γ(P,b.1)), reesAlgebra.monomial_mem.mpr x.2⟩
  let p' : reesAlgebra (I.ideal a) := ⟨monomial n (x' : Γ(P,a.1)), reesAlgebra.monomial_mem.mpr x'.2⟩
  change B.obj.restrictGradedSections (homOfLE (f.preimage_mono h))
    ((coneSectionsIso f b).hom (Ideal.AssociatedGraded.mk (I.ideal b) n x)) =
      (coneSectionsIso f a).hom (Ideal.AssociatedGraded.map φ hφ
        (Ideal.AssociatedGraded.mk (I.ideal b) n x))
  rw [Ideal.AssociatedGraded.map_mk, coneSectionsIso_mk f b n x p rfl,
    coneSectionsIso_mk f a n x' p' rfl]
  have hpoly : A.obj.restrictGradedSections (homOfLE h) ((I.reesAlgebraSectionsEquiv b.2).symm p) =
      (I.reesAlgebraSectionsEquiv a.2).symm p' := by
    apply (I.reesAlgebraSectionsEquiv a.2).injective
    apply Subtype.ext
    rw [reesSectionsEquiv_restrict I h, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    exact Polynomial.map_monomial φ
  rw [← hpoly]
  rw [GradedQuasicoherentAlgebra.restrictGradedSections_pullbackGradedSections,
    GradedQuasicoherentAlgebra.pullbackGradedSections_restrictGradedSections]


private noncomputable def associatedGradedCongr {R S : Type u} [CommRing R] [CommRing S]
    (e : R ≃+* S) (I : Ideal R) (J : Ideal S) (h : I = J.comap e.toRingHom) :
    I.AssociatedGraded ≃+* J.AssociatedGraded := by
  have h₁ : I ≤ J.comap e.toRingHom := h.le
  have h₂ : J ≤ I.comap e.symm.toRingHom := by
    intro y hy
    rw [h]
    change e (e.symm y) ∈ J
    rwa [e.apply_symm_apply]
  refine { __ := Ideal.AssociatedGraded.map e.toRingHom h₁
           invFun := Ideal.AssociatedGraded.map e.symm.toRingHom h₂
           left_inv := ?_
           right_inv := ?_ }
  · have hm : (Ideal.AssociatedGraded.map e.symm.toRingHom h₂).comp
        (Ideal.AssociatedGraded.map e.toRingHom h₁) = RingHom.id _ := by
      apply Ideal.AssociatedGraded.ringHom_ext
      intro n x
      simp only [RingHom.comp_apply, Ideal.AssociatedGraded.map_mk, RingHom.id_apply]
      exact congrArg _ (Subtype.ext (e.symm_apply_apply x))
    exact DFunLike.congr_fun hm
  · have hm : (Ideal.AssociatedGraded.map e.toRingHom h₁).comp
        (Ideal.AssociatedGraded.map e.symm.toRingHom h₂) = RingHom.id _ := by
      apply Ideal.AssociatedGraded.ringHom_ext
      intro n x
      simp only [RingHom.comp_apply, Ideal.AssociatedGraded.map_mk, RingHom.id_apply]
      exact congrArg _ (Subtype.ext (e.apply_symm_apply x))
    exact DFunLike.congr_fun hm

private theorem ker_ideal_compIso {U P Q : Scheme.{u}} (f : U ⟶ Q) [IsClosedImmersion f]
    (g : Q ⟶ P) [IsIso g] (a : P.affineOpens) :
    (f ≫ g).ker.ideal a =
      (f.ker.ideal ⟨g ⁻¹ᵁ a.1, a.2.preimage g⟩).comap (g.app a.1).hom := by
  rw [Scheme.Hom.ker_apply, Scheme.Hom.ker_apply, Scheme.Hom.comp_app]
  rfl

/-- Changing the ambient scheme by an isomorphism identifies the concrete associated
graded rings via the map on functions. -/
private noncomputable def associatedGraded_compIso {U P Q : Scheme.{u}} (f : U ⟶ Q)
    [IsClosedImmersion f] (g : Q ⟶ P) [IsIso g] (a : P.affineOpens) :
    CommRingCat.of (((f ≫ g).ker.ideal a).AssociatedGraded) ≅
      CommRingCat.of ((f.ker.ideal ⟨g ⁻¹ᵁ a.1, a.2.preimage g⟩).AssociatedGraded) :=
  (associatedGradedCongr (asIso (g.app a.1)).commRingCatIsoToRingEquiv
    _ _ (ker_ideal_compIso f g a)).toCommRingCatIso


private theorem associatedGraded_compIso_algebraMap {U P Q : Scheme.{u}} (f : U ⟶ Q)
    [IsClosedImmersion f] (g : Q ⟶ P) [IsIso g] (a : P.affineOpens) (r : Γ(P, a.1)) :
    (associatedGraded_compIso f g a).hom
        (algebraMap Γ(P, a.1) ((f ≫ g).ker.ideal a).AssociatedGraded r) =
      algebraMap Γ(Q, g ⁻¹ᵁ a.1)
        (f.ker.ideal ⟨g ⁻¹ᵁ a.1, a.2.preimage g⟩).AssociatedGraded (g.app a.1 r) :=
  Ideal.AssociatedGraded.map_algebraMap _ _ r

set_option backward.isDefEq.respectTransparency false in
private theorem associatedGraded_compIso_restrict {U P Q : Scheme.{u}} (f : U ⟶ Q)
    [IsClosedImmersion f] (g : Q ⟶ P) [IsIso g] {a b : P.affineOpens} (h : a.1 ≤ b.1) :
    let a' : Q.affineOpens := ⟨g ⁻¹ᵁ a.1, a.2.preimage g⟩
    let b' : Q.affineOpens := ⟨g ⁻¹ᵁ b.1, b.2.preimage g⟩
    let φ := (P.presheaf.map (homOfLE h).op).hom
    let ψ := (Q.presheaf.map (homOfLE (g.preimage_mono h)).op).hom
    let i := f ≫ g
    let hφ : i.ker.ideal b ≤ (i.ker.ideal a).comap φ :=
      Ideal.map_le_iff_le_comap.mp (le_of_eq (i.ker.map_ideal h))
    let hψ : f.ker.ideal b' ≤ (f.ker.ideal a').comap ψ :=
      Ideal.map_le_iff_le_comap.mp (le_of_eq (f.ker.map_ideal (g.preimage_mono h)))
    (Ideal.AssociatedGraded.map ψ hψ).comp (associatedGraded_compIso f g b).hom.hom =
      (associatedGraded_compIso f g a).hom.hom.comp (Ideal.AssociatedGraded.map φ hφ) := by
  dsimp only
  let kh := f ≫ g
  let φ := (P.presheaf.map (homOfLE h).op).hom
  let ψ := (Q.presheaf.map (homOfLE (g.preimage_mono h)).op).hom
  have hφ : kh.ker.ideal b ≤ (kh.ker.ideal a).comap φ :=
    Ideal.map_le_iff_le_comap.mp (le_of_eq (kh.ker.map_ideal h))
  apply Ideal.AssociatedGraded.ringHom_ext
  intro n x
  change Ideal.AssociatedGraded.map ψ _
      (Ideal.AssociatedGraded.map (g.app b.1).hom _
        (Ideal.AssociatedGraded.mk (kh.ker.ideal b) n x)) =
    Ideal.AssociatedGraded.map (g.app a.1).hom _
      (Ideal.AssociatedGraded.map φ hφ (Ideal.AssociatedGraded.mk (kh.ker.ideal b) n x))
  rw [Ideal.AssociatedGraded.map_mk (g.app b.1).hom _ x,
    Ideal.AssociatedGraded.map_mk ψ _, Ideal.AssociatedGraded.map_mk φ hφ x,
    Ideal.AssociatedGraded.map_mk (g.app a.1).hom _]
  apply congrArg (Ideal.AssociatedGraded.mk _ n)
  apply Subtype.ext
  have hn := congrArg CommRingCat.Hom.hom (g.naturality (homOfLE h).op).symm
  exact DFunLike.congr_fun hn (x : Γ(P,b.1))


private def preimageAffineSite {U P : Scheme.{u}} (f : U ⟶ P) [IsAffineHom f] :
    P.AffineZariskiSite ⥤ U.AffineZariskiSite :=
  Monotone.functor (f := fun a => ⟨f ⁻¹ᵁ a.val, a.property.preimage f⟩)
    fun a b ⟨r, hr⟩ => ⟨f.app b.val r, by simp only [← f.preimage_basicOpen, hr]⟩

/-- The chart ring isomorphism for `f ≫ g`: the associated graded ring of `(f ≫ g).ker`
on an affine open of the ambient scheme is identified with the sections of the pulled-back
Rees algebra, by composing the associated-graded comparison along `g`, the cone sections
isomorphism for `f`, and the graded sections equivalence. -/
private noncomputable def gluedChartIso {U P Q : Scheme.{u}} (f : U ⟶ Q)
    [IsClosedImmersion f] (g : Q ⟶ P) [IsIso g] (a : P.AffineZariskiSite) :
    CommRingCat.of (((f ≫ g).ker.ideal ⟨a.val, a.property⟩).AssociatedGraded) ≅
      CommRingCat.of Γ(((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj
        ((GradedQuasicoherentAlgebra.pullback f).obj f.ker.reesAlgebra)).obj).X,
        (f ≫ g) ⁻¹ᵁ a.val) :=
  associatedGraded_compIso f g ⟨a.val, a.property⟩ ≪≫
    coneSectionsIso f ⟨g ⁻¹ᵁ a.val, a.property.preimage g⟩ ≪≫
    (GradedQuasicoherentAlgebra.gradedSectionsEquiv
      ((GradedQuasicoherentAlgebra.pullback f).obj f.ker.reesAlgebra)
      ((preimageAffineSite (f ≫ g)).obj a).val
      ((preimageAffineSite (f ≫ g)).obj a).property).toRingEquiv.toCommRingCatIso

/-- The chart ring isomorphism sends the homogeneous class of `x` to the graded sections
image of the pulled-back Rees monomial section for `g x`. -/
private theorem gluedChartIso_mk {U P Q : Scheme.{u}} (f : U ⟶ Q)
    [IsClosedImmersion f] (g : Q ⟶ P) [IsIso g] (a : P.AffineZariskiSite)
    (n : ℕ) (x : ↥(((f ≫ g).ker.ideal ⟨a.val, a.property⟩) ^ n))
    (p : reesAlgebra (f.ker.ideal ⟨g ⁻¹ᵁ a.val, a.property.preimage g⟩))
    (hp : (p : Γ(Q, g ⁻¹ᵁ a.val)[X]) = monomial n (g.app a.val (x : Γ(P, a.val)))) :
    (gluedChartIso f g a).hom (Ideal.AssociatedGraded.mk _ n x) =
      GradedQuasicoherentAlgebra.gradedSectionsEquiv
        ((GradedQuasicoherentAlgebra.pullback f).obj f.ker.reesAlgebra)
        ((preimageAffineSite (f ≫ g)).obj a).val
        ((preimageAffineSite (f ≫ g)).obj a).property
        (GradedQuasicoherentAlgebra.pullbackGradedSections f f.ker.reesAlgebra
          (le_refl ((preimageAffineSite (f ≫ g)).obj a).val)
          ((f.ker.reesAlgebraSectionsEquiv (a.property.preimage g)).symm p)) := by
  change GradedQuasicoherentAlgebra.gradedSectionsEquiv
        ((GradedQuasicoherentAlgebra.pullback f).obj f.ker.reesAlgebra)
        ((preimageAffineSite (f ≫ g)).obj a).val
        ((preimageAffineSite (f ≫ g)).obj a).property
      ((coneSectionsIso f ⟨g ⁻¹ᵁ a.val, a.property.preimage g⟩).hom
        ((associatedGraded_compIso f g ⟨a.val, a.property⟩).hom
          (Ideal.AssociatedGraded.mk _ n x))) = _
  have hcomp : (associatedGraded_compIso f g ⟨a.val, a.property⟩).hom
        (Ideal.AssociatedGraded.mk _ n x) =
      Ideal.AssociatedGraded.map (g.app a.val).hom _
        (Ideal.AssociatedGraded.mk _ n x) := rfl
  have h1 := Ideal.AssociatedGraded.map_mk (g.app a.val).hom
    (ker_ideal_compIso f g ⟨a.val, a.property⟩).le
    (n := n) x
  have h2 := congrArg
    (fun y => (coneSectionsIso f ⟨g ⁻¹ᵁ a.val, a.property.preimage g⟩).hom.hom y) h1
  rw [hcomp, h2]
  exact congrArg _ (coneSectionsIso_mk f ⟨g ⁻¹ᵁ a.val, a.property.preimage g⟩ n _ p hp)

set_option backward.isDefEq.respectTransparency false in
/-- The affine coordinate comparisons glue to an isomorphism over the ambient scheme. -/
private theorem gluedAssociatedGraded_to_pulledBackReesAlongIso {U P Q : Scheme.{u}} (f : U ⟶ Q)
    [IsClosedImmersion f] (g : Q ⟶ P) [IsIso g] :
    let i := f ≫ g
    let B := (GradedQuasicoherentAlgebra.pullback f).obj f.ker.reesAlgebra
    let D := (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B).obj
    let G := Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)
    ∃ m : G.glued ≅ D.relativeSpec, m.hom ≫ D.relativeSpecToBase ≫ i = G.toBase ∧
      ∀ a : P.AffineZariskiSite,
        Spec.map (gluedChartIso f g a).inv ≫
            D.relativeSpecCover.f ((preimageAffineSite i).obj a) =
          G.cover.f a ≫ m.hom := by
  dsimp only
  let i := f ≫ g
  let B := (GradedQuasicoherentAlgebra.pullback f).obj f.ker.reesAlgebra
  let D := (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B).obj
  let G := Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)
  let pre := preimageAffineSite i
  let preQ (a : P.AffineZariskiSite) : Q.affineOpens :=
    ⟨g ⁻¹ᵁ a.val, a.property.preimage g⟩
  let e := gluedChartIso f g
  let χ (a : P.AffineZariskiSite) := Spec.map (e a).inv ≫ D.relativeSpecCover.f (pre.obj a)
  have hχ (a : P.AffineZariskiSite) : χ a ≫ D.relativeSpecToBase ≫ i =
      Spec.map (CommRingCat.ofHom
        (algebraMap Γ(P, a.val) (i.ker.ideal ⟨a.val, a.property⟩).AssociatedGraded)) ≫
        a.property.fromSpec := by
    dsimp only [χ]
    rw [Category.assoc, ← Category.assoc (D.relativeSpecCover.f (pre.obj a)),
      CommMon.relativeSpecCover_f_relativeSpecToBase]
    simp only [Category.assoc]
    rw [← IsAffineOpen.SpecMap_appLE_fromSpec i a.property (pre.obj a).property le_rfl,
      ← Spec.map_comp_assoc, ← Spec.map_comp_assoc, CommMon.toSectionsPresheaf_app]
    have happ : i.appLE a.val (pre.obj a).val (le_rfl) = i.app a.val :=
      i.appLE_eq_app
    rw [happ]
    apply congrArg (fun g ↦ Spec.map g ≫ a.property.fromSpec)
    rw [← cancel_mono (e a).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    let a' : P.affineOpens := ⟨a.val, a.property⟩
    let aq := preQ a
    have hbase :=
      (Classical.choose_spec (closedImmersion_gradedSectionsComparison f aq)).1 (g.app a.val r)
    change algebraMap Γ(U, (pre.obj a).val) Γ(D.X, (pre.obj a).val)
        (f.app aq.1 (g.app a.val r)) =
      GradedQuasicoherentAlgebra.gradedSectionsEquiv B (pre.obj a).val (pre.obj a).property
        ((coneSectionsIso f aq).hom ((associatedGraded_compIso f g a').hom
          (algebraMap Γ(P, a.val) (i.ker.ideal a').AssociatedGraded r)))
    rw [associatedGraded_compIso_algebraMap f g a' r,
      show (coneSectionsIso f aq).hom
          (algebraMap Γ(Q, aq.1) (f.ker.ideal aq).AssociatedGraded (g.app a.val r)) = _ from hbase]
    exact ((GradedQuasicoherentAlgebra.gradedSectionsEquiv B _ (pre.obj a).property).commutes _).symm
  have hι {a b : P.AffineZariskiSite} (k : a ⟶ b) :
      G.functor.map k ≫ χ b = χ a := by
    let h : a.val ≤ b.val := Scheme.AffineZariskiSite.toOpens_mono (leOfHom k)
    let l : (pre.obj a).val ⟶ (pre.obj b).val := homOfLE (i.preimage_mono h)
    let φ := (P.presheaf.map (homOfLE h).op).hom
    let a' : P.affineOpens := ⟨a.val, a.property⟩
    let b' : P.affineOpens := ⟨b.val, b.property⟩
    let α : CommRingCat.of ((i.ker.ideal b').AssociatedGraded) ⟶
        CommRingCat.of ((i.ker.ideal a').AssociatedGraded) :=
      CommRingCat.ofHom (Ideal.AssociatedGraded.map (I := i.ker.ideal b')
        (J := i.ker.ideal a') φ (Ideal.map_le_iff_le_comap.mp (le_of_eq (i.ker.map_ideal h))))
    let β : CommRingCat.of Γ(D.X, (pre.obj b).val) ⟶
        CommRingCat.of Γ(D.X, (pre.obj a).val) := CommRingCat.ofHom (D.restrictSections l)
    have he : (e b).hom ≫ β = α ≫ (e a).hom := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro z
      change β ((e b).hom z) = (e a).hom (α z)
      let aq := preQ a
      let bq := preQ b
      let zb := (associatedGraded_compIso f g b').hom z
      change D.restrictSections l
        (GradedQuasicoherentAlgebra.gradedSectionsEquiv B _ (pre.obj b).property
          ((coneSectionsIso f bq).hom zb)) =
        GradedQuasicoherentAlgebra.gradedSectionsEquiv B _ (pre.obj a).property
          ((coneSectionsIso f aq).hom ((associatedGraded_compIso f g a').hom (α z)))
      rw [GradedQuasicoherentAlgebra.gradedSectionsEquiv_apply,
        GradedQuasicoherentAlgebra.gradedSectionsEquiv_apply,
        GradedQuasicoherentAlgebra.restrictSections_gradedSectionsHom]
      apply congrArg (GradedQuasicoherentAlgebra.gradedSectionsHom B _)
      have hPull := DFunLike.congr_fun
        (coneSectionsIso_restrict f (a := aq) (b := bq) (g.preimage_mono h)) zb
      have hAmb := DFunLike.congr_fun (associatedGraded_compIso_restrict f g (a := a') (b := b') h) z
      exact hPull.trans (congrArg (coneSectionsIso f aq).hom.hom hAmb)
    have he' : (e b).inv ≫ α = β ≫ (e a).inv := by
      rw [← cancel_mono (e a).hom, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        ← he, Iso.inv_hom_id_assoc]
    have w := colimit.w D.relativeSpecGluingData.functor (pre.map k)
    change Spec.map β ≫ D.relativeSpecCover.f (pre.obj b) =
      D.relativeSpecCover.f (pre.obj a) at w
    change Spec.map α ≫ Spec.map (e b).inv ≫ D.relativeSpecCover.f (pre.obj b) =
      Spec.map (e a).inv ≫ D.relativeSpecCover.f (pre.obj a)
    rw [← Spec.map_comp_assoc, he', Spec.map_comp_assoc, w]
  let c : Cocone G.functor :=
    { pt := D.relativeSpec
      ι := { app := χ
             naturality := fun {_ _} k => by simpa only [Functor.const_obj_obj,
                Functor.const_obj_map, Category.comp_id] using hι k } }
  let m := colimit.desc G.functor c
  have hm : m ≫ D.relativeSpecToBase ≫ i = G.toBase := by
    apply colimit.hom_ext
    intro a
    rw [colimit.ι_desc_assoc, G.ι_toBase]
    change χ a ≫ D.relativeSpecToBase ≫ i = _
    rw [hχ]
    change _ = (Spec.map (CommRingCat.ofHom _) ≫ a.property.isoSpec.inv) ≫ a.val.ι
    rw [Category.assoc, a.property.isoSpec_inv_ι]
    rfl
  let cover : D.relativeSpec.OpenCover := Scheme.Cover.mkOfCovers P.AffineZariskiSite
    (fun a => D.relativeSpecCover.X (pre.obj a))
    (fun a => D.relativeSpecCover.f (pre.obj a))
    (fun z => by
      obtain ⟨V, hV, hz, _⟩ := exists_isAffineOpen_mem_and_subset
        (U := (⊤ : P.Opens)) (x := i (D.relativeSpecToBase z)) (by simp)
      let a : P.AffineZariskiSite := ⟨V, hV⟩
      have hpre : z ∈ D.relativeSpecToBase ⁻¹ᵁ (pre.obj a).val := hz
      rw [D.relativeSpecToBase_preimage] at hpre
      exact ⟨a, hpre⟩)
  have chartSquare (a : P.AffineZariskiSite) :
      IsPullback (Spec.map (e a).inv) (G.cover.f a) (cover.f a) m := by
    let t := Spec.map (D.toSectionsPresheaf.app (op (pre.obj a).val)) ≫
      (pre.obj a).property.isoSpec.inv
    have h2 := (D.isPullback_relativeSpecCover (pre.obj a)).paste_horiz
      (isPullback_morphismRestrict i a.val)
    have hp : Spec.map (e a).inv ≫ cover.f a = G.cover.f a ≫ m :=
      (colimit.ι_desc c a).symm
    have hTop : Spec.map (e a).inv ≫ (t ≫ (i ∣_ a.val)) = G.natTrans.app a := by
      apply (cancel_mono a.val.ι).mp
      rw [Category.assoc, show (t ≫ (i ∣_ a.val)) ≫ a.val.ι =
        cover.f a ≫ (D.relativeSpecToBase ≫ i) from h2.w,
        ← Category.assoc, hp, Category.assoc, hm]
      exact G.ι_toBase a
    have h1 := G.isPullback_natTrans_ι_toBase a
    rw [← hTop, ← hm] at h1
    exact h1.of_right hp h2
  have : IsIso m := by
    apply MorphismProperty.of_zeroHypercover_target (P := MorphismProperty.isomorphisms Scheme) cover
    intro a
    change IsIso (pullback.snd m (cover.f a))
    rw [← (chartSquare a).flip.isoPullback_inv_snd]
    infer_instance
  exact ⟨asIso m, hm, fun a => (chartSquare a).w⟩


/-- The comparison between the glued associated-graded scheme for `i` and the relative
spectrum of the pulled-back Rees algebra exists with its affine chart squares: on the
chart over an affine open `a`, the chart ring isomorphism sends the homogeneous class of
`x` to the pulled-back Rees monomial section for the coborder inclusion applied to `x`. -/
private theorem normalConeAmbientCompareChart {U P : Scheme.{u}} (i : U ⟶ P)
    [IsClosedImmersion i] :
    let j := i.liftCoborder
    let c := i.coborderRange.ι
    let B := (GradedQuasicoherentAlgebra.pullback j).obj j.ker.reesAlgebra
    let D := (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B).obj
    let G := Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)
    ∃ m : G.glued ≅ D.relativeSpec, m.hom ≫ D.relativeSpecToBase ≫ i = G.toBase ∧
      ∀ a : P.AffineZariskiSite,
        ∃ e : CommRingCat.of (i.ker.ideal ⟨a.val, a.property⟩).AssociatedGraded ≅
            CommRingCat.of Γ(D.X, j ⁻¹ᵁ (c ⁻¹ᵁ a.val)),
          Spec.map e.inv ≫
              D.relativeSpecCover.f ⟨j ⁻¹ᵁ (c ⁻¹ᵁ a.val), (a.property.preimage c).preimage j⟩ =
              G.cover.f a ≫ m.hom ∧
            ∀ (n : ℕ) (x : ↥(i.ker.ideal ⟨a.val, a.property⟩ ^ n))
              (p : reesAlgebra (j.ker.ideal ⟨c ⁻¹ᵁ a.val, a.property.preimage c⟩)),
              (p : Γ(i.coborderRange, c ⁻¹ᵁ a.val)[X]) =
                  monomial n (c.app a.val (x : Γ(P, a.val))) →
                e.hom (Ideal.AssociatedGraded.mk _ n x) =
                  GradedQuasicoherentAlgebra.gradedSectionsEquiv B (j ⁻¹ᵁ (c ⁻¹ᵁ a.val))
                    ((a.property.preimage c).preimage j)
                    (GradedQuasicoherentAlgebra.pullbackGradedSections j j.ker.reesAlgebra
                      (le_refl (j ⁻¹ᵁ (c ⁻¹ᵁ a.val)))
                      ((j.ker.reesAlgebraSectionsEquiv (a.property.preimage c)).symm p)) := by
  dsimp only
  let j := i.liftCoborder
  let c := i.coborderRange.ι
  have hc : IsIso c := by
    change IsIso i.coborderRange.ι
    have htop : i.coborderRange = ⊤ := by
      apply TopologicalSpace.Opens.ext
      exact (i.isClosedEmbedding.isClosed_range).coborder_eq
    rw [htop, ← Scheme.topIso_hom]
    infer_instance
  let B := (GradedQuasicoherentAlgebra.pullback j).obj j.ker.reesAlgebra
  let D := (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B).obj
  let CompareChart (k : U ⟶ P) : Prop :=
    let Gk := Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered k.ker)
    ∃ m : Gk.glued ≅ D.relativeSpec, m.hom ≫ D.relativeSpecToBase ≫ k = Gk.toBase ∧
      ∀ a : P.AffineZariskiSite,
        ∃ e : CommRingCat.of (k.ker.ideal ⟨a.val, a.property⟩).AssociatedGraded ≅
            CommRingCat.of Γ(D.X, j ⁻¹ᵁ (c ⁻¹ᵁ a.val)),
          Spec.map e.inv ≫
              D.relativeSpecCover.f ⟨j ⁻¹ᵁ (c ⁻¹ᵁ a.val), (a.property.preimage c).preimage j⟩ =
              Gk.cover.f a ≫ m.hom ∧
            ∀ (n : ℕ) (x : ↥(k.ker.ideal ⟨a.val, a.property⟩ ^ n))
              (p : reesAlgebra (j.ker.ideal ⟨c ⁻¹ᵁ a.val, a.property.preimage c⟩)),
              (p : Γ(i.coborderRange, c ⁻¹ᵁ a.val)[X]) =
                  monomial n (c.app a.val (x : Γ(P, a.val))) →
                e.hom (Ideal.AssociatedGraded.mk _ n x) =
                  GradedQuasicoherentAlgebra.gradedSectionsEquiv B (j ⁻¹ᵁ (c ⁻¹ᵁ a.val))
                    ((a.property.preimage c).preimage j)
                    (GradedQuasicoherentAlgebra.pullbackGradedSections j j.ker.reesAlgebra
                      (le_refl (j ⁻¹ᵁ (c ⁻¹ᵁ a.val)))
                      ((j.ker.reesAlgebraSectionsEquiv (a.property.preimage c)).symm p))
  obtain ⟨m, hm, hchart⟩ := gluedAssociatedGraded_to_pulledBackReesAlongIso j c
  have h : CompareChart i := (congrArg CompareChart i.liftCoborder_ι).mp
    ⟨m, hm, fun a => ⟨gluedChartIso j c a, hchart a,
      fun n x p hp => gluedChartIso_mk j c a n x p hp⟩⟩
  exact h

/-- Over the source of a closed immersion, the native normal cone agrees with the
pullback of the scheme obtained by gluing the associated graded affine charts. -/
@[blueprint "normal_cone_over_ambient_gluing"]
theorem normalConeOverIsoAmbientGluing {U P : Scheme.{u}} (i : U ⟶ P)
    [IsClosedImmersion i] :
    let G := Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)
    Nonempty ((Over.mk i.normalConeToBase : Over U) ≅ Over.mk (pullback.snd G.toBase i)) := by
  dsimp only
  let G := Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)
  let j := i.liftCoborder
  let c := i.coborderRange.ι
  have hc : IsIso c := by
    change IsIso i.coborderRange.ι
    have htop : i.coborderRange = ⊤ := by
      apply TopologicalSpace.Opens.ext
      exact (i.isClosedEmbedding.isClosed_range).coborder_eq
    rw [htop, ← Scheme.topIso_hom]
    infer_instance
  let B := (GradedQuasicoherentAlgebra.pullback j).obj j.ker.reesAlgebra
  let D := (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B).obj
  obtain ⟨e, he, -⟩ := normalConeAmbientCompareChart i
  have he : e.hom ≫ D.relativeSpecToBase ≫ i = G.toBase := he
  have hf : IsIso (pullback.fst G.toBase i) := by
    rw [← he, ← Category.assoc]
    apply pullback_snd_iso_of_left_factors_mono
  let se := asIso (pullback.fst G.toBase i) ≪≫ e
  have hSe : se.hom ≫ D.relativeSpecToBase = pullback.snd G.toBase i := by
    apply (cancel_mono i).mp
    change ((pullback.fst G.toBase i ≫ e.hom) ≫ D.relativeSpecToBase) ≫ i = _
    rw [Category.assoc, Category.assoc, he, pullback.condition]
  have eOver : (Over.mk (pullback.snd G.toBase i) : Over U) ≅ Over.mk D.relativeSpecToBase :=
    Over.isoMk se hSe
  let F (A : GradedQuasicoherentAlgebra U) : Over U :=
    Over.mk (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj A).obj.relativeSpecToBase
  have hNative : (Over.mk i.normalConeToBase : Over U) = F i.normalConeAlgebra :=
    congrArg (fun m : i.normalCone ⟶ U => (Over.mk m : Over U))
      i.normalConeToBase_eq_relativeSpecToBase
  have hF : F i.normalConeAlgebra = F B := congrArg F i.normalConeAlgebra_def
  exact ⟨eqToIso (hNative.trans hF) ≪≫ eOver.symm⟩

/-- The native normal cone of `i`, as an object over `U`, is the relative spectrum of
the pulled-back Rees algebra along the coborder closed immersion of `i`. -/
theorem normalConeOverEqAmbientRelSpec {U P : Scheme.{u}} (i : U ⟶ P)
    [IsClosedImmersion i] :
    let B := (GradedQuasicoherentAlgebra.pullback i.liftCoborder).obj
      i.liftCoborder.ker.reesAlgebra
    let D := (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B).obj
    (Over.mk i.normalConeToBase : Over U) = Over.mk D.relativeSpecToBase := by
  dsimp only
  let B := (GradedQuasicoherentAlgebra.pullback i.liftCoborder).obj
    i.liftCoborder.ker.reesAlgebra
  let F (A : GradedQuasicoherentAlgebra U) : Over U :=
    Over.mk (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj A).obj.relativeSpecToBase
  have hNative : (Over.mk i.normalConeToBase : Over U) = F i.normalConeAlgebra :=
    congrArg (fun m : i.normalCone ⟶ U => (Over.mk m : Over U))
      i.normalConeToBase_eq_relativeSpecToBase
  have hF : F i.normalConeAlgebra = F B := congrArg F i.normalConeAlgebra_def
  exact hNative.trans hF

set_option backward.isDefEq.respectTransparency false in
/-- The comparison of `normalConeAmbientCompareChart` is unique: the chart ring isomorphisms are
fixed on homogeneous classes, so the chart squares fix the comparison on a cover of the glued
scheme. -/
private theorem normalConeAmbientCompareChart_existsUnique {U P : Scheme.{u}} (i : U ⟶ P)
    [IsClosedImmersion i] :
    let j := i.liftCoborder
    let c := i.coborderRange.ι
    let B := (GradedQuasicoherentAlgebra.pullback j).obj j.ker.reesAlgebra
    let D := (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B).obj
    let G := Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)
    ∃! m : G.glued ≅ D.relativeSpec, m.hom ≫ D.relativeSpecToBase ≫ i = G.toBase ∧
      ∀ a : P.AffineZariskiSite,
        ∃ e : CommRingCat.of (i.ker.ideal ⟨a.val, a.property⟩).AssociatedGraded ≅
            CommRingCat.of Γ(D.X, j ⁻¹ᵁ (c ⁻¹ᵁ a.val)),
          Spec.map e.inv ≫
              D.relativeSpecCover.f ⟨j ⁻¹ᵁ (c ⁻¹ᵁ a.val), (a.property.preimage c).preimage j⟩ =
              G.cover.f a ≫ m.hom ∧
            ∀ (n : ℕ) (x : ↥(i.ker.ideal ⟨a.val, a.property⟩ ^ n))
              (p : reesAlgebra (j.ker.ideal ⟨c ⁻¹ᵁ a.val, a.property.preimage c⟩)),
              (p : Γ(i.coborderRange, c ⁻¹ᵁ a.val)[X]) =
                  monomial n (c.app a.val (x : Γ(P, a.val))) →
                e.hom (Ideal.AssociatedGraded.mk _ n x) =
                  GradedQuasicoherentAlgebra.gradedSectionsEquiv B (j ⁻¹ᵁ (c ⁻¹ᵁ a.val))
                    ((a.property.preimage c).preimage j)
                    (GradedQuasicoherentAlgebra.pullbackGradedSections j j.ker.reesAlgebra
                      (le_refl (j ⁻¹ᵁ (c ⁻¹ᵁ a.val)))
                      ((j.ker.reesAlgebraSectionsEquiv (a.property.preimage c)).symm p)) := by
  dsimp only
  obtain ⟨m, hm, hchart⟩ := normalConeAmbientCompareChart i
  refine ⟨m, ⟨hm, hchart⟩, fun m' hm' => Iso.ext (colimit.hom_ext fun a => ?_)⟩
  obtain ⟨e, he, hmk⟩ := hchart a
  obtain ⟨e', he', hmk'⟩ := hm'.2 a
  have hc : IsIso i.coborderRange.ι := by
    have htop : i.coborderRange = ⊤ := by
      apply TopologicalSpace.Opens.ext
      exact (i.isClosedEmbedding.isClosed_range).coborder_eq
    rw [htop, ← Scheme.topIso_hom]
    infer_instance
  have hee : e' = e := by
    apply Iso.ext
    apply CommRingCat.hom_ext
    apply Ideal.AssociatedGraded.ringHom_ext
    intro n x
    have hle : (i.ker.ideal ⟨a.val, a.property⟩).map (i.coborderRange.ι.app a.val).hom ≤
        i.liftCoborder.ker.ideal
          ⟨i.coborderRange.ι ⁻¹ᵁ a.val, a.property.preimage i.coborderRange.ι⟩ := by
      have h := (ker_ideal_compIso i.liftCoborder i.coborderRange.ι ⟨a.val, a.property⟩).le
      rw [i.liftCoborder_ι] at h
      exact Ideal.map_le_iff_le_comap.mpr h
    have hmem : i.coborderRange.ι.app a.val x.1 ∈ (i.liftCoborder.ker.ideal
        ⟨i.coborderRange.ι ⁻¹ᵁ a.val, a.property.preimage i.coborderRange.ι⟩) ^ n := by
      apply Ideal.pow_right_mono hle n
      rw [← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ x.2
    let p : reesAlgebra (i.liftCoborder.ker.ideal
        ⟨i.coborderRange.ι ⁻¹ᵁ a.val, a.property.preimage i.coborderRange.ι⟩) :=
      ⟨monomial n (i.coborderRange.ι.app a.val x.1), reesAlgebra.monomial_mem.mpr hmem⟩
    exact (hmk' n x p rfl).trans (hmk n x p rfl).symm
  subst hee
  change (Scheme.AffineZariskiSite.relativeGluingData
      (gradedStructureMap_coequifibered i.ker)).cover.f a ≫ m'.hom =
    (Scheme.AffineZariskiSite.relativeGluingData
      (gradedStructureMap_coequifibered i.ker)).cover.f a ≫ m.hom
  exact he'.symm.trans he

/-- The canonical comparison from the normal cone of a closed immersion `i` to the
scheme obtained by gluing the spectra of the associated graded rings of `i.ker` over
affine opens of the ambient scheme. It is the unique glued comparison with the chart maps of
`normalConeAmbientCompareChart_existsUnique`, transported
along the identification of the normal cone with the relative spectrum of the
pulled-back Rees algebra; its chart specification is
`normalConeAmbientComparison_spec`. -/
noncomputable def normalConeAmbientComparison {U P : Scheme.{u}} (i : U ⟶ P)
    [IsClosedImmersion i] :
    ((Over.mk i.normalConeToBase)).left ⟶
      (Scheme.AffineZariskiSite.relativeGluingData
        (gradedStructureMap_coequifibered i.ker)).glued :=
  (eqToIso (normalConeOverEqAmbientRelSpec i)).hom.left ≫
    (Classical.choose (normalConeAmbientCompareChart_existsUnique i).exists).inv

/-- Specification of the canonical comparison `normalConeAmbientComparison i`:
composing it with the chosen isomorphism `m` from the glued associated-graded scheme
to the relative spectrum of the pulled-back Rees algebra gives the canonical
identification of the normal cone with that relative spectrum; on every affine chart
`a` of the ambient scheme, `m` is the spectrum map of a ring isomorphism `e` from the
associated graded ring to the sections of the pulled-back Rees algebra over
`j ⁻¹ᵁ (c ⁻¹ᵁ a)`, and `e` sends the homogeneous class of `x` to the pulled-back Rees
monomial section for the coborder inclusion applied to `x`. -/
theorem normalConeAmbientComparison_spec {U P : Scheme.{u}} (i : U ⟶ P)
    [IsClosedImmersion i] :
    let j := i.liftCoborder
    let c := i.coborderRange.ι
    let B := (GradedQuasicoherentAlgebra.pullback j).obj j.ker.reesAlgebra
    let D := (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B).obj
    let G := Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)
    ∃ m : G.glued ≅ D.relativeSpec,
      normalConeAmbientComparison i ≫ m.hom =
          (eqToIso (normalConeOverEqAmbientRelSpec i)).hom.left ∧
        m.hom ≫ D.relativeSpecToBase ≫ i = G.toBase ∧
        ∀ a : P.AffineZariskiSite,
          ∃ e : CommRingCat.of (i.ker.ideal ⟨a.val, a.property⟩).AssociatedGraded ≅
              CommRingCat.of Γ(D.X, j ⁻¹ᵁ (c ⁻¹ᵁ a.val)),
            Spec.map e.inv ≫
                D.relativeSpecCover.f ⟨j ⁻¹ᵁ (c ⁻¹ᵁ a.val), (a.property.preimage c).preimage j⟩ =
                G.cover.f a ≫ m.hom ∧
              ∀ (n : ℕ) (x : ↥(i.ker.ideal ⟨a.val, a.property⟩ ^ n))
                (p : reesAlgebra (j.ker.ideal ⟨c ⁻¹ᵁ a.val, a.property.preimage c⟩)),
                (p : Γ(i.coborderRange, c ⁻¹ᵁ a.val)[X]) =
                    monomial n (c.app a.val (x : Γ(P, a.val))) →
                  e.hom (Ideal.AssociatedGraded.mk _ n x) =
                    GradedQuasicoherentAlgebra.gradedSectionsEquiv B (j ⁻¹ᵁ (c ⁻¹ᵁ a.val))
                      ((a.property.preimage c).preimage j)
                      (GradedQuasicoherentAlgebra.pullbackGradedSections j j.ker.reesAlgebra
                        (le_refl (j ⁻¹ᵁ (c ⁻¹ᵁ a.val)))
                        ((j.ker.reesAlgebraSectionsEquiv (a.property.preimage c)).symm p)) := by
  dsimp only
  refine ⟨Classical.choose (normalConeAmbientCompareChart_existsUnique i).exists, ?_,
    (Classical.choose_spec (normalConeAmbientCompareChart_existsUnique i).exists).1,
    (Classical.choose_spec (normalConeAmbientCompareChart_existsUnique i).exists).2⟩
  show ((eqToIso (normalConeOverEqAmbientRelSpec i)).hom.left ≫
      (Classical.choose (normalConeAmbientCompareChart_existsUnique i).exists).inv) ≫
    (Classical.choose (normalConeAmbientCompareChart_existsUnique i).exists).hom = _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end HodgeAtoms
