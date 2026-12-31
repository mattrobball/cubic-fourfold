module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalSections
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- For nonnegative twists, every global section on complex projective five-space is
uniquely a homogeneous polynomial viewed as a section via the fraction `r / 1`. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.ambient_twist_cohomology.projective_space_monomial_cohomology.h0_polynomial_identification"]
theorem projectiveSpaceH0PolynomialIdentification (k : ℤ) (hk : 0 ≤ k) :
    let A := MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    Function.Bijective (Proj.toTwistingSheaf A (Int.toNat_of_nonneg hk) ⊤) := by
  intro A
  let X : Fin 6 → MvPolynomial (Fin 6) ℂ := MvPolynomial.X
  have hX (i : Fin 6) : X i ∈ A 1 :=
    (MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_X ℂ i)
  have hx (i : Fin 6) : X i ≠ 0 := MvPolynomial.X_ne_zero i
  let F := Proj.twistingSheaf A k
  let t := Proj.toTwistingSheaf A (Int.toNat_of_nonneg hk) ⊤
  change Function.Bijective t
  refine ⟨(injective_iff_map_eq_zero t).mpr fun r hr => ?_, fun s => ?_⟩
  · have h := congrArg (F.presheaf.map
      (homOfLE (le_top (a := Proj.basicOpen A (X 0)))).op) hr
    dsimp only [t, F] at h
    rw [Proj.res_toTwistingSheaf, map_zero, Proj.toTwistingSheaf_eq_const,
      Proj.twistingSheaf.const_eq_zero_iff
        (HomogeneousIdeal.mem_irrelevant_of_mem A one_pos (hX 0))] at h
    obtain ⟨N, hN⟩ := h
    exact Subtype.ext ((mul_eq_zero.mp hN).resolve_left (pow_ne_zero _ (hx 0)))
  ·
    let B := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin 6 → ℂ)
    let bSym := Pi.basisFun ℂ (Fin 6)
    let e := SymmetricAlgebra.equivMvPolynomial bSym
    let f : B →+*ᵍ A := ⟨e.toRingEquiv.toRingHom, fun h =>
      (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff ℂ (Fin 6 → ℂ) bSym _ _).2 h⟩
    let g : A →+*ᵍ B := ⟨e.symm.toRingEquiv.toRingHom, fun h =>
      (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff ℂ (Fin 6 → ℂ) bSym _ _).1
        (by simpa [e, ← MvPolynomial.mem_homogeneousSubmodule] using h)⟩
    let hfg : Function.RightInverse g f := e.apply_symm_apply
    let hgf : Function.LeftInverse g f := e.symm_apply_apply
    let hf := HomogeneousIdeal.irrelevant_le_map_of_surjective f hfg.surjective
    let hg := HomogeneousIdeal.irrelevant_le_map_of_surjective g hgf.surjective
    let eProj : Proj A ≅ Proj B :=
      { hom := Proj.map f hf
        inv := Proj.map g hg
        hom_inv_id := by
          rw [← Proj.map_comp]
          convert Proj.map_id (𝒜 := A)
          exact GradedRingHom.ext hfg
        inv_hom_id := by
          rw [← Proj.map_comp]
          convert Proj.map_id (𝒜 := B)
          exact GradedRingHom.ext hgf }
    have hmap : Function.Bijective ((Proj.twistingSheafMap f hf k).app ⊤) := by
      letI : IsIso eProj.hom := ⟨eProj.inv, eProj.hom_inv_id, eProj.inv_hom_id⟩
      haveI : IsIso (Proj.map f hf) := by
        rw [show Proj.map f hf = eProj.hom by dsimp [eProj, Proj.mapIso]]
        exact inferInstance
      have hIso : IsIso (Proj.twistingSheafMap f hf k) := by
        let adj := Scheme.Modules.pullbackPushforwardAdjunction (Proj.map f hf)
        have hUnit : IsIso (adj.unit.app (Proj.twistingSheaf B k)) := by
          let p := Proj.map f hf
          let i : Scheme.Modules.pullback p ⋙ Scheme.Modules.pushforward p ≅ 𝟭 (Proj B).Modules :=
            (Functor.isoWhiskerRight (Scheme.Hom.pullbackIsoPushforwardInv p)
              (Scheme.Modules.pushforward p)) ≪≫
              ((Scheme.Modules.pushforwardId (Proj B)).symm ≪≫
                (Scheme.Modules.pushforwardCongr (IsIso.inv_hom_id p)).symm ≪≫
                (Scheme.Modules.pushforwardComp (inv p) p).symm).symm
          letI : IsIso adj.unit := CategoryTheory.Adjunction.isIso_unit_of_iso adj i
          infer_instance
        letI : IsIso (adj.unit.app (Proj.twistingSheaf B k)) := hUnit
        rw [← Proj.unit_app_comp_pushforward_map_pullbackTwistingSheafMap f hf k]
        infer_instance
      letI : IsIso (Proj.twistingSheafMap f hf k) := hIso
      have hApp : IsIso ((Proj.twistingSheafMap f hf k).app ⊤) := by infer_instance
      exact ConcreteCategory.isIso_iff_bijective _ |>.mp hApp
    have hnatural (q : B k.toNat) :
        (Proj.twistingSheafMap f hf k).app ⊤
            (Proj.toTwistingSheaf B (Int.toNat_of_nonneg hk) ⊤ q) =
          Proj.toTwistingSheaf A (Int.toNat_of_nonneg hk) ⊤
            ⟨f q, Graded.map_mem f q.property⟩ := by
      exact Proj.twistingSheafMap_app_toTwistingSheaf f hf ⊤ (Int.toNat_of_nonneg hk) q
    have hSymTransport (j : ℕ) {n : ℤ} (h : (j : ℤ) = n) :
        Function.Bijective (Proj.toTwistingSheaf B h ⊤) := by
      cases h
      exact TauCeti.SymmetricAlgebra.bijective_toTwistingSheaf_top j bSym
    let qToP : B k.toNat → A k.toNat := fun q => ⟨f q, Graded.map_mem f q.property⟩
    let pToQ : A k.toNat → B k.toNat := fun r => ⟨g r, Graded.map_mem g r.property⟩
    have hdegree : Function.Bijective qToP := by
      constructor
      · intro q q' h
        apply Subtype.ext
        exact e.toRingEquiv.injective (congrArg Subtype.val h)
      · intro r
        refine ⟨pToQ r, ?_⟩
        apply Subtype.ext
        exact e.apply_symm_apply (r : MvPolynomial (Fin 6) ℂ)
    have hginv : Function.Bijective pToQ := by
      constructor
      · intro r r' h
        apply Subtype.ext
        exact e.symm.toRingEquiv.injective (congrArg Subtype.val h)
      · intro q
        refine ⟨qToP q, ?_⟩
        apply Subtype.ext
        exact e.symm_apply_apply (q : SymmetricAlgebra ℂ (Fin 6 → ℂ))
    have hSymK : Function.Bijective
        (Proj.toTwistingSheaf B (Int.toNat_of_nonneg hk) ⊤) :=
      hSymTransport k.toNat (Int.toNat_of_nonneg hk)
    have htotal : Function.Bijective
        (((Proj.twistingSheafMap f hf k).app ⊤ ∘
            Proj.toTwistingSheaf B (Int.toNat_of_nonneg hk) ⊤) ∘ pToQ) :=
      Function.Bijective.comp (Function.Bijective.comp hmap hSymK) hginv
    have heq : (fun r : A k.toNat => t r) =
        ((Proj.twistingSheafMap f hf k).app ⊤ ∘
          Proj.toTwistingSheaf B (Int.toNat_of_nonneg hk) ⊤) ∘ pToQ := by
      funext r
      have hqp : qToP (pToQ r) = r := by
        apply Subtype.ext
        exact e.apply_symm_apply (r : MvPolynomial (Fin 6) ℂ)
      exact (congrArg t hqp.symm).trans (hnatural (pToQ r)).symm
    obtain ⟨r, hr⟩ := htotal.surjective s
    refine ⟨r, ?_⟩
    exact (congrFun heq r).trans hr

end HodgeAtoms
