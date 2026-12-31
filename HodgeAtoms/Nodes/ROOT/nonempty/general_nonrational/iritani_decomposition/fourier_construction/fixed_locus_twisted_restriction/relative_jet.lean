module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.residue_jet
public import Mathlib.RingTheory.Localization.Defs

public section
open CategoryTheory AlgebraicGeometry IsLocalRing
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- A test based at a rational point and constant on the affine base
gives an algebra map over the localized base. All tests use the same
change of coefficients to the residue field. -/
theorem bigJFixed_relative_jet {K : Type} [Field K] {X : Scheme.{0}}
    (p : X ⟶ Spec (.of K)) (s : Spec (.of K) ⟶ X) (hs : s ≫ p = 𝟙 _)
    {R L : Type} [CommRing R] [CommRing L] [Algebra R L]
    (M : Submonoid R) [IsLocalization M L] (π : X ⟶ Spec (.of R)) :
    let x := s (closedPoint K)
    let B := X.presheaf.stalk x
    let k := ResidueField B
    ∀ [Algebra L B], Spec.algebraMap L B ≫ Spec.algebraMap R L = X.fromSpecStalk x ≫ π →
    ∃ (θ : K ≃+* k) (τ : TrivSqZeroExt K K ≃+* TrivSqZeroExt k k),
      (∀ a, (τ a).fst = θ a.fst ∧ (τ a).snd = θ a.snd) ∧
      ∀ v : Spec (.of (TrivSqZeroExt K K)) ⟶ X,
      Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom) ≫ v = s →
      v ≫ π = Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom K K)) ≫ s ≫ π →
      ∃ d : B →ₐ[L] TrivSqZeroExt k k, (∀ u, (d u).fst = residue B u) ∧
        Spec.map (CommRingCat.ofHom d.toRingHom) ≫ X.fromSpecStalk x =
          Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ v := by
  intro x B k alg hB
  obtain ⟨θ,τ,hε,ht,lift⟩ := bigJFixed_residue_jet p s hs
  refine ⟨θ,τ,ht,?_⟩
  intro v hv hπ
  obtain ⟨d,hd,tri⟩ := lift v hv
  let ε : B ⟶ CommRingCat.of K := Scheme.stalkClosedPointTo s
  let a := CommRingCat.ofHom (algebraMap R L)
  let b := CommRingCat.ofHom (algebraMap L B)
  let j := CommRingCat.ofHom (TrivSqZeroExt.inlHom K K)
  let t := CommRingCat.ofHom τ.toRingHom
  have eq : a ≫ b ≫ CommRingCat.ofHom d = a ≫ b ≫ ε ≫ j ≫ t := by
    apply Spec.map_injective
    change Spec.map (a ≫ b ≫ _) = Spec.map (a ≫ b ≫ ε ≫ j ≫ t)
    have ab : Spec.map b ≫ Spec.map a = X.fromSpecStalk x ≫ π := hB
    have es : Spec.map ε ≫ X.fromSpecStalk x = s := Scheme.Spec_stalkClosedPointTo_fromSpecStalk s
    simp only [Spec.map_comp, Category.assoc, ab]
    rw [← Category.assoc (Spec.map ε) (X.fromSpecStalk x),es,
      ← Category.assoc (Spec.map (CommRingCat.ofHom d)) (X.fromSpecStalk x),tri,Category.assoc,hπ]
  have hc : d.comp (algebraMap L B) = algebraMap L (TrivSqZeroExt k k) := by
    apply IsLocalization.ringHom_ext M
    apply RingHom.ext
    intro r
    let y := algebraMap L B (algebraMap R L r)
    have dy : d y = τ (TrivSqZeroExt.inl (ε.hom y)) :=
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom eq) r
    change d y = TrivSqZeroExt.inl (algebraMap L k (algebraMap R L r))
    rw [dy]
    apply TrivSqZeroExt.ext
    · exact (ht _).1.trans (hε y)
    · exact (ht _).2.trans (map_zero θ)
  exact ⟨{ d with commutes' := DFunLike.congr_fun hc },hd,tri⟩

end HodgeAtoms
