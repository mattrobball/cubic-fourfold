module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Other.AlgebraicGeometry.ComplexPoint.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class.generic_degree_regular_fiber.fiber_regularity.fiber_etale.finite_flat_case.hom_count_etale

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- Suppose the finite flat morphism `g` restricted to `V` has rank `e` at the underlying point
of the complex point `y`, and the fiber is finite. If for some field embedding `ι : κ(y) → ℂ`
the `κ(y)`-algebra homomorphisms from the coordinate ring of the residue-field fiber of the
restriction of `g` to `V` over the underlying point of `y` to `ℂ`, along `ι` and along the
structure map induced by the fiber morphism, number `e`, then the residue-field fiber morphism
is étale. -/
@[blueprint "finite_flat_case_coordRing_finite_etale_transport"]
theorem fiber_etale_of_coordRing_etale
    (A B : Over (Spec (CommRingCat.of ℂ))) (g : A ⟶ B) (y : ComplexPoint B)
    (V : B.left.Opens) (hyV : y.underlying ∈ V)
    (e : ℕ) (hfinite : IsFinite (g.left ∣_ V)) (hflat : Flat (g.left ∣_ V))
    (hrank : (g.left ∣_ V).finrank ⟨y.underlying, hyV⟩ = e) :
    let f := g.left ∣_ V
    let y' : (↑V : Scheme) := ⟨y.underlying, hyV⟩
    let h := f.fiberToSpecResidueField y'
    let κ := (↑V : Scheme).residueField y'
    let R := Γ(f.fiber y', ⊤)
    ∀ ι : κ →+* ℂ, Nat.card (@AlgHom _ R ℂ _ _ _
          ((Scheme.ΓSpecIso κ).inv ≫ h.appTop).hom.toAlgebra ι.toAlgebra) = e →
      Etale h := by
  intro f y' h κ R ι hcount
  haveI : IsFinite f := hfinite
  haveI : Flat f := hflat
  haveI hfin_h : IsFinite h := by
    show IsFinite (CategoryTheory.Limits.pullback.snd f ((↑V : Scheme).fromSpecResidueField y'))
    infer_instance
  haveI hflat_h : Flat h := by
    show Flat (CategoryTheory.Limits.pullback.snd f ((↑V : Scheme).fromSpecResidueField y'))
    infer_instance
  haveI haff : IsAffine (f.fiber y') := by
    show IsAffine (CategoryTheory.Limits.pullback f ((↑V : Scheme).fromSpecResidueField y'))
    infer_instance
  letI : Algebra κ R := ((Scheme.ΓSpecIso κ).inv ≫ h.appTop).hom.toAlgebra
  have hrank' : f.finrank y' = e := hrank
  have hne : Nonempty (Spec κ) := inferInstance
  obtain ⟨hz⟩ := hne
  have hfinrank_h : h.finrank hz = e := by
    calc
      h.finrank hz = (CategoryTheory.Limits.pullback.snd f
          ((↑V : Scheme).fromSpecResidueField y')).finrank hz := rfl
      _ = f.finrank (((↑V : Scheme).fromSpecResidueField y') hz) :=
          Scheme.Hom.finrank_pullback_snd f _ hz
      _ = f.finrank y' := by
          rw [Scheme.fromSpecResidueField_apply]
      _ = e := hrank'
  have hj : h = (f.fiber y').isoSpec.hom ≫
      Spec.map ((Scheme.ΓSpecIso κ).inv ≫ h.appTop) := by
    have natur := Scheme.isoSpec_hom_naturality h
    rw [Scheme.isoSpec_Spec_hom] at natur
    have happ : h.appTop = (Scheme.ΓSpecIso κ).hom ≫ ((Scheme.ΓSpecIso κ).inv ≫ h.appTop) := by
      simp
    rw [happ, Spec.map_comp] at natur
    rw [← Category.assoc] at natur
    exact (CategoryTheory.Mono.right_cancellation _ _ natur).symm
  have hφfin : ((Scheme.ΓSpecIso κ).inv ≫ h.appTop).hom.Finite := by
    rw [CommRingCat.hom_comp]
    apply RingHom.Finite.comp
    · exact h.finite_appTop
    · exact RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso κ).inv).surjective
  have hφflat : ((Scheme.ΓSpecIso κ).inv ≫ h.appTop).hom.Flat := by
    rw [CommRingCat.hom_comp]
    apply RingHom.Flat.comp
    · exact RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso κ).inv)
    · exact h.flat_appTop
  haveI : IsFinite (Spec.map ((Scheme.ΓSpecIso κ).inv ≫ h.appTop)) :=
    (IsFinite.SpecMap_iff ((Scheme.ΓSpecIso κ).inv ≫ h.appTop)).mpr hφfin
  haveI : Flat (Spec.map ((Scheme.ΓSpecIso κ).inv ≫ h.appTop)) :=
    (Flat.SpecMap_iff).mpr hφflat
  haveI : Module.Finite κ R := hφfin
  haveI : Module.Flat κ R := inferInstance
  have hfin1 : h.finrank hz = (Spec.map ((Scheme.ΓSpecIso κ).inv ≫ h.appTop)).finrank hz := by
    have ee := Scheme.Hom.finrank_comp_left_of_isIso (f.fiber y').isoSpec.hom
      (Spec.map ((Scheme.ΓSpecIso κ).inv ≫ h.appTop))
    rw [← hj] at ee
    exact congrFun ee hz
  have hfin2 : (Spec.map ((Scheme.ΓSpecIso κ).inv ≫ h.appTop)).finrank hz =
      Module.rankAtStalk R hz := by
    show (Spec.map (CommRingCat.ofHom (algebraMap κ R))).finrank hz = _
    exact Scheme.Hom.finrank_SpecMap_algebraMap κ R hz
  haveI hprime : hz.asIdeal.IsPrime := hz.isPrime
  have hst : Module.rankAtStalk R hz = Module.finrank κ R := by
    rw [Module.rankAtStalk_eq hz]
    exact Ideal.finrank_fiber_eq_finrank _
  have hfinR : Module.finrank κ R = e := by
    rw [← hst, ← hfin2, ← hfin1, hfinrank_h]
  letI : Algebra κ ℂ := ι.toAlgebra
  have het : RingHom.Etale (algebraMap κ R) :=
    finite_algebra_hom_count_etale κ ℂ R (hcount.trans hfinR.symm)
  have h1 : RingHom.Etale ((Scheme.ΓSpecIso κ).inv ≫ h.appTop).hom := het
  have hetmap : Etale (Spec.map ((Scheme.ΓSpecIso κ).inv ≫ h.appTop)) :=
    (AlgebraicGeometry.HasRingHomProperty.Spec_iff (P := @Etale)).mpr h1
  have hJ : Etale (f.fiber y').isoSpec.hom := inferInstance
  rw [hj]
  exact inferInstanceAs (Etale ((f.fiber y').isoSpec.hom ≫
    Spec.map ((Scheme.ΓSpecIso κ).inv ≫ h.appTop)))

end HodgeAtoms
