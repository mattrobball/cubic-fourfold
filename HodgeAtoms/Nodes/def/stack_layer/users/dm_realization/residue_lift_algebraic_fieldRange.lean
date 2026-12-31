module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.FieldTheory.IntermediateField.Algebraic
import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.SpecializationLift
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Fiber
import StacksFrontier.AlgebraicGeometry.Spaces.Chow.KeyFormula.EtaleResidueFieldComparison

public section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- Compatibility: composing a factored residue-field point with `f` gives the factored
point at `f x` for the composite residue-field map. -/
private theorem specMap_comp_fromSpecResidueField_comp
    {X Y : Scheme.{u}} {K : Type u} [Field K] (f : X ⟶ Y) {x : X}
    (σ : X.residueField x ⟶ CommRingCat.of K) :
    (Spec.map σ ≫ X.fromSpecResidueField x) ≫ f =
      Spec.map (f.residueFieldMap x ≫ σ) ≫ Y.fromSpecResidueField (f x) := by
  rw [Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
    ← Category.assoc, ← Spec.map_comp]

/-- Cancellation: two factored residue-field points at the same point with the same
composite scheme morphism have the same residue-field homomorphism. -/
private theorem eq_of_specMap_comp_fromSpecResidueField_eq
    {X : Scheme.{u}} {K : Type u} [Field K] {x : X}
    {σ τ : X.residueField x ⟶ CommRingCat.of K}
    (h : Spec.map σ ≫ X.fromSpecResidueField x = Spec.map τ ≫ X.fromSpecResidueField x) :
    σ = τ :=
  Spec.map_inj.mp ((cancel_mono _).mp h)

/-- If a point of the spectrum of a field maps to a scheme `R` and then by `p, q` to the two
residue-field lifts of `x` through field embeddings `b₁, b₂`, with `q` étale, then every
value of `b₁` is algebraic over the image subfield of `b₂`. -/
@[blueprint "def.stack_layer.users.dm_realization.residue_lift_algebraic_fieldRange"]
theorem residue_lift_algebraic_fieldRange {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω]
    {U R : Scheme.{u}} {x : U} [Algebra k ↥(U.residueField x)]
    (b₁ b₂ : ↥(U.residueField x) →ₐ[k] Ω)
    (p q : R ⟶ U) [Etale q] (r : Spec (CommRingCat.of Ω) ⟶ R)
    (hp : r ≫ p = Spec.map (CommRingCat.ofHom b₁.toRingHom) ≫ U.fromSpecResidueField x)
    (hq : r ≫ q = Spec.map (CommRingCat.ofHom b₂.toRingHom) ≫ U.fromSpecResidueField x) :
    ∀ z : ↥(U.residueField x), IsAlgebraic ↥(b₂.fieldRange) (b₁ z) := by
  intro z
  set y := r (IsLocalRing.closedPoint Ω) with hy_def
  have hpy : p y = x := by
    have h : (r ≫ p) (IsLocalRing.closedPoint Ω) = x := by
      rw [hp]
      exact Scheme.fromSpecResidueField_apply x _
    exact h
  have hqy : q y = x := by
    have h : (r ≫ q) (IsLocalRing.closedPoint Ω) = x := by
      rw [hq]
      exact Scheme.fromSpecResidueField_apply x _
    exact h
  obtain ⟨α, hα⟩ := Stacks.AlgebraicGeometry.Scheme.exists_eq_SpecMap_comp_fromSpecResidueField
    (T := R) (x := y) r hy_def.symm
  have hcomp_p : Spec.map (p.residueFieldMap y ≫ α) ≫ U.fromSpecResidueField (p y) = r ≫ p := by
    rw [hα]
    exact (specMap_comp_fromSpecResidueField_comp p α).symm
  have htrans_p : Spec.map (CommRingCat.ofHom b₁.toRingHom) ≫ U.fromSpecResidueField x
      = Spec.map ((U.residueFieldCongr hpy).hom ≫ CommRingCat.ofHom b₁.toRingHom)
        ≫ U.fromSpecResidueField (p y) := by
    rw [← U.residueFieldCongr_fromSpecResidueField hpy, ← Category.assoc, ← Spec.map_comp]
    rfl
  have hαp : p.residueFieldMap y ≫ α
      = (U.residueFieldCongr hpy).hom ≫ CommRingCat.ofHom b₁.toRingHom :=
    eq_of_specMap_comp_fromSpecResidueField_eq (hcomp_p.trans (hp.trans htrans_p))
  have hcomp_q : Spec.map (q.residueFieldMap y ≫ α) ≫ U.fromSpecResidueField (q y) = r ≫ q := by
    rw [hα]
    exact (specMap_comp_fromSpecResidueField_comp q α).symm
  have htrans_q : Spec.map (CommRingCat.ofHom b₂.toRingHom) ≫ U.fromSpecResidueField x
      = Spec.map ((U.residueFieldCongr hqy).hom ≫ CommRingCat.ofHom b₂.toRingHom)
        ≫ U.fromSpecResidueField (q y) := by
    rw [← U.residueFieldCongr_fromSpecResidueField hqy, ← Category.assoc, ← Spec.map_comp]
    rfl
  have hαq : q.residueFieldMap y ≫ α
      = (U.residueFieldCongr hqy).hom ≫ CommRingCat.ofHom b₂.toRingHom :=
    eq_of_specMap_comp_fromSpecResidueField_eq (hcomp_q.trans (hq.trans htrans_q))
  have hαp_apply : ∀ w : ↥(U.residueField (p y)),
      α ((p.residueFieldMap y) w) = b₁ (((U.residueFieldCongr hpy).hom) w) := by
    intro w
    have h : ((p.residueFieldMap y ≫ α) w)
        = (((U.residueFieldCongr hpy).hom ≫ CommRingCat.ofHom b₁.toRingHom) w) := by
      rw [hαp]
    exact h
  have hαq_apply : ∀ w : ↥(U.residueField (q y)),
      α ((q.residueFieldMap y) w) = b₂ (((U.residueFieldCongr hqy).hom) w) := by
    intro w
    have h : ((q.residueFieldMap y ≫ α) w)
        = (((U.residueFieldCongr hqy).hom ≫ CommRingCat.ofHom b₂.toRingHom) w) := by
      rw [hαq]
    exact h
  set t : ↥(R.residueField y) :=
    (p.residueFieldMap y) (((U.residueFieldCongr hpy).inv) z) with ht_def
  have htα : α.hom t = b₁ z := by
    have h := hαp_apply (((U.residueFieldCongr hpy).inv) z)
    have hzz : ((U.residueFieldCongr hpy).hom) (((U.residueFieldCongr hpy).inv) z) = z :=
      CategoryTheory.Iso.inv_hom_id_apply _ z
    rw [hzz] at h
    exact h
  letI : Algebra ↥(U.residueField (q y)) ↥(R.residueField y) :=
    (q.residueFieldMap y).hom.toAlgebra
  letI : Module.Finite ↥(U.residueField (q y)) ↥(R.residueField y) :=
    Stacks.AlgebraicGeometry.residueField_finite_of_locallyQuasiFinite q y
  have ht_alg : IsAlgebraic ↥(U.residueField (q y)) t :=
    IsAlgebraic.of_finite ↥(U.residueField (q y)) t
  obtain ⟨P, hP0, hP⟩ := ht_alg
  let ψ : ↥(U.residueField (q y)) →+* ↥(b₂.fieldRange) :=
    { toFun := fun c => ⟨b₂ ((U.residueFieldCongr hqy).hom.hom c),
        AlgHom.mem_fieldRange.mpr ⟨_, rfl⟩⟩
      map_one' := by apply Subtype.ext; simp
      map_mul' := fun a b => by apply Subtype.ext; simp [map_mul]
      map_zero' := by apply Subtype.ext; simp
      map_add' := fun a b => by apply Subtype.ext; simp [map_add] }
  have hψ_apply : ∀ c : ↥(U.residueField (q y)),
      ((ψ c : ↥(b₂.fieldRange)) : Ω) = b₂ ((U.residueFieldCongr hqy).hom.hom c) :=
    fun c => rfl
  have hψinj : Function.Injective ψ := by
    intro a b hab
    have hval := congrArg (fun w : ↥(b₂.fieldRange) => (w : Ω)) hab
    simp only [hψ_apply] at hval
    have h1 := b₂.toRingHom.injective hval
    have h2 := congrArg ((U.residueFieldCongr hqy).inv.hom) h1
    have ha : ((U.residueFieldCongr hqy).inv.hom) (((U.residueFieldCongr hqy).hom.hom) a) = a :=
      CategoryTheory.Iso.hom_inv_id_apply _ a
    have hb : ((U.residueFieldCongr hqy).inv.hom) (((U.residueFieldCongr hqy).hom.hom) b) = b :=
      CategoryTheory.Iso.hom_inv_id_apply _ b
    rw [ha, hb] at h2
    exact h2
  refine ⟨P.map ψ, (Polynomial.map_ne_zero_iff hψinj).mpr hP0, ?_⟩
  have hcond : (algebraMap ↥(b₂.fieldRange) Ω).comp ψ
      = α.hom.comp (algebraMap ↥(U.residueField (q y)) ↥(R.residueField y)) := by
    ext c
    simp only [RingHom.comp_apply, IntermediateField.algebraMap_apply, hψ_apply]
    rw [show algebraMap ↥(U.residueField (q y)) ↥(R.residueField y) c
        = (q.residueFieldMap y).hom c from rfl]
    exact (hαq_apply c).symm
  have h := Polynomial.map_aeval_eq_aeval_map (φ := ψ) (ψ := α.hom) hcond P t
  rw [hP, map_zero, htα] at h
  exact h.symm

end HodgeAtoms
