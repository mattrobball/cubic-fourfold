module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.zero_ideal
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import StacksFrontier.AlgebraicGeometry.Spaces.ThickeningAffineOverAffineBase.QuotientPushout
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.ImmersionBounded

public section
open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- Coordinates on an étale neighbourhood of the zero section pull the
extended ideal plus the variables back to the ideal of the new centre. -/
theorem regularSpecialization_zeroRing {T Y A W : Scheme.{0}} [IsAffine Y] [IsAffine A]
    (i : T ⟶ Y) [IsClosedImmersion i] {σ : Type}
    (f : A ⟶ 𝔸(σ; Y)) [Etale f] (k : W ⟶ A) (r : W ⟶ T)
    (sq : IsPullback k r f (AffineSpace.homOfVector i (fun _ : σ => 0))) :
    let M := MvPolynomial σ Γ(Y, ⊤)
    ∃ ψ : M →+* Γ(A, ⊤), Smooth (Spec.map (CommRingCat.ofHom ψ)) ∧
      ψ.comp C = (f ≫ 𝔸(σ; Y) ↘ Y).appTop.hom ∧
      ((RingHom.ker i.appTop.hom).map C ⊔ Ideal.span (Set.range (X : σ → M))).map ψ =
        RingHom.ker k.appTop.hom := by
  intro M
  let e := AffineSpace.isoOfIsAffine σ Y
  let π := 𝔸(σ; Y) ↘ Y
  let o := AffineSpace.homOfVector i (fun _ : σ => 0)
  let θ := (Scheme.ΓSpecIso (.of M)).inv ≫ e.hom.appTop
  have : IsIso e.hom.appTop := Stacks.AlgebraicGeometry.isIso_appTop _
  have : IsIso θ := by unfold θ; infer_instance
  refine ⟨f.appTop.hom.comp θ.hom, ?_, ?_, ?_⟩
  · have hf : Spec.map f.appTop = A.isoSpec.inv ≫ f ≫ (𝔸(σ; Y)).isoSpec.hom := by
      rw [← Scheme.isoSpec_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
    change Smooth (Spec.map (θ ≫ f.appTop))
    rw [Spec.map_comp, hf]
    infer_instance
  · have ht : θ.hom = eval₂Hom π.appTop.hom (AffineSpace.coord Y) := by
      unfold θ e
      rw [AffineSpace.isoOfIsAffine_hom_appTop, Iso.inv_hom_id_assoc]
      rfl
    rw [ht, Scheme.Hom.comp_appTop, CommRingCat.hom_comp]
    ext a
    exact congrArg f.appTop.hom (MvPolynomial.eval₂Hom_C π.appTop.hom (AffineSpace.coord Y) a)
  · have : IsAffine T := isAffine_of_isAffineHom i
    have : IsClosedImmersion (o ≫ π) := by
      rw [show o ≫ π = i from AffineSpace.homOfVector_over _ _]
      infer_instance
    have : IsClosedImmersion o := IsClosedImmersion.of_comp o π
    have hs : Function.Surjective θ.hom := ((ConcreteCategory.isIso_iff_bijective θ).mp ‹IsIso θ›).2
    have h := (regularSpecialization_zeroIdeal i σ).2
    rw [Scheme.Hom.comp_appTop, ← Category.assoc] at h
    rw [Stacks.AlgebraicGeometry.ker_appTop_of_isPullback_isClosedImmersion sq, ← h, ← Ideal.map_map]
    exact congrArg (Ideal.map f.appTop.hom) (Ideal.map_comap_of_surjective θ.hom hs (RingHom.ker o.appTop.hom))

end HodgeAtoms.Stack
