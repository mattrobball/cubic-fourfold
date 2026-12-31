module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.zero_ring
import StacksFrontier.AlgebraicGeometry.Spaces.ThickeningAffineOverAffineBase.QuotientPushout
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.ImmersionBounded

public section
open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- The pulled coordinates together with the original ideal generate
the centre ideal after the two étale changes. -/
theorem regularSpecialization_coordinateSpan {T U W Y A Z : Scheme.{0}}
    [IsAffine U] [IsAffine Y] [IsAffine A] (i : T ⟶ U) [IsClosedImmersion i]
    (b : Y ⟶ U) (n : W ⟶ Y) (q : W ⟶ T) (hn : IsPullback n q b i)
    {σ : Type} (f : A ⟶ 𝔸(σ; Y)) (k : Z ⟶ A) (r : Z ⟶ W)
    (sq : IsPullback k r f (AffineSpace.homOfVector n (fun _ : σ => 0)))
    (p : A ⟶ U) (hp : p = f ≫ (𝔸(σ; Y) ↘ Y) ≫ b) :
    Ideal.span (p.appTop.hom '' (RingHom.ker i.appTop.hom : Set Γ(U, ⊤)) ∪
      Set.range (fun j : σ => f.appTop (AffineSpace.coord Y j))) = RingHom.ker k.appTop.hom := by
  let M := MvPolynomial σ Γ(Y, ⊤)
  let π := 𝔸(σ; Y) ↘ Y
  let o := AffineSpace.homOfVector n (fun _ : σ => 0)
  let e := AffineSpace.isoOfIsAffine σ Y
  let θ := (Scheme.ΓSpecIso (.of M)).inv ≫ e.hom.appTop
  have : IsIso e.hom.appTop := Stacks.AlgebraicGeometry.isIso_appTop _
  have : IsIso θ := by unfold θ; infer_instance
  have : IsAffine T := isAffine_of_isAffineHom i
  have : IsClosedImmersion n := MorphismProperty.of_isPullback hn.flip inferInstance
  have : IsAffine W := isAffine_of_isAffineHom n
  have : IsClosedImmersion (o ≫ π) := by
    rw [show o ≫ π = n from AffineSpace.homOfVector_over _ _]
    infer_instance
  have : IsClosedImmersion o := IsClosedImmersion.of_comp o π
  have hs := ((ConcreteCategory.isIso_iff_bijective θ).mp ‹IsIso θ›).2
  have h := (regularSpecialization_zeroIdeal n σ).2
  rw [Scheme.Hom.comp_appTop, ← Category.assoc] at h
  let ψ := f.appTop.hom.comp θ.hom
  have ht : θ.hom = eval₂Hom π.appTop.hom (AffineSpace.coord Y) := by
    unfold θ e
    rw [AffineSpace.isoOfIsAffine_hom_appTop, Iso.inv_hom_id_assoc]
    rfl
  have hψ : ((RingHom.ker n.appTop.hom).map C ⊔ Ideal.span (Set.range (X : σ → M))).map ψ =
      RingHom.ker k.appTop.hom := by
    rw [Stacks.AlgebraicGeometry.ker_appTop_of_isPullback_isClosedImmersion sq, ← h, ← Ideal.map_map]
    exact congrArg (Ideal.map f.appTop.hom) (Ideal.map_comap_of_surjective θ.hom hs (RingHom.ker o.appTop.hom))
  have e₁ : (ψ.comp C).comp b.appTop.hom = p.appTop.hom := by
    rw [hp, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.hom_comp, CommRingCat.hom_comp]
    ext x
    simp only [ψ, RingHom.comp_apply, ht]
    exact congrArg f.appTop.hom (MvPolynomial.eval₂Hom_C π.appTop.hom (AffineSpace.coord Y) (b.appTop x))
  have e₂ : ψ '' Set.range (X : σ → M) = Set.range (fun j : σ => f.appTop (AffineSpace.coord Y j)) := by
    rw [← Set.range_comp]
    congr 1
    funext j
    simp only [Function.comp_apply, ψ, RingHom.comp_apply, ht]
    exact congrArg f.appTop.hom (MvPolynomial.eval₂Hom_X' π.appTop.hom (AffineSpace.coord Y) j)
  rw [← hψ, Ideal.map_sup, Ideal.map_map, Ideal.map_span, e₂,
    Stacks.AlgebraicGeometry.ker_appTop_of_isPullback_isClosedImmersion hn, Ideal.map_map,
    e₁, Ideal.span_union]
  rfl

end HodgeAtoms.Stack
