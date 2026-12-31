module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.bundle_coordinates
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.linear_chart
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.test_arrow

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The signed linear coordinates used in the cone equation present the
coordinate ring of the total space, compatibly with all chart sections. -/
theorem regularSpecialization_bundleTest {X : StackInGroupoids.{0}}
    (L : StackFiniteLocallyFreeModule X) (z : X.toSchPseudofunctor.CoGrothendieck)
    [IsAffine z.base] {A R : Type} [AddCommGroup A] [Module Γ(z.base, ⊤) A]
    [Module.Finite Γ(z.base, ⊤) A] [Module.Projective Γ(z.base, ⊤) A]
    [CommRing R] (k : R ≃+* Γ(z.base, ⊤))
    (l : L.carrier.val.obj (op z) ≃ₗ[Γ(z.base, ⊤)] Module.Dual Γ(z.base, ⊤) A) :
    let Y := (MorphismProperty.Over.forget _ _ z.base).obj
      ((totalSpaceScheme z.base).obj (L.pullback z))
    letI := Module.compHom A k.toRingHom
    letI := (Y.hom.appTop.hom.comp k.toRingHom).toAlgebra
    ∃ e : SymmetricAlgebra R A ≃ₐ[R] Γ(Y.left, ⊤),
      ∀ {x : X.toSchPseudofunctor.CoGrothendieck} (a : x ⟶ z)
        (φ : Over.mk a.base ⟶ Y),
        letI := (a.base.appTop.hom.comp k.toRingHom).toAlgebra
        ∀ E : L.carrier.val.obj (op x) ≃+ (A →ₗ[R] Γ(x.base, ⊤)),
          (∀ (m : L.carrier.val.obj (op z)) (r : Γ(x.base, ⊤)) b,
            E (r • (show L.carrier.val.obj (op x) from L.carrier.val.map a.op m)) b =
              r * a.base.appTop (l m b)) →
          ∀ b, -(E (bundleChartSection L a φ) b) = φ.left.appTop (e (SymmetricAlgebra.ι R A b)) := by
  intro Y
  let := Module.compHom A k.toRingHom
  let := (Y.hom.appTop.hom.comp k.toRingHom).toAlgebra
  have : IsAffineHom Y.hom := ((totalSpaceScheme z.base).obj (L.pullback z)).prop
  have : IsAffine Y.left := isAffine_of_isAffineHom Y.hom
  obtain ⟨w, hw⟩ := regularSpecialization_bundleCoordinates L z k l
  have rep (T : Scheme.{0}) [IsAffine T] (a : T ⟶ z.base) :
      letI := (a.appTop.hom.comp k.toRingHom).toAlgebra
      ∀ v : A →ₗ[R] Γ(T, ⊤), ∃! f : T ⟶ Y.left, f ≫ Y.hom = a ∧
        ∀ b, f.appTop ((-w) b) = v b := by
    let := (a.appTop.hom.comp k.toRingHom).toAlgebra
    intro v
    let π := restrictPointMap z a
    have : IsAffine (restrictPoint z a).base := inferInstanceAs (IsAffine T)
    obtain ⟨D, -, -, hD⟩ := regularSpecialization_testArrow (𝟙 L.carrier) π l l id
      (fun _ _ => rfl) k
    let m := D.symm (-v)
    let φ : Over.mk a ⟶ Y := (totalSpaceHomEquiv (L.pullback z) (Over.mk π.base)).symm
      ((Scheme.Modules.unitHomEquivTop
        ((Scheme.Modules.pullback π.base).obj (L.pullback z).obj)).symm
        (((L.pullbackIso z).hom.app (op (Over.mk π))).hom m))
    have hm : bundleChartSection L π φ = m := (bundleChartSection_eq_iff L π φ m).mpr rfl
    refine ⟨φ.left, ⟨Over.w φ, ?_⟩, ?_⟩
    · intro b
      have hh := hw π φ D hD b
      rw [hm, show D m = -v from D.apply_symm_apply _] at hh
      rw [LinearMap.neg_apply, map_neg]
      exact (congrArg Neg.neg hh.symm).trans (neg_neg (v b))
    · rintro f ⟨hf, hv⟩
      let ψ : Over.mk a ⟶ Y := Over.homMk f hf
      have he : bundleChartSection L π ψ = m := by
        apply D.injective
        rw [show D m = -v from D.apply_symm_apply _]
        ext b
        rw [hw π ψ D hD, LinearMap.neg_apply, ← hv, LinearMap.neg_apply, map_neg, neg_neg]
        rfl
      have eq : φ = ψ := (bundleChartSection_eq_iff L π ψ m).mp he
      exact congrArg (fun g : Over.mk a ⟶ Y => g.left) eq.symm
  obtain ⟨e, he⟩ := regularSpecialization_linearChart Y.hom k (-w) rep
  refine ⟨e, ?_⟩
  intro x a φ E hE b
  rw [he, LinearMap.neg_apply, map_neg, hw a φ E hE]

end HodgeAtoms.Stack
