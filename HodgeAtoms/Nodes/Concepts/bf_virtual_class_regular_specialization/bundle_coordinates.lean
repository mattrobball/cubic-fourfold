module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chart_naturality
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_sieve
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartSection
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.test_arrow
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.map_comp_cartesianLift

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Universal linear coordinates on an affine bundle chart evaluate to the
dual coordinates of its section on each affine test over the chart. -/
theorem regularSpecialization_bundleCoordinates {X : StackInGroupoids.{0}}
    (L : StackFiniteLocallyFreeModule X) (z : X.toSchPseudofunctor.CoGrothendieck)
    [IsAffine z.base] {A R : Type} [AddCommGroup A] [Module Γ(z.base, ⊤) A]
    [Module.Finite Γ(z.base, ⊤) A] [Module.Projective Γ(z.base, ⊤) A]
    [CommRing R] (k : R ≃+* Γ(z.base, ⊤))
    (l : L.carrier.val.obj (op z) ≃ₗ[Γ(z.base, ⊤)] Module.Dual Γ(z.base, ⊤) A) :
    let Y := (MorphismProperty.Over.forget _ _ z.base).obj
      ((totalSpaceScheme z.base).obj (L.pullback z))
    letI := Module.compHom A k.toRingHom
    letI := (Y.hom.appTop.hom.comp k.toRingHom).toAlgebra
    ∃ w : A →ₗ[R] Γ(Y.left, ⊤),
      ∀ {x : X.toSchPseudofunctor.CoGrothendieck} (a : x ⟶ z)
        (φ : Over.mk a.base ⟶ Y),
        letI := (a.base.appTop.hom.comp k.toRingHom).toAlgebra
        ∀ E : L.carrier.val.obj (op x) ≃+ (A →ₗ[R] Γ(x.base, ⊤)),
          (∀ (m : L.carrier.val.obj (op z)) (r : Γ(x.base, ⊤)) b,
            E (r • (show L.carrier.val.obj (op x) from L.carrier.val.map a.op m)) b =
              r * a.base.appTop (l m b)) →
          ∀ b, E (bundleChartSection L a φ) b = φ.left.appTop (w b) := by
  intro Y
  let := Module.compHom A k.toRingHom
  let := (Y.hom.appTop.hom.comp k.toRingHom).toAlgebra
  let y := restrictPoint z Y.hom
  let π := restrictPointMap z Y.hom
  have : IsAffineHom Y.hom := ((totalSpaceScheme z.base).obj (L.pullback z)).prop
  have : IsAffine y.base := isAffine_of_isAffineHom Y.hom
  obtain ⟨D, -, -, hD⟩ := regularSpecialization_testArrow (𝟙 L.carrier) π l l id
    (fun _ _ => rfl) k
  let u : Over.mk π.base ⟶ Y := 𝟙 Y
  refine ⟨D (bundleChartSection L π u), ?_⟩
  intro x a φ
  let F := Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor
  have : F.IsHomLift (φ.left ≫ Y.hom) a := by
    rw [Over.w φ]
    exact IsHomLift.map F a
  obtain ⟨f, ⟨hf, hfa⟩, -⟩ :=
    (Pseudofunctor.CoGrothendieck.isStronglyCartesian_homCartesianLift
      (F := X.toSchPseudofunctor) z.fiber Y.hom).universal_property' φ.left a
  have hb : f.base = φ.left := by
    have hh := (IsHomLift.fac F φ.left f).symm
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hh
    exact hh
  change f ≫ π = a at hfa
  subst a
  have hφ : φ = (Over.homMk f.base rfl : Over.mk (f ≫ π).base ⟶ Over.mk π.base) ≫ u :=
    Over.OverMorphism.ext (by simpa [u] using hb.symm)
  intro E hE b
  let := ((f ≫ π).base.appTop.hom.comp k.toRingHom).toAlgebra
  have ht := regularSpecialization_chartNaturality L π f l D E hD hE
    (bundleChartSection L π u) b
  rw [hφ, ← map_bundleChartSection]
  exact ht

end HodgeAtoms.Stack
