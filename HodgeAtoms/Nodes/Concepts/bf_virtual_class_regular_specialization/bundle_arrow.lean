module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.scheme_point_object
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_chart_eval

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- One arrow over the bundle projection computes the universal section on every
point mapping into the bundle chart. -/
theorem regularSpecialization_bundleArrow {X : StackInGroupoids.{0}}
    {hX : IsDeligneMumford X} {d : ℕ} {N : StackFiniteLocallyFreeModule X}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X hX d N)
    (z : X.toSchPseudofunctor.CoGrothendieck) :
    let Y := (MorphismProperty.Over.forget _ _ z.base).obj ((totalSpaceScheme z.base).obj (N.pullback z))
    ∀ (v : StackInGroupoids.Hom (schemeStack Y.left) V.total),
      (∀ (S : Scheme.{0}) (w : S ⟶ Y.left),
        let y : V.total.toSchPseudofunctor.CoGrothendieck :=
          ⟨S, (v.app ⟨op S⟩).toFunctor.obj ⟨⟨w⟩⟩⟩
        ∃ (a : (map V.proj).obj y ⟶ z) (φ : Over.mk a.base ⟶ Y),
          φ.left = w ∧ V.universal.1 (op y) = bundleChartSection N a φ) →
      ∃ a : (map V.proj).obj (schemePointObject v) ⟶ z, a.base = Y.hom ∧
        ∀ {y : V.total.toSchPseudofunctor.CoGrothendieck} (f : y ⟶ schemePointObject v),
          ∃ φ : Over.mk ((map V.proj).map f ≫ a).base ⟶ Y, φ.left = f.base ∧
            V.universal.1 (op y) = bundleChartSection N ((map V.proj).map f ≫ a) φ := by
  intro Y v ev
  obtain ⟨a, φ, hφ, ha⟩ := ev Y.left (𝟙 _)
  refine ⟨a, ?_, ?_⟩
  · exact (Over.w φ).symm.trans ((congrArg (· ≫ Y.hom) hφ).trans (Category.id_comp _))
  intro y f
  let r := (map V.proj).map f
  refine ⟨(Over.homMk r.base rfl : Over.mk (r ≫ a).base ⟶ Over.mk a.base) ≫ φ,
    (congrArg (r.base ≫ ·) hφ).trans (Category.comp_id _), ?_⟩
  refine (V.universal.2 f.op).symm.trans ?_
  change V.universal.1 (op (schemePointObject v)) = _ at ha
  rw [ha]
  exact map_bundleChartSection N r a φ
end HodgeAtoms.Stack
