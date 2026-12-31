module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.coordinate
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.marked_transport
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api

public section

open CategoryTheory AlgebraicGeometry Limits Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] stableMapObjectProperty_isClosed

open CategoryTheory.Pseudofunctor (CoGrothendieck)
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- A change of target that preserves the marked curves carries the value
at each marking to its image under the target map, also up to a fibre arrow. -/
theorem mixedMark_basechange {S B Y Z₀ : Scheme.{0}}
    (p : Y ⟶ B) (b : B ⟶ S) (q : Z₀ ⟶ S) (u : Y ⟶ Z₀) (n : ℕ) :
    let A := stableMapSlicePseudofunctor p n
    let D := stableMapSlicePseudofunctor q n
    ∀ (α : sliceExtension A ⟶ sliceExtension D),
      let X := sliceExtensionTotalComparison A
      let Z := CoGrothendieck.map α ⋙ sliceExtensionTotalComparison D
      ∀ r : Z ⋙ CoGrothendieck.forget D ≅ X ⋙ CoGrothendieck.forget A ⋙ Over.map b,
      (∀ x, (r.hom.app x).left ≫ (sliceExtensionTotalComparisonProjection A).hom.app x =
        (sliceExtensionTotalComparisonProjection D).hom.app ((CoGrothendieck.map α).obj x)) →
      ∀ e : ∀ x, (Z.obj x).fiber.obj.of.obj.curve.total ≅ (X.obj x).fiber.obj.of.obj.curve.total,
      (∀ x, (e x).hom ≫ (X.obj x).fiber.obj.of.obj.curve.toBase =
          (Z.obj x).fiber.obj.of.obj.curve.toBase ≫ (r.hom.app x).left ∧
        (∀ a, (Z.obj x).fiber.obj.of.obj.curve.marking a ≫ (e x).hom =
          (r.hom.app x).left ≫ (X.obj x).fiber.obj.of.obj.curve.marking a) ∧
        (Z.obj x).fiber.obj.of.obj.map ≫ pullback.fst q (Z.obj x).base.hom =
          (e x).hom ≫ (X.obj x).fiber.obj.of.obj.map ≫ pullback.fst p (X.obj x).base.hom ≫ u) →
      ∀ (V : Scheme.{0}) (x : (sliceExtension A).obj ⟨op V⟩)
        (y : (sliceExtension D).obj ⟨op V⟩) (_ : y ⟶ (α.app ⟨op V⟩).toFunctor.obj x) (i : Fin n),
        let ξ := x.val.fiber.obj.of.obj
        let η := y.val.fiber.obj.of.obj
        eqToHom y.property.symm ≫ η.curve.marking i ≫ η.map ≫ pullback.fst q y.val.base.hom =
          (eqToHom x.property.symm ≫ ξ.curve.marking i ≫ ξ.map ≫ pullback.fst p x.val.base.hom) ≫ u := by
  intro A D α X Z r hr e he V x y m i ξ η
  let w : (sliceExtension A).CoGrothendieck := ⟨V,x⟩
  let z := (α.app ⟨op V⟩).toFunctor.obj x
  let ζ := z.val.fiber.obj.of.obj
  have h : (r.hom.app w).left ≫ eqToHom (show x.val.base.left = V from x.property) =
      eqToHom (show z.val.base.left = V from z.property) := hr w
  have hm : ζ.curve.marking i ≫ (e w).hom = (r.hom.app w).left ≫ ξ.curve.marking i :=
    (he w).2.1 i
  have hu : ζ.map ≫ pullback.fst q z.val.base.hom =
      (e w).hom ≫ ξ.map ≫ pullback.fst p x.val.base.hom ≫ u := (he w).2.2
  have ht : eqToHom y.property.symm ≫ η.curve.marking i ≫ η.map ≫ pullback.fst q y.val.base.hom =
      𝟙 V ≫ eqToHom z.property.symm ≫ ζ.curve.marking i ≫ ζ.map ≫ pullback.fst q z.val.base.hom :=
    mixedFamilyMarkedTransport q n i ((CoGrothendieck.ι (sliceExtension D) V).map m)
  rw [ht, Category.id_comp, hu, ← Category.assoc (ζ.curve.marking i), hm]
  apply (cancel_epi (eqToHom (show z.val.base.left = V from z.property))).mp
  conv => rhs; rw [← h]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

end HodgeAtoms.Stack
