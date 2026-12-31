module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Basic
public import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.equivariant_cone_chart_restriction_public.EquivariantConeChartRestriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_data
public import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack





universe u



set_option cleanup.letToHave false in
/-- Descent, effectivity and uniqueness for the fixed embedded cotangent cone charts.
All schemes and stacks here are in universe 0, as imposed by the fixed chart model.
The restriction clause is `EquivariantConeChartRestriction`; the pointwise clause
uses the saturated image in the indicated 2-fibre product, and the last clause
uses point lifting through an algebraic-space representation of each chart base change. -/
def realizesIntrinsicConeDescent
    {Base : Scheme.{0}} {X S C : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    {baseMap : StackInGroupoids.Hom X (schemeStack Base)}
    (chartModel : CotangentNormalSheafCharts p baseMap)
    (localInclusions : RelativeConeLocalInclusions chartModel)
    (πC : StackInGroupoids.Hom C X) (ι : StackInGroupoids.Hom C chartModel.normal)
    (actC : HodgeAtoms.Cones.PointedContractingA1Action X C πC baseMap) : Prop :=
  let N := chartModel.normal
  let πN := chartModel.projection
  let actN := chartModel.action
  let embeddedChart (C₀ : StackInGroupoids.{0})
      (πC₀ : StackInGroupoids.Hom C₀ X)
      (actC₀ : HodgeAtoms.Cones.PointedContractingA1Action X C₀ πC₀ baseMap)
      (incl₀ : HodgeAtoms.Cones.EquivariantMorphism actC₀ actN)
      (c : RelativeConeEmbeddingChart p) : Prop :=
    EquivariantConeChartRestriction incl₀ c.toSource (chartModel.ground c)
      (chartModel.baseOver c) (localInclusions.j c)
  ∃ incl : HodgeAtoms.Cones.EquivariantMorphism actC actN,
    incl.φ = ι ∧
    (∀ c : RelativeConeEmbeddingChart p, embeddedChart C πC actC incl c) ∧
    (∀ (T : Scheme.{0}) (z : N.toSchPseudofunctor.obj ⟨op T⟩),
      (saturatedImage ι).prop ⟨op T⟩ z ↔
      ∃ R : Scheme.Cover.{0, 0} Scheme.etalePrecoverage T, ∀ i : R.I₀,
        let zᵢ := (N.toSchPseudofunctor.map (R.f i).op.toLoc).toFunctor.obj z
        ∃ (c : RelativeConeEmbeddingChart p)
          (y : (schemeStack c.U).toSchPseudofunctor.obj ⟨op (R.X i)⟩)
          (e : (πN.app ⟨op (R.X i)⟩).toFunctor.obj zᵢ ≅
            (c.toSource.app ⟨op (R.X i)⟩).toFunctor.obj y),
          (saturatedImage (localInclusions.j c).φ).prop ⟨op (R.X i)⟩ ⟨zᵢ, y, e⟩) ∧
    (∀ (C' : StackInGroupoids.{0}) (πC' : StackInGroupoids.Hom C' X)
      (ι' : StackInGroupoids.Hom C' N)
      (_hι' : IsClosedImmersion ι')
      (actC' : HodgeAtoms.Cones.PointedContractingA1Action X C' πC' baseMap)
      (incl' : HodgeAtoms.Cones.EquivariantMorphism actC' actN),
      incl'.φ = ι' →
      (∀ c : RelativeConeEmbeddingChart p,
        embeddedChart C' πC' actC' incl' c) →
      ∃ (e : Bicategory.Equivalence C'.toSchPseudofunctor C.toSchPseudofunctor)
        (overN : e.hom ≫ ι ≅ ι'),
        ∀ (e₂ : Bicategory.Equivalence C'.toSchPseudofunctor C.toSchPseudofunctor)
          (overN₂ : e₂.hom ≫ ι ≅ ι'),
          ∃! (θ : e.hom ≅ e₂.hom),
            Bicategory.whiskerRightIso θ ι ≪≫ overN₂ = overN) ∧
    (∀ {I₁ I₂ : Type*} (charts₁ : I₁ → RelativeConeEmbeddingChart p)
      (charts₂ : I₂ → RelativeConeEmbeddingChart p)
      (_joint₁ : ∀ (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) X) (x : T),
        ∃ (j : I₁) (R : SpaceRep (charts₁ j).toSource t) (y : Points R.space),
          Points.map R.toBase y = schemePoint T x)
      (_joint₂ : ∀ (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) X) (x : T),
        ∃ (j : I₂) (R : SpaceRep (charts₂ j).toSource t) (y : Points R.space),
          Points.map R.toBase y = schemePoint T x)
      (C₁ C₂ : StackInGroupoids.{0})
      (proj₁ : StackInGroupoids.Hom C₁ X) (proj₂ : StackInGroupoids.Hom C₂ X)
      (incl₁ : StackInGroupoids.Hom C₁ N) (incl₂ : StackInGroupoids.Hom C₂ N)
      (act₁ : HodgeAtoms.Cones.PointedContractingA1Action X C₁ proj₁ baseMap)
      (act₂ : HodgeAtoms.Cones.PointedContractingA1Action X C₂ proj₂ baseMap)
      (eq₁ : HodgeAtoms.Cones.EquivariantMorphism act₁ actN)
      (eq₂ : HodgeAtoms.Cones.EquivariantMorphism act₂ actN)
      (_h₁ : IsClosedImmersion incl₁) (_h₂ : IsClosedImmersion incl₂),
      eq₁.φ = incl₁ →
      eq₂.φ = incl₂ →
      (∀ i, embeddedChart C₁ proj₁ act₁ eq₁ (charts₁ i)) →
      (∀ i, embeddedChart C₂ proj₂ act₂ eq₂ (charts₂ i)) →
      ∃ (e : Bicategory.Equivalence C₁.toSchPseudofunctor C₂.toSchPseudofunctor)
        (overN : e.hom ≫ incl₂ ≅ incl₁),
        ∀ (e₂ : Bicategory.Equivalence C₁.toSchPseudofunctor C₂.toSchPseudofunctor)
          (overN₂ : e₂.hom ≫ incl₂ ≅ incl₁),
          ∃! (θ : e.hom ≅ e₂.hom),
            Bicategory.whiskerRightIso θ incl₂ ≪≫ overN₂ = overN)



end HodgeAtoms.Stack
