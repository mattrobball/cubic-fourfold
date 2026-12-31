module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_pullback_triangles

public noncomputable section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- Transport of bijectivity on sections from the composite adjunction unit to
the unit of the module pullback–direct image adjunction of a ringed-topos
morphism: the transported unit is the composite unit followed by the
object-identification isomorphism. -/
@[blueprint "module_pullback_direct_image_unit_bijective_of_comp"]
theorem modulePullbackDirectImageUnitBijectiveOfComp
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S) (M : SheafOfModules.{w} (ringCatSheaf R))
    {X : C}
    (h : Function.Bijective
      (((modulePullbackCompAdjunction R S φ).unit.app M).val.app
        (Opposite.op X))) :
    Function.Bijective
      (((modulePullbackDirectImageAdjunction R S φ).unit.app M).val.app
        (Opposite.op X)) := by
  have hgen : ∀ {P Q Tmod : SheafOfModules.{w} (ringCatSheaf R)}
      (f : P ⟶ Q) (e : Q = Tmod),
      Function.Bijective (f.val.app (Opposite.op X)) →
      Function.Bijective ((f ≫ eqToHom e).val.app (Opposite.op X)) := by
    intro P Q Tmod f e hf
    subst e
    simp only [eqToHom_refl, Category.comp_id]
    exact hf
  show Function.Bijective
    ((modulePullbackDirectImageUnitApp R S φ M).val.app (Opposite.op X))
  rw [modulePullbackDirectImageUnitApp_eq]
  exact hgen ((modulePullbackCompAdjunction R S φ).unit.app M)
    (modulePullbackDirectImageComparisonObj φ ((modulePullback R S φ).obj M)) h

end CategoryTheory.Sheaf
