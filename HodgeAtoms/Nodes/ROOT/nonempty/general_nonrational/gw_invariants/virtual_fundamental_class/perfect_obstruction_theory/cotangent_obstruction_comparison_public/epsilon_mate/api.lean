module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3

public section

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

/-- The canonical choice of unit is compatible with the direct image unit. -/
@[blueprint "HodgeAtoms.Stack.modulePullback_εIso_mate"]
theorem modulePullback_εIso_mate
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [HasWeakSheafify K AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S) :
    letI := modulePullbackMonoidal R S φ
    (modulePullbackDirectImageAdjunction R S φ).unit.app (𝟙_ _) ≫
        (moduleDirectImage φ).map (Functor.Monoidal.εIso (modulePullback R S φ)).inv =
      moduleDirectImageLaxMonoidalEpsilon φ := by
  letI := modulePullbackMonoidal R S φ
  letI := moduleDirectImageLaxMonoidal R S φ
  let adj := modulePullbackDirectImageAdjunction R S φ
  change adj.homEquiv (𝟙_ _) (𝟙_ _) adj.leftAdjointOplaxMonoidal.η = _
  rw [Adjunction.leftAdjointOplaxMonoidal_η]
  exact (adj.homEquiv (𝟙_ _) (𝟙_ _)).apply_symm_apply _

end HodgeAtoms.Stack
