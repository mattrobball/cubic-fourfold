module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3

public section

open CategoryTheory MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

/-- The oplax tensor comparison of the module pullback given by adjunction is inverse to the
tensor comparison of its strong monoidal structure. -/
theorem leftAdjoint_δ_comp_modulePullbackMonoidal_μ
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S) (M N : SheafOfModules.{w} (ringCatSheaf R)) :
    letI := moduleDirectImageLaxMonoidal R S φ
    letI := modulePullbackMonoidal R S φ
    (@Functor.OplaxMonoidal.δ _ _ _ _ _ _ (modulePullback R S φ)
        (modulePullbackDirectImageAdjunction R S φ).leftAdjointOplaxMonoidal M N) ≫
      Functor.LaxMonoidal.μ (modulePullback R S φ) M N = 𝟙 _ := by
  letI := modulePullbackMonoidal R S φ
  exact Functor.Monoidal.δ_μ (modulePullback R S φ) M N

end CategoryTheory.Sheaf

end
