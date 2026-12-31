module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3_oplax_is_iso.lax_comparison_epsilon
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3_oplax_is_iso.lax_comparison_mu
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_comparison_obj_public.modulePullbackDirectImageComparisonObj

@[expose] public section

open CategoryTheory MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- For every ringed-topos morphism φ : (Sh(D, K), S) → (Sh(C, J), R), the lax monoidal unit ε
and tensor comparison maps μ X Y of moduleDirectImage φ agree, through the object identification
modulePullbackDirectImageComparisonObj φ, with those of the composite lax monoidal functor
SheafOfModules.pushforward (modulePullbackRingMap φ) ⋙ moduleDirectImage { geometric := φ.geometric, structureMap := 𝟙 _ }. -/
@[blueprint "module_direct_image_lax_comparison"]
theorem moduleDirectImageLaxComparison
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S) :
    letI := moduleDirectImageLaxMonoidal R S φ
    letI : (moduleDirectImage { geometric := φ.geometric, structureMap := 𝟙 ((ringedInverseImage φ.geometric).obj R) }).LaxMonoidal :=
      moduleDirectImageLaxMonoidal R ((ringedInverseImage φ.geometric).obj R)
        { geometric := φ.geometric, structureMap := 𝟙 _ }
    Functor.LaxMonoidal.ε (moduleDirectImage φ) =
      Functor.LaxMonoidal.ε
        (SheafOfModules.pushforward.{w} (modulePullbackRingMap φ) ⋙
          moduleDirectImage { geometric := φ.geometric, structureMap := 𝟙 ((ringedInverseImage φ.geometric).obj R) }) ≫
        eqToHom (modulePullbackDirectImageComparisonObj φ (𝟙_ _)) ∧
      ∀ X Y : SheafOfModules.{w} (ringCatSheaf S),
        Functor.LaxMonoidal.μ (moduleDirectImage φ) X Y =
          (eqToHom (modulePullbackDirectImageComparisonObj φ X).symm ⊗ₘ
            eqToHom (modulePullbackDirectImageComparisonObj φ Y).symm) ≫
          Functor.LaxMonoidal.μ
            (SheafOfModules.pushforward.{w} (modulePullbackRingMap φ) ⋙
              moduleDirectImage { geometric := φ.geometric, structureMap := 𝟙 ((ringedInverseImage φ.geometric).obj R) }) X Y ≫
          eqToHom (modulePullbackDirectImageComparisonObj φ (X ⊗ Y)) := by
  constructor
  · exact moduleDirectImageLaxComparisonEpsilon R S φ
  · exact moduleDirectImageLaxComparisonMu R S φ

end CategoryTheory.Sheaf
