module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_mu_bilinear_fun
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_mu_bilinear_fun

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- Sectionwise form of the bilinear operation used to define the direct-image tensor map. -/
@[blueprint "module_direct_image_lax_monoidal_mu_bilinear_fun_eq"]
theorem moduleDirectImageLaxMonoidalMuBilinearFun_eq
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S)
    (M N : SheafOfModules.{w} (ringCatSheaf S))
    (V : Cᵒᵖ)
    (m : ((moduleDirectImage φ).obj M).val.obj V)
    (n : ((moduleDirectImage φ).obj N).val.obj V) :
    letI : PreservesLimitsOfSize.{0, 0} φ.geometric.R :=
      φ.geometric.adj.rightAdjoint_preservesLimits
    letI : PreservesFiniteProducts φ.geometric.R := inferInstance
    letI : φ.geometric.R.Monoidal :=
      Functor.Monoidal.ofChosenFiniteProducts φ.geometric.R
    moduleDirectImageLaxMonoidalMuBilinearFun φ M N V m n =
      ((Functor.LaxMonoidal.μ φ.geometric.R
          ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
            sheafCompose K (forget AddCommGrpCat.{w})).obj M)
          ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
            sheafCompose K (forget AddCommGrpCat.{w})).obj N) ≫
        φ.geometric.R.map (moduleTensorBilinearSheafMap S M N)).hom.app V) (m, n) := by
  rfl

end CategoryTheory.Sheaf
