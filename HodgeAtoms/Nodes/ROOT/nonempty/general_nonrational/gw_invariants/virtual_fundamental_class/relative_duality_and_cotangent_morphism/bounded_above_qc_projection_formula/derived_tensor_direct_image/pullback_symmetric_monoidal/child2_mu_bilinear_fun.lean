module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_bilinear
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- For a ringed-topos morphism φ and sheaves of S-modules M and N, the sectionwise binary operation on direct-image sections over V induced by pushing forward moduleTensorBilinearSheafMap S M N along φ.geometric.R. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_mu_bilinear_fun"]
noncomputable def moduleDirectImageLaxMonoidalMuBilinearFun
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S)
    (M N : SheafOfModules.{w} (ringCatSheaf S))
    (V : Cᵒᵖ)
    (m : ((moduleDirectImage φ).obj M).val.obj V)
    (n : ((moduleDirectImage φ).obj N).val.obj V) :
    ((moduleDirectImage φ).obj (M ⊗ N)).val.obj V := by
  letI : PreservesLimitsOfSize.{0, 0} φ.geometric.R := φ.geometric.adj.rightAdjoint_preservesLimits
  letI : PreservesFiniteProducts φ.geometric.R := inferInstance
  letI : φ.geometric.R.Monoidal := Functor.Monoidal.ofChosenFiniteProducts φ.geometric.R
  let XM := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M
  let XN := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj N
  exact ((Functor.LaxMonoidal.μ φ.geometric.R XM XN ≫
    φ.geometric.R.map (moduleTensorBilinearSheafMap S M N)).hom.app V) (m, n)

end CategoryTheory.Sheaf
