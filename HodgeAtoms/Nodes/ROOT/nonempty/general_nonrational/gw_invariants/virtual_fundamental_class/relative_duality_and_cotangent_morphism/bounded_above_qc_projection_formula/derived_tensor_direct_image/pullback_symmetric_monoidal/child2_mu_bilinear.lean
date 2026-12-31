module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_mu_bilinear_linearity

@[expose] public section

open CategoryTheory MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

set_option backward.isDefEq.respectTransparency false

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- For a ringed-topos morphism φ and sheaves of S-modules M and N, the R(V)-bilinear map on direct-image sections over V bundled as a curried linear map. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_mu_bilinear"]
noncomputable def moduleDirectImageLaxMonoidalMuBilinear
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S)
    (M N : SheafOfModules.{w} (ringCatSheaf S))
    (V : Cᵒᵖ) :
    ((moduleDirectImage φ).obj M).val.obj V →ₗ[R.obj.obj V]
      ((moduleDirectImage φ).obj N).val.obj V →ₗ[R.obj.obj V]
        ((moduleDirectImage φ).obj (M ⊗ N)).val.obj V :=
  { toFun m :=
      { toFun n := moduleDirectImageLaxMonoidalMuBilinearFun φ M N V m n
        map_add' := (moduleDirectImageLaxMonoidalMuBilinearLinearity φ M N V).2.2.1 m
        map_smul' r n := (moduleDirectImageLaxMonoidalMuBilinearLinearity φ M N V).2.2.2 r m n }
    map_add' m₁ m₂ := LinearMap.ext fun n =>
      (moduleDirectImageLaxMonoidalMuBilinearLinearity φ M N V).1 m₁ m₂ n
    map_smul' r m := LinearMap.ext fun n =>
      (moduleDirectImageLaxMonoidalMuBilinearLinearity φ M N V).2.1 r m n }

end CategoryTheory.Sheaf
