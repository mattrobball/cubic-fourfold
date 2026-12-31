module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_comparison_obj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_ring_map.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_comparison_obj_public.modulePullbackDirectImageComparisonObj

@[expose] public section

open CategoryTheory MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- The epsilon part of module_direct_image_lax_comparison. -/
@[blueprint "module_direct_image_lax_comparison_epsilon"]
theorem moduleDirectImageLaxComparisonEpsilon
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
        eqToHom (modulePullbackDirectImageComparisonObj φ (𝟙_ _)) := by
  simp only [Functor.LaxMonoidal.comp_ε, SheafOfModules.pushforward_ε]
  let A := (ringedInverseImage φ.geometric).obj R
  let ψ : RingedToposMorphism R A := { geometric := φ.geometric, structureMap := 𝟙 _ }
  let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
  apply U.map_injective
  simp only [Functor.map_comp, eqToHom_map]
  apply Sheaf.hom_ext
  ext : 1
  funext X
  apply TypeCat.homEquiv.injective
  funext x
  simp only [TypeCat.homEquiv_apply, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    types_comp_apply, ObjectProperty.eqToHom_hom, eqToHom_app]
  -- The object comparison acts as the identity on the underlying sections.
  erw [eqToHom_refl, types_id_apply]
  let b := (sheafCompose J (forget₂ CommRingCat RingCat.{w})).map
    ((ringedDirectImage φ.geometric).map φ.structureMap)
  -- Transposing the structure map factors through the unit of the ring adjunction.
  have hFactor : moduleDirectImageRingMap φ = moduleDirectImageRingMap ψ ≫ b := by
    rw [moduleDirectImageRingMap_def φ, moduleDirectImageRingMap_def ψ]
    dsimp only [ψ, b]
    rw [Adjunction.homEquiv_apply, Adjunction.homEquiv_apply]
    simp [← Functor.map_comp]
  let y := (moduleDirectImageRingMap ψ).hom.app X x
  have hSection := congrArg (fun f => f.hom.app X x) hFactor
  change (moduleDirectImageRingMap φ).hom.app X x =
    ((φ.geometric.R.map
      ((sheafCompose K (forget RingCat.{w})).map (modulePullbackRingMap φ))).hom.app X) y
  exact hSection.trans (modulePullbackDirectImage_ringApp φ X y)

end CategoryTheory.Sheaf
