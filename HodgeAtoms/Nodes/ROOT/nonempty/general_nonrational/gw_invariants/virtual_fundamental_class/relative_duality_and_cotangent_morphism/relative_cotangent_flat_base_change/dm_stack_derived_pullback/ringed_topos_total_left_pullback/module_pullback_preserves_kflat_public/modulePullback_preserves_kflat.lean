module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions
import TauCeti.Algebra.Homology.Monoidal.KFlat.Tensor
import TauCeti.Algebra.Homology.Adjunction
import TauCeti.Algebra.Homology.HomotopyCategory.MappingCone
import TauCeti.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Abelian.Refinements
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat.module_inverse_image_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_preserves_kflat

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}]





/-- Degreewise module pullback sends a K-flat complex with flat terms to a K-flat complex. -/
@[blueprint "module_pullback_preserves_kflat"]
theorem modulePullback_preserves_kflat
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S)
    [(modulePullback R S φ).PreservesZeroMorphisms]
    (P : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ)
    (hPflat : ∀ i, Flat R (P.X i)) (hPk : CochainComplex.IsKFlat P) :
    CochainComplex.IsKFlat (((modulePullback R S φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) := by
  let R' : Sheaf K CommRingCat.{w} := (ringedInverseImage φ.geometric).obj R
  let α : ringCatSheaf R' ⟶ ((𝟭 D).sheafPushforwardContinuous RingCat.{w} K K).obj (ringCatSheaf S) :=
    (sheafCompose K (forget₂ CommRingCat RingCat.{w})).map φ.structureMap ≫
      (Functor.sheafPushforwardContinuousId RingCat.{w} K).inv.app (ringCatSheaf S)
  let : (PresheafOfModules.pushforward.{w} (F := 𝟭 D) α.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 D) α.hom)
  let : (SheafOfModules.pushforward.{w} (F := 𝟭 D) (J := K) (K := K) α).IsRightAdjoint :=
    (SheafOfModules.PullbackConstruction.adjunction.{w}
      (F := 𝟭 D) (J := K) (K := K) α).isRightAdjoint
  let Finv := moduleInverseImage φ.geometric R
  let Fext := SheafOfModules.pullback.{w} (F := 𝟭 D) (J := K) (K := K) α
  have : PreservesFiniteLimits Finv := (moduleInverseImage_exact φ.geometric R).1
  have : Finv.Additive := Functor.additive_of_preserves_binary_products Finv
  have : PreservesBinaryBiproducts Fext := preservesBinaryBiproducts_of_preservesBinaryCoproducts Fext
  have : Fext.Additive := Functor.additive_of_preservesBinaryBiproducts Fext
  have hInv : CochainComplex.IsKFlat ((Finv.mapHomologicalComplex (.up ℤ)).obj P) :=
    moduleInverseImage_preserves_kflat φ.geometric R P hPflat hPk
  have hExt : CochainComplex.IsKFlat
      ((Fext.mapHomologicalComplex (.up ℤ)).obj ((Finv.mapHomologicalComplex (.up ℤ)).obj P)) :=
    scalarExtension_preserves_kflat R' S α _ hInv
  have hComp : ((modulePullback R S φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj P ≅
      (Fext.mapHomologicalComplex (.up ℤ)).obj ((Finv.mapHomologicalComplex (.up ℤ)).obj P) :=
    (Functor.mapHomologicalComplexCompIso (Iso.refl (Finv ⋙ Fext)) (ComplexShape.up ℤ)).symm.app P
  exact CochainComplex.isKFlat_of_iso hComp.symm

end CategoryTheory.Sheaf
