module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_power.module_pullback_type_unit
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_power.direct_image_pure_tensor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3_oplax_is_iso.module_inverse_image_tensor_pairing_rhs_transpose

public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_product.tensor_pairing_hleft_nat
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_product.tensor_pairing_hleft_rest
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_product.tensor_pairing_hprod
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_product.tensor_pairing_hright
public section

open CategoryTheory MonoidalCategory Opposite

namespace HodgeAtoms.Stack

universe w

/-- Module pullback of a bilinear pairing, followed by `modulePullbackTypeUnit` and the oplax comparison, is the bilinear pairing of the transported morphisms. -/
theorem modulePullbackTypeUnit_tensorPairing
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (ρ : CategoryTheory.Sheaf.RingedToposMorphism R S)
    (A B : SheafOfModules.{w} (TauCeti.SheafOfModules.ringCatSheaf R))
    (T : Sheaf J (Type w))
    (g : T ⟶ (SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf R) ⋙
      sheafCompose J (CategoryTheory.forget AddCommGrpCat.{w})).obj A)
    (h : T ⟶ (SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf R) ⋙
      sheafCompose J (CategoryTheory.forget AddCommGrpCat.{w})).obj B) :
    let F := CategoryTheory.Sheaf.modulePullback R S ρ
    let V := SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf S) ⋙
      sheafCompose K (CategoryTheory.forget AddCommGrpCat.{w})
    let G := CategoryTheory.Sheaf.moduleDirectImage ρ
    letI : G.LaxMonoidal := CategoryTheory.Sheaf.moduleDirectImageLaxMonoidal R S ρ
    let adj := CategoryTheory.Sheaf.modulePullbackDirectImageAdjunction R S ρ
    letI : F.OplaxMonoidal := adj.leftAdjointOplaxMonoidal
    ρ.geometric.L.map
        (CartesianMonoidalCategory.lift g h ≫
          CategoryTheory.Sheaf.moduleTensorBilinearSheafMap R A B) ≫
      CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ (A ⊗ B) ≫
        V.map (Functor.OplaxMonoidal.δ F A B) =
    CartesianMonoidalCategory.lift
        (ρ.geometric.L.map g ≫ CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ A)
        (ρ.geometric.L.map h ≫ CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ B) ≫
      CategoryTheory.Sheaf.moduleTensorBilinearSheafMap S (F.obj A) (F.obj B)  := by
  dsimp only
  let F := CategoryTheory.Sheaf.modulePullback R S ρ
  let adj := ρ.geometric.adj
  let G := CategoryTheory.Sheaf.moduleDirectImage ρ
  letI instG : G.LaxMonoidal := CategoryTheory.Sheaf.moduleDirectImageLaxMonoidal R S ρ
  let moduleAdj := CategoryTheory.Sheaf.modulePullbackDirectImageAdjunction R S ρ
  let U := SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf R) ⋙
    sheafCompose J (CategoryTheory.forget AddCommGrpCat.{w})
  let V := SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf S) ⋙
    sheafCompose K (CategoryTheory.forget AddCommGrpCat.{w})
  let bR := CategoryTheory.Sheaf.moduleTensorBilinearSheafMap R A B
  let bR' := CategoryTheory.Sheaf.moduleTensorBilinearSheafMap R
    (G.obj (F.obj A)) (G.obj (F.obj B))
  let bS := CategoryTheory.Sheaf.moduleTensorBilinearSheafMap S (F.obj A) (F.obj B)
  let μG := @Functor.LaxMonoidal.μ _ _ _ _ _ _ G instG (F.obj A) (F.obj B)
  let pair := CartesianMonoidalCategory.lift g h
  let uA := CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ A
  let uB := CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ B
  let uP := CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ (A ⊗ B)
  letI : F.OplaxMonoidal := moduleAdj.leftAdjointOplaxMonoidal
  letI : CategoryTheory.Limits.PreservesFiniteLimits ρ.geometric.L :=
    ρ.geometric.preservesFiniteLimits
  letI instGeoL : ρ.geometric.L.Monoidal :=
    Functor.Monoidal.ofChosenFiniteProducts ρ.geometric.L
  letI instGeoLOplax : ρ.geometric.L.OplaxMonoidal := instGeoL.toOplaxMonoidal
  letI : CategoryTheory.Limits.PreservesLimitsOfSize.{0, 0} ρ.geometric.R :=
    ρ.geometric.adj.rightAdjoint_preservesLimits
  letI : CategoryTheory.Limits.PreservesFiniteProducts ρ.geometric.R := inferInstance
  letI instGeoR : ρ.geometric.R.Monoidal :=
    Functor.Monoidal.ofChosenFiniteProducts ρ.geometric.R
  letI instGeoRLax : ρ.geometric.R.LaxMonoidal := instGeoR.toLaxMonoidal
  exact (adj.homEquiv T (V.obj (F.obj A ⊗ F.obj B))).injective
    (((tensorPairing_hleft_nat R S ρ A B T g h).trans
        (tensorPairing_hleft_rest R S ρ A B T g h)).trans
      (tensorPairing_hright R S ρ A B T g h
        (tensorPairing_hprod R S ρ A B T g h)).symm)

