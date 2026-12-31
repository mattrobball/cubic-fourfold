module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_power.module_pullback_type_unit
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_power.direct_image_pure_tensor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3_oplax_is_iso.module_inverse_image_tensor_pairing_rhs_transpose

public section

open CategoryTheory MonoidalCategory Opposite

namespace HodgeAtoms.Stack

universe w

/-- The naturality steps in the left transpose of the module-pullback tensor pairing. -/
theorem tensorPairing_hleft_nat
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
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
    let adj := ρ.geometric.adj
    let U := SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf R) ⋙
      sheafCompose J (CategoryTheory.forget AddCommGrpCat.{w})
    let V := SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf S) ⋙
      sheafCompose K (CategoryTheory.forget AddCommGrpCat.{w})
    let bR := CategoryTheory.Sheaf.moduleTensorBilinearSheafMap R A B
    let pair := CartesianMonoidalCategory.lift g h
    let uP := CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ (A ⊗ B)
    letI : (CategoryTheory.Sheaf.moduleDirectImage ρ).LaxMonoidal :=
      CategoryTheory.Sheaf.moduleDirectImageLaxMonoidal R S ρ
    letI : F.OplaxMonoidal :=
      (CategoryTheory.Sheaf.modulePullbackDirectImageAdjunction R S ρ).leftAdjointOplaxMonoidal
    (adj.homEquiv T (V.obj (F.obj A ⊗ F.obj B)))
        (ρ.geometric.L.map (pair ≫ bR) ≫ uP ≫
          V.map (Functor.OplaxMonoidal.δ F A B)) =
      ((pair ≫ bR) ≫
        (adj.homEquiv (U.obj (A ⊗ B)) (V.obj (F.obj (A ⊗ B))) uP)) ≫
        ρ.geometric.R.map (V.map (Functor.OplaxMonoidal.δ F A B)) := by
  dsimp only
  let F := CategoryTheory.Sheaf.modulePullback R S ρ
  let adj := ρ.geometric.adj
  let U := SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf R) ⋙
    sheafCompose J (CategoryTheory.forget AddCommGrpCat.{w})
  let V := SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf S) ⋙
    sheafCompose K (CategoryTheory.forget AddCommGrpCat.{w})
  let bR := CategoryTheory.Sheaf.moduleTensorBilinearSheafMap R A B
  let pair := CartesianMonoidalCategory.lift g h
  let uP := CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ (A ⊗ B)
  letI : (CategoryTheory.Sheaf.moduleDirectImage ρ).LaxMonoidal :=
    CategoryTheory.Sheaf.moduleDirectImageLaxMonoidal R S ρ
  letI : F.OplaxMonoidal :=
    (CategoryTheory.Sheaf.modulePullbackDirectImageAdjunction R S ρ).leftAdjointOplaxMonoidal
  exact (adj.homEquiv_naturality_right (ρ.geometric.L.map (pair ≫ bR) ≫ uP)
    (V.map (Functor.OplaxMonoidal.δ F A B))).trans
    (congrArg (fun k => k ≫
      ρ.geometric.R.map (V.map (Functor.OplaxMonoidal.δ F A B)))
      (adj.homEquiv_naturality_left (pair ≫ bR) uP))


end HodgeAtoms.Stack
