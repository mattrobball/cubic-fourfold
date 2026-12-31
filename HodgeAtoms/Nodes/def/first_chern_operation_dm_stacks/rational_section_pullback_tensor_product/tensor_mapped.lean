module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_product.tensor_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3

public section

open CategoryTheory MonoidalCategory Opposite

namespace HodgeAtoms.Stack

universe w

/-- Transporting a factored bilinear pairing along `modulePullbackTypeUnit` and the monoidal
comparison of module pullback. -/
theorem tensor_hrep_mapped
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
    (A' B' P' : SheafOfModules.{w} (TauCeti.SheafOfModules.ringCatSheaf R))
    (κ : A' ⊗ B' ⟶ P')
    (T : Sheaf J (Type w))
    (g : T ⟶ (SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf R) ⋙
      sheafCompose J (CategoryTheory.forget AddCommGrpCat.{w})).obj A')
    (k : T ⟶ (SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf R) ⋙
      sheafCompose J (CategoryTheory.forget AddCommGrpCat.{w})).obj B')
    (x : T ⟶ (SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf R) ⋙
      sheafCompose J (CategoryTheory.forget AddCommGrpCat.{w})).obj P')
    (hFactor : x = (CartesianMonoidalCategory.lift g k ≫
        CategoryTheory.Sheaf.moduleTensorBilinearSheafMap R A' B') ≫
      (SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf R) ⋙
        sheafCompose J (CategoryTheory.forget AddCommGrpCat.{w})).map κ) :
    let F := CategoryTheory.Sheaf.modulePullback R S ρ
    let underS := SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf S) ⋙
      sheafCompose K (CategoryTheory.forget AddCommGrpCat.{w})
    letI : F.Monoidal := CategoryTheory.Sheaf.modulePullbackMonoidal R S ρ
    ρ.geometric.L.map x ≫ CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ P' =
      CartesianMonoidalCategory.lift
          (ρ.geometric.L.map g ≫ CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ A')
          (ρ.geometric.L.map k ≫ CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ B') ≫
        CategoryTheory.Sheaf.moduleTensorBilinearSheafMap S (F.obj A') (F.obj B') ≫
        underS.map (Functor.Monoidal.μIso F A' B').hom ≫
          underS.map (F.map κ) := by
  dsimp only
  let F := CategoryTheory.Sheaf.modulePullback R S ρ
  let underR := SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf R) ⋙
    sheafCompose J (CategoryTheory.forget AddCommGrpCat.{w})
  let underS := SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf S) ⋙
    sheafCompose K (CategoryTheory.forget AddCommGrpCat.{w})
  letI : F.Monoidal := CategoryTheory.Sheaf.modulePullbackMonoidal R S ρ
  let pairR := CartesianMonoidalCategory.lift g k ≫
    CategoryTheory.Sheaf.moduleTensorBilinearSheafMap R A' B'
  calc ρ.geometric.L.map
          x ≫
        CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ P' =
      ρ.geometric.L.map pairR ≫ ρ.geometric.L.map (underR.map κ) ≫
        CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ P' := by
        rw [hFactor, Functor.map_comp]
        simp only [Category.assoc]
        try rfl
    _ = ρ.geometric.L.map pairR ≫
        CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ (A' ⊗ B') ≫ underS.map (F.map κ) := by
        exact congrArg (fun t => ρ.geometric.L.map pairR ≫ t)
          (modulePullbackTypeUnit_nat R S ρ κ)
    _ = CartesianMonoidalCategory.lift
          (ρ.geometric.L.map g ≫ CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ A')
          (ρ.geometric.L.map k ≫ CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ B') ≫
        CategoryTheory.Sheaf.moduleTensorBilinearSheafMap S (F.obj A') (F.obj B') ≫
          underS.map (Functor.Monoidal.μIso F A' B').hom ≫
            underS.map (F.map κ) := by
        have hpair : ρ.geometric.L.map pairR ≫
            CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ (A' ⊗ B') ≫
              underS.map (Functor.Monoidal.μIso F A' B').inv =
          CartesianMonoidalCategory.lift
              (ρ.geometric.L.map g ≫ CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ A')
              (ρ.geometric.L.map k ≫ CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ B') ≫
            CategoryTheory.Sheaf.moduleTensorBilinearSheafMap S (F.obj A') (F.obj B') :=
          modulePullbackTypeUnit_tensorPairing R S ρ A' B' T g k
        calc ρ.geometric.L.map pairR ≫
              CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ (A' ⊗ B') ≫ underS.map (F.map κ) =
            (ρ.geometric.L.map pairR ≫
              CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ (A' ⊗ B') ≫
                underS.map (Functor.Monoidal.μIso F A' B').inv) ≫
              underS.map (Functor.Monoidal.μIso F A' B').hom ≫
                underS.map (F.map κ) := by
              simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_assoc,
                Functor.map_id, Category.id_comp]
          _ = (CartesianMonoidalCategory.lift
                (ρ.geometric.L.map g ≫ CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ A')
                (ρ.geometric.L.map k ≫ CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ B') ≫
              CategoryTheory.Sheaf.moduleTensorBilinearSheafMap S (F.obj A') (F.obj B')) ≫
              underS.map (Functor.Monoidal.μIso F A' B').hom ≫
                underS.map (F.map κ) := by
              rw [hpair]
          _ = CartesianMonoidalCategory.lift
                (ρ.geometric.L.map g ≫ CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ A')
                (ρ.geometric.L.map k ≫ CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ B') ≫
              CategoryTheory.Sheaf.moduleTensorBilinearSheafMap S (F.obj A') (F.obj B') ≫
                underS.map (Functor.Monoidal.μIso F A' B').hom ≫
                  underS.map (F.map κ) := by
              simp only [Category.assoc]

end HodgeAtoms.Stack
