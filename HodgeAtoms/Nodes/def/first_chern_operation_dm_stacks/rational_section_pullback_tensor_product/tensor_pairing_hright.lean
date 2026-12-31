module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_power.module_pullback_type_unit
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_power.direct_image_pure_tensor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3_oplax_is_iso.module_inverse_image_tensor_pairing_rhs_transpose

public section

open CategoryTheory MonoidalCategory Opposite

namespace HodgeAtoms.Stack

universe w

/-- The right transpose in the module-pullback tensor pairing computation. -/
theorem tensorPairing_hright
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
      sheafCompose J (CategoryTheory.forget AddCommGrpCat.{w})).obj B)
    (hprod : let U := SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf R) ⋙
        sheafCompose J (CategoryTheory.forget AddCommGrpCat.{w});
      let pair := CartesianMonoidalCategory.lift g h;
      let uA := CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ A;
      let uB := CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ B;
      letI : CategoryTheory.Limits.PreservesFiniteLimits ρ.geometric.L :=
        ρ.geometric.preservesFiniteLimits;
      letI instGeoL : ρ.geometric.L.Monoidal :=
        Functor.Monoidal.ofChosenFiniteProducts ρ.geometric.L;
      CartesianMonoidalCategory.lift
          (ρ.geometric.L.map g ≫ uA) (ρ.geometric.L.map h ≫ uB) =
        ρ.geometric.L.map pair ≫
          (Functor.Monoidal.μIso ρ.geometric.L (U.obj A) (U.obj B)).inv ≫
          (uA ⊗ₘ uB)) :
    let F := CategoryTheory.Sheaf.modulePullback R S ρ
    let adj := ρ.geometric.adj
    let U := SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf R) ⋙
      sheafCompose J (CategoryTheory.forget AddCommGrpCat.{w})
    let V := SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf S) ⋙
      sheafCompose K (CategoryTheory.forget AddCommGrpCat.{w})
    let bS := CategoryTheory.Sheaf.moduleTensorBilinearSheafMap S (F.obj A) (F.obj B)
    let uA := CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ A
    let uB := CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ B
    let moduleAdj := CategoryTheory.Sheaf.modulePullbackDirectImageAdjunction R S ρ
    let pair := CartesianMonoidalCategory.lift g h
    letI : CategoryTheory.Limits.PreservesFiniteLimits ρ.geometric.L :=
      ρ.geometric.preservesFiniteLimits
    letI instGeoL : ρ.geometric.L.Monoidal :=
      Functor.Monoidal.ofChosenFiniteProducts ρ.geometric.L
    letI : CategoryTheory.Limits.PreservesLimitsOfSize.{0, 0} ρ.geometric.R :=
      ρ.geometric.adj.rightAdjoint_preservesLimits
    letI : CategoryTheory.Limits.PreservesFiniteProducts ρ.geometric.R := inferInstance
    let instGeoR : ρ.geometric.R.Monoidal :=
      Functor.Monoidal.ofChosenFiniteProducts ρ.geometric.R
    letI instGeoRLax : ρ.geometric.R.LaxMonoidal := instGeoR.toLaxMonoidal
    let shared := pair ≫
      (U.map (moduleAdj.unit.app A) ⊗ₘ U.map (moduleAdj.unit.app B)) ≫
      (@Functor.LaxMonoidal.μ _ _ _ _ _ _ ρ.geometric.R instGeoRLax
        (V.obj (F.obj A)) (V.obj (F.obj B))) ≫
      ρ.geometric.R.map bS
    (adj.homEquiv T (V.obj (F.obj A ⊗ F.obj B)))
      (CartesianMonoidalCategory.lift
        (ρ.geometric.L.map g ≫ uA) (ρ.geometric.L.map h ≫ uB) ≫ bS) = shared := by
  dsimp only
  let F := CategoryTheory.Sheaf.modulePullback R S ρ
  let adj := ρ.geometric.adj
  let U := SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf R) ⋙
    sheafCompose J (CategoryTheory.forget AddCommGrpCat.{w})
  let V := SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf S) ⋙
    sheafCompose K (CategoryTheory.forget AddCommGrpCat.{w})
  let bS := CategoryTheory.Sheaf.moduleTensorBilinearSheafMap S (F.obj A) (F.obj B)
  let uA := CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ A
  let uB := CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ B
  let moduleAdj := CategoryTheory.Sheaf.modulePullbackDirectImageAdjunction R S ρ
  let pair := CartesianMonoidalCategory.lift g h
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
  let shared := pair ≫
    (U.map (moduleAdj.unit.app A) ⊗ₘ U.map (moduleAdj.unit.app B)) ≫
    (@Functor.LaxMonoidal.μ _ _ _ _ _ _ ρ.geometric.R instGeoRLax
      (V.obj (F.obj A)) (V.obj (F.obj B))) ≫
    ρ.geometric.R.map bS
  calc
      (adj.homEquiv T (V.obj (F.obj A ⊗ F.obj B)))
          (CartesianMonoidalCategory.lift
            (ρ.geometric.L.map g ≫ uA) (ρ.geometric.L.map h ≫ uB) ≫ bS) =
        pair ≫ (adj.homEquiv (U.obj A ⊗ U.obj B) (V.obj (F.obj A ⊗ F.obj B))
          ((Functor.Monoidal.μIso ρ.geometric.L (U.obj A) (U.obj B)).inv ≫
            (uA ⊗ₘ uB) ≫ bS)) := by
              rw [hprod, Category.assoc, Adjunction.homEquiv_naturality_left]
              simp only [Category.assoc]
              rfl
      _ = pair ≫
          ((adj.homEquiv (U.obj A) (V.obj (F.obj A)) uA ⊗ₘ
            adj.homEquiv (U.obj B) (V.obj (F.obj B)) uB) ≫
            (@Functor.LaxMonoidal.μ _ _ _ _ _ _ ρ.geometric.R instGeoRLax
              (V.obj (F.obj A)) (V.obj (F.obj B))) ≫ ρ.geometric.R.map bS) := by
            congr 1
            rw [Functor.Monoidal.μIso_inv]
            have h := @CategoryTheory.Sheaf.adj_homEquiv_product_transpose
              _ _ _ _ _ _ ρ.geometric.L ρ.geometric.R adj instGeoL instGeoR
              _ _ _ _ _ uA uB bS
            rw [Functor.Monoidal.inv_μ] at h
            exact h
      _ = shared := by
            rw [modulePullbackTypeUnit_adj R S ρ A,
              modulePullbackTypeUnit_adj R S ρ B]
            rfl


end HodgeAtoms.Stack
