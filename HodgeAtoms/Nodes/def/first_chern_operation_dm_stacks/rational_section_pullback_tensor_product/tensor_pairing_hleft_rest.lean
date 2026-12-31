module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_power.module_pullback_type_unit
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_power.direct_image_pure_tensor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3_oplax_is_iso.module_inverse_image_tensor_pairing_rhs_transpose

public section

open CategoryTheory MonoidalCategory Opposite

namespace HodgeAtoms.Stack

universe w

/-- The adjunction computation in the left transpose of the module-pullback tensor pairing. -/
theorem tensorPairing_hleft_rest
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
    let G := CategoryTheory.Sheaf.moduleDirectImage ρ
    letI : G.LaxMonoidal := CategoryTheory.Sheaf.moduleDirectImageLaxMonoidal R S ρ
    let moduleAdj := CategoryTheory.Sheaf.modulePullbackDirectImageAdjunction R S ρ
    let U := SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf R) ⋙
      sheafCompose J (CategoryTheory.forget AddCommGrpCat.{w})
    let V := SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf S) ⋙
      sheafCompose K (CategoryTheory.forget AddCommGrpCat.{w})
    let bR := CategoryTheory.Sheaf.moduleTensorBilinearSheafMap R A B
    let bR' := CategoryTheory.Sheaf.moduleTensorBilinearSheafMap R
      (G.obj (F.obj A)) (G.obj (F.obj B))
    let bS := CategoryTheory.Sheaf.moduleTensorBilinearSheafMap S (F.obj A) (F.obj B)
    let μG := @Functor.LaxMonoidal.μ _ _ _ _ _ _ G
      (CategoryTheory.Sheaf.moduleDirectImageLaxMonoidal R S ρ) (F.obj A) (F.obj B)
    let pair := CartesianMonoidalCategory.lift g h
    let uP := CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ (A ⊗ B)
    letI : F.OplaxMonoidal := moduleAdj.leftAdjointOplaxMonoidal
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
    ((pair ≫ bR) ≫
        (adj.homEquiv (U.obj (A ⊗ B)) (V.obj (F.obj (A ⊗ B))) uP)) ≫
        ρ.geometric.R.map (V.map (Functor.OplaxMonoidal.δ F A B)) = shared := by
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
  have hunit :
      moduleAdj.unit.app (A ⊗ B) ≫ G.map (Functor.OplaxMonoidal.δ F A B) =
        (moduleAdj.unit.app A ⊗ₘ moduleAdj.unit.app B) ≫ μG := by
    have hδ : Functor.OplaxMonoidal.δ F A B =
        (moduleAdj.homEquiv (A ⊗ B) (F.obj A ⊗ F.obj B)).symm
          ((moduleAdj.unit.app A ⊗ₘ moduleAdj.unit.app B) ≫ μG) := by
      exact CategoryTheory.Adjunction.leftAdjointOplaxMonoidal_δ
        (adj := moduleAdj) A B
    rw [hδ]
    exact (moduleAdj.homEquiv (A ⊗ B) (F.obj A ⊗ F.obj B)).apply_symm_apply _
  let shared := pair ≫
    (U.map (moduleAdj.unit.app A) ⊗ₘ U.map (moduleAdj.unit.app B)) ≫
    (@Functor.LaxMonoidal.μ _ _ _ _ _ _ ρ.geometric.R instGeoRLax
      (V.obj (F.obj A)) (V.obj (F.obj B))) ≫
    ρ.geometric.R.map bS
  have hmapδ :
      (pair ≫ bR) ≫ U.map (moduleAdj.unit.app (A ⊗ B)) ≫
          ρ.geometric.R.map (V.map (Functor.OplaxMonoidal.δ F A B)) =
        (pair ≫ bR) ≫ U.map
          (moduleAdj.unit.app (A ⊗ B) ≫ G.map (Functor.OplaxMonoidal.δ F A B)) := by
    have hdir := directImage_under_map ρ (Functor.OplaxMonoidal.δ F A B)
    have hmap : U.map (moduleAdj.unit.app (A ⊗ B)) ≫
        U.map (G.map (Functor.OplaxMonoidal.δ F A B)) =
      U.map (moduleAdj.unit.app (A ⊗ B) ≫ G.map (Functor.OplaxMonoidal.δ F A B)) :=
      (U.map_comp _ _).symm
    rw [hdir]
    calc
      (pair ≫ bR) ≫ U.map (moduleAdj.unit.app (A ⊗ B)) ≫
          U.map (G.map (Functor.OplaxMonoidal.δ F A B)) =
        (pair ≫ bR) ≫
          (U.map (moduleAdj.unit.app (A ⊗ B)) ≫
            U.map (G.map (Functor.OplaxMonoidal.δ F A B))) := by
              simp only [Category.assoc]
      _ = (pair ≫ bR) ≫ U.map
          (moduleAdj.unit.app (A ⊗ B) ≫ G.map (Functor.OplaxMonoidal.δ F A B)) := by
            rw [hmap]
  rw [modulePullbackTypeUnit_adj R S ρ (A ⊗ B)]
  refine (Category.assoc (pair ≫ bR) (U.map (moduleAdj.unit.app (A ⊗ B)))
    (ρ.geometric.R.map (V.map (Functor.OplaxMonoidal.δ F A B)))).trans ?_
  refine hmapδ.trans ?_
  rw [hunit]
  trans pair ≫ (U.map (moduleAdj.unit.app A) ⊗ₘ U.map (moduleAdj.unit.app B)) ≫
    bR' ≫ U.map μG
  · rw [Functor.map_comp]
    refine (Category.assoc pair bR _).trans ?_
    refine (congrArg (fun k => pair ≫ k) (Category.assoc bR _ _).symm).trans ?_
    refine (congrArg (fun k => pair ≫ k ≫ U.map μG)
      (CategoryTheory.Sheaf.bilinearSheafMap_naturality R
        (moduleAdj.unit.app A) (moduleAdj.unit.app B))).trans ?_
    simp only [Category.assoc]
    rfl
  · refine (congrArg (fun k => pair ≫ (U.map (moduleAdj.unit.app A) ⊗ₘ
        U.map (moduleAdj.unit.app B)) ≫ k)
      (CategoryTheory.Sheaf.RingedToposMorphism.bilinearSheafMap_comp_directImageMu
        R S ρ (F.obj A) (F.obj B))).trans ?_
    rfl



end HodgeAtoms.Stack
