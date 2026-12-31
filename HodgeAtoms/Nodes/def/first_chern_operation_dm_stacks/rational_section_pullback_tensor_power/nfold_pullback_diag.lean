module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_power.nfold_pullback_iso
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_power.module_pullback_type_unit
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_power.direct_image_pure_tensor
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.GradedAlgebraPushforward.BilinearMultiplication
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorAssociatorSections

public section

open CategoryTheory Opposite MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

section AbstractStep

set_option backward.isDefEq.respectTransparency false

/-- Abstract inductive step for direct-image compatibility of diagonal pure tensor powers,
parameterized by an arbitrary target module sheaf `E` and abstract morphisms `f₁, f₂, f₃`
satisfying the lax-monoidal factorization `hMainMor` and inductive square `hPrev`. -/
private theorem nFoldDiagSheaf_directImage_step_of_factor
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [HasWeakSheafify K AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : Sheaf.RingedToposMorphism R S)
    (M : SheafOfModules.{w} (ringCatSheaf R))
    (E : SheafOfModules.{w} (ringCatSheaf S)) (n : ℕ)
    (f₁ : M ⟶ (Sheaf.moduleDirectImage φ).obj E)
    (f₂ : (TauCeti.SheafOfModules.nFoldSheafTensorPower R M (n + 1)).1 ⟶
      (Sheaf.moduleDirectImage φ).obj
        (TauCeti.SheafOfModules.nFoldSheafTensorPower S E (n + 1)).1)
    (f₃ : (TauCeti.SheafOfModules.nFoldSheafTensorPower R M (n + 2)).1 ⟶
      (Sheaf.moduleDirectImage φ).obj
        (TauCeti.SheafOfModules.nFoldSheafTensorPower S E (n + 2)).1)
    (hMainMor :
      let G := Sheaf.moduleDirectImage φ
      let prevR := (TauCeti.SheafOfModules.nFoldSheafTensorPower R M (n + 1)).1
      let prevS := (TauCeti.SheafOfModules.nFoldSheafTensorPower S E (n + 1)).1
      let tpS : TauCeti.SheafOfModules.tensorProduct S E prevS ≅ E ⊗ prevS :=
        (TauCeti.SheafOfModules.tensorProductIso S E prevS) ≪≫
          (E.tensorUnderlyingIso prevS).symm
      let tpR : TauCeti.SheafOfModules.tensorProduct R M prevR ≅ M ⊗ prevR :=
        (TauCeti.SheafOfModules.tensorProductIso R M prevR) ≪≫
          (M.tensorUnderlyingIso prevR).symm
      f₃ = tpR.hom ≫ (f₁ ⊗ₘ f₂) ≫
        Sheaf.moduleDirectImageLaxMonoidalMu φ E prevS ≫ G.map tpS.inv)
    (hPrev :
      nFoldDiagSheaf R M (n + 1) ≫
        (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
          sheafCompose J (CategoryTheory.forget AddCommGrpCat.{w})).map f₂ =
      (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
          sheafCompose J (CategoryTheory.forget AddCommGrpCat.{w})).map f₁ ≫
        φ.geometric.R.map (nFoldDiagSheaf S E (n + 1))) :
    nFoldDiagSheaf R M (n + 2) ≫
      (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
        sheafCompose J (CategoryTheory.forget AddCommGrpCat.{w})).map f₃ =
    (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
        sheafCompose J (CategoryTheory.forget AddCommGrpCat.{w})).map f₁ ≫
      φ.geometric.R.map (nFoldDiagSheaf S E (n + 2)) := by
  let : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : Limits.PreservesLimitsOfSize.{0, 0} φ.geometric.R :=
    φ.geometric.adj.rightAdjoint_preservesLimits
  let : Limits.PreservesFiniteProducts φ.geometric.R := inferInstance
  let : φ.geometric.R.Monoidal := Functor.Monoidal.ofChosenFiniteProducts φ.geometric.R
  let underR := SheafOfModules.toSheaf (ringCatSheaf R) ⋙
    sheafCompose J (CategoryTheory.forget AddCommGrpCat.{w})
  let underS := SheafOfModules.toSheaf (ringCatSheaf S) ⋙
    sheafCompose K (CategoryTheory.forget AddCommGrpCat.{w})
  let G := Sheaf.moduleDirectImage φ
  let prevR := (TauCeti.SheafOfModules.nFoldSheafTensorPower R M (n + 1)).1
  let prevS := (TauCeti.SheafOfModules.nFoldSheafTensorPower S E (n + 1)).1
  let tpS : TauCeti.SheafOfModules.tensorProduct S E prevS ≅ E ⊗ prevS :=
    (TauCeti.SheafOfModules.tensorProductIso S E prevS) ≪≫
      (E.tensorUnderlyingIso prevS).symm
  let tpR : TauCeti.SheafOfModules.tensorProduct R M prevR ≅ M ⊗ prevR :=
    (TauCeti.SheafOfModules.tensorProductIso R M prevR) ≪≫
      (M.tensorUnderlyingIso prevR).symm
  have hdiagS := nFoldDiagSheaf_succ_eq S E n
  have hLift :
      CartesianMonoidalCategory.lift (𝟙 (φ.geometric.R.obj (underS.obj E)))
          (φ.geometric.R.map (nFoldDiagSheaf S E (n + 1))) ≫
        Functor.LaxMonoidal.μ φ.geometric.R (underS.obj E) (underS.obj prevS) ≫
        φ.geometric.R.map (Sheaf.moduleTensorBilinearSheafMap S E prevS) ≫
        φ.geometric.R.map (underS.map tpS.inv) =
      φ.geometric.R.map (nFoldDiagSheaf S E (n + 2)) := by
    rw [← φ.geometric.R.map_id (underS.obj E),
      ← Category.assoc,
      Functor.Monoidal.lift_μ φ.geometric.R (𝟙 (underS.obj E)) (nFoldDiagSheaf S E (n + 1)),
      ← φ.geometric.R.map_comp, ← φ.geometric.R.map_comp, hdiagS]
  apply InducedCategory.hom_ext
  ext V x
  let : CommSemiring ↑((ringCatSheaf R).obj.obj V) :=
    inferInstanceAs (CommSemiring ↑(R.obj.obj V))
  let y : prevR.val.obj V :=
    (TauCeti.SheafOfModules.nFoldSheafTensorPower R M (n + 1)).2 V (fun _ => x)
  have hLHS1 :
      ((nFoldDiagSheaf R M (n + 2) ≫ underR.map f₃).hom.app V) x =
      ((G.map tpS.inv).val.app V).hom
        ((((TauCeti.SheafOfModules.tensorProductIso R M prevR).inv ≫ tpR.hom ≫ (f₁ ⊗ₘ f₂) ≫
          Sheaf.moduleDirectImageLaxMonoidalMu φ E prevS).val.app V).hom
          (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
            (M.val ⊗ prevR.val)).app' V
            (TensorProduct.tmul ((ringCatSheaf R).obj.obj V) x y))) := by
    let k₂ : TauCeti.SheafOfModules.tensorProduct R M prevR ⟶ G.obj (E ⊗ prevS) :=
      tpR.hom ≫ (f₁ ⊗ₘ f₂) ≫ Sheaf.moduleDirectImageLaxMonoidalMu φ E prevS
    have hMainMor' : f₃ = k₂ ≫ G.map tpS.inv := by
      dsimp only [TauCeti.SheafOfModules.nFoldSheafTensorPower]
      simpa only [k₂, Category.assoc] using hMainMor
    refine (congrArg (fun m => ((nFoldDiagSheaf R M (n + 2) ≫ underR.map m).hom.app V) x)
      hMainMor').trans ?_
    have hcomp :
        ∀ {A B D : SheafOfModules.{w} (ringCatSheaf R)}
          {T : Sheaf J (Type w)} (d : T ⟶ underR.obj A)
          (g : A ⟶ B) (h : B ⟶ D) (t : T.obj.obj V),
          ((d ≫ underR.map (g ≫ h)).hom.app V) t =
          (h.val.app V).hom ((g.val.app V).hom (d.hom.app V t)) :=
      fun d g h t =>
        (Stacks.Sheaves.GradedAlgebraPushforward.sheaf_comp_apply d (underR.map (g ≫ h)) V t).trans
          (Stacks.SheafOfModules.comp_val_app_apply g h V (d.hom.app V t))
    have hmod :
        ∀ {A B D : SheafOfModules.{w} (ringCatSheaf R)}
          (g : A ⟶ B) (h : B ⟶ D) (z : A.val.obj V),
          (h.val.app V).hom ((g.val.app V).hom z) = ((g ≫ h).val.app V).hom z :=
      fun g h z => (Stacks.SheafOfModules.comp_val_app_apply g h V z).symm
    refine (hcomp (nFoldDiagSheaf R M (n + 2)) k₂ (G.map tpS.inv) x).trans ?_
    rw [nFoldDiagSheaf_hom_app_apply R M (n + 2) V x,
      nFoldSheafTensorPower_succ_pureTensor_diag R M n V x]
    exact congrArg ((G.map tpS.inv).val.app V).hom
      (hmod (TauCeti.SheafOfModules.tensorProductIso R M prevR).inv k₂ _)
  have hLHS2 := moduleDirectImageLaxMonoidalMu_pureTensor R S φ f₁ f₂ V x y
  have hIHx : (f₂.val.app V).hom y =
      (φ.geometric.R.map (nFoldDiagSheaf S E (n + 1))).hom.app V ((f₁.val.app V).hom x) := by
    have h := diag_directImage_apply φ (nFoldDiagSheaf R M (n + 1))
      (nFoldDiagSheaf S E (n + 1)) f₁ f₂ hPrev V x
    rwa [nFoldDiagSheaf_hom_app_apply R M (n + 1) V x] at h
  have hPair :
      ((G.map tpS.inv).val.app V).hom
        (Sheaf.moduleDirectImageLaxMonoidalMuBilinearFun φ E prevS V
          ((f₁.val.app V).hom x) ((f₂.val.app V).hom y)) =
      ((CartesianMonoidalCategory.lift (𝟙 (φ.geometric.R.obj (underS.obj E)))
          (φ.geometric.R.map (nFoldDiagSheaf S E (n + 1))) ≫
        Functor.LaxMonoidal.μ φ.geometric.R (underS.obj E) (underS.obj prevS) ≫
        φ.geometric.R.map (Sheaf.moduleTensorBilinearSheafMap S E prevS) ≫
        φ.geometric.R.map (underS.map tpS.inv)).hom.app V)
        ((f₁.val.app V).hom x) := by
    rw [hIHx]
    exact directImage_bilinear_lift_apply φ tpS.inv
      (φ.geometric.R.map (nFoldDiagSheaf S E (n + 1))) V ((f₁.val.app V).hom x)
  refine hLHS1.trans ?_
  rw [hLHS2]
  refine hPair.trans ?_
  exact ConcreteCategory.congr_hom (CC := fun T => T)
    (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hLift) V)
    ((f₁.val.app V).hom x)

/-- Transport of the degree `n + 2` inductive step for an arbitrary left adjoint `F ⊣ G`,
keeping `F` opaque so reducing `nFoldSheafTensorPower _ (F.obj M) (n + 2)` never unfolds
`Sheaf.modulePullback`. -/
private theorem transport_nFold_succ_exists
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [HasWeakSheafify K AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : Sheaf.RingedToposMorphism R S)
    (F : SheafOfModules.{w} (ringCatSheaf R) ⥤ SheafOfModules.{w} (ringCatSheaf S))
    (adj : F ⊣ Sheaf.moduleDirectImage φ)
    (M : SheafOfModules.{w} (ringCatSheaf R)) (n : ℕ)
    (ψPrev : (TauCeti.SheafOfModules.nFoldSheafTensorPower S (F.obj M) (n + 1)).1 ≅
      F.obj (TauCeti.SheafOfModules.nFoldSheafTensorPower R M (n + 1)).1)
    (ψ : TauCeti.SheafOfModules.tensorProduct S (F.obj M)
          (TauCeti.SheafOfModules.nFoldSheafTensorPower S (F.obj M) (n + 1)).1 ≅
        F.obj (TauCeti.SheafOfModules.tensorProduct R M
          (TauCeti.SheafOfModules.nFoldSheafTensorPower R M (n + 1)).1))
    (hMainMor :
      let G := Sheaf.moduleDirectImage φ
      let prevR := (TauCeti.SheafOfModules.nFoldSheafTensorPower R M (n + 1)).1
      let prevS := (TauCeti.SheafOfModules.nFoldSheafTensorPower S (F.obj M) (n + 1)).1
      let tpS : TauCeti.SheafOfModules.tensorProduct S (F.obj M) prevS ≅ F.obj M ⊗ prevS :=
        (TauCeti.SheafOfModules.tensorProductIso S (F.obj M) prevS) ≪≫
          ((F.obj M).tensorUnderlyingIso prevS).symm
      let tpR : TauCeti.SheafOfModules.tensorProduct R M prevR ≅ M ⊗ prevR :=
        (TauCeti.SheafOfModules.tensorProductIso R M prevR) ≪≫
          (M.tensorUnderlyingIso prevR).symm
      adj.unit.app (TauCeti.SheafOfModules.tensorProduct R M prevR) ≫ G.map ψ.inv =
      tpR.hom ≫
        (adj.unit.app M ⊗ₘ (adj.unit.app prevR ≫ G.map ψPrev.inv)) ≫
        Sheaf.moduleDirectImageLaxMonoidalMu φ (F.obj M) prevS ≫
        G.map tpS.inv)
    (hψPrev :
      nFoldDiagSheaf R M (n + 1) ≫
        (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
          sheafCompose J (CategoryTheory.forget AddCommGrpCat.{w})).map
          (adj.unit.app (TauCeti.SheafOfModules.nFoldSheafTensorPower R M (n + 1)).1 ≫
            (Sheaf.moduleDirectImage φ).map ψPrev.inv) =
      (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
          sheafCompose J (CategoryTheory.forget AddCommGrpCat.{w})).map
          (adj.unit.app M) ≫
        φ.geometric.R.map (nFoldDiagSheaf S (F.obj M) (n + 1))) :
    ∃ ψ' : (TauCeti.SheafOfModules.nFoldSheafTensorPower S (F.obj M) (n + 2)).1 ≅
          F.obj (TauCeti.SheafOfModules.nFoldSheafTensorPower R M (n + 2)).1,
      nFoldDiagSheaf R M (n + 2) ≫
        (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
          sheafCompose J (CategoryTheory.forget AddCommGrpCat.{w})).map
          (adj.unit.app (TauCeti.SheafOfModules.nFoldSheafTensorPower R M (n + 2)).1 ≫
            (Sheaf.moduleDirectImage φ).map ψ'.inv) =
      (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
          sheafCompose J (CategoryTheory.forget AddCommGrpCat.{w})).map (adj.unit.app M) ≫
        φ.geometric.R.map (nFoldDiagSheaf S (F.obj M) (n + 2)) :=
  ⟨ψ, nFoldDiagSheaf_directImage_step_of_factor R S φ M (F.obj M) n
    (adj.unit.app M)
    (adj.unit.app (TauCeti.SheafOfModules.nFoldSheafTensorPower R M (n + 1)).1 ≫
      (Sheaf.moduleDirectImage φ).map ψPrev.inv)
    (adj.unit.app (TauCeti.SheafOfModules.nFoldSheafTensorPower R M (n + 2)).1 ≫
      (Sheaf.moduleDirectImage φ).map ψ.inv)
    hMainMor hψPrev⟩

end AbstractStep

section IrreducibleDiag

set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] SheafOfModules.pullback SheafOfModules.pushforward
  Sheaf.moduleInverseImage

/-- Degree-zero case of `exists_nFoldPullbackIso_diag_directImage`. -/
private theorem exists_nFoldPullbackIso_diag_directImage_zero
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [HasWeakSheafify K AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : Sheaf.RingedToposMorphism R S)
    (M : SheafOfModules.{w} (ringCatSheaf R)) :
    let underR := SheafOfModules.toSheaf (ringCatSheaf R) ⋙
      sheafCompose J (CategoryTheory.forget AddCommGrpCat.{w})
    let F := Sheaf.modulePullback R S φ
    let G := Sheaf.moduleDirectImage φ
    let adj := Sheaf.modulePullbackDirectImageAdjunction R S φ
    ∃ ψ : (TauCeti.SheafOfModules.nFoldSheafTensorPower S (F.obj M) 0).1 ≅
          F.obj (TauCeti.SheafOfModules.nFoldSheafTensorPower R M 0).1,
      nFoldDiagSheaf R M 0 ≫
        underR.map (adj.unit.app (TauCeti.SheafOfModules.nFoldSheafTensorPower R M 0).1 ≫
          G.map ψ.inv) =
      underR.map (adj.unit.app M) ≫
        φ.geometric.R.map (nFoldDiagSheaf S (F.obj M) 0) := by
  dsimp only
  let : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : Limits.PreservesLimitsOfSize.{0, 0} φ.geometric.R :=
    φ.geometric.adj.rightAdjoint_preservesLimits
  let : Limits.PreservesFiniteProducts φ.geometric.R := inferInstance
  let : φ.geometric.R.Monoidal := Functor.Monoidal.ofChosenFiniteProducts φ.geometric.R
  let underR := SheafOfModules.toSheaf (ringCatSheaf R) ⋙
    sheafCompose J (CategoryTheory.forget AddCommGrpCat.{w})
  let underS := SheafOfModules.toSheaf (ringCatSheaf S) ⋙
    sheafCompose K (CategoryTheory.forget AddCommGrpCat.{w})
  let F := Sheaf.modulePullback R S φ
  let G := Sheaf.moduleDirectImage φ
  let adj := Sheaf.modulePullbackDirectImageAdjunction R S φ
  obtain ⟨ε, hε⟩ := exists_modulePullbackUnitIso R S φ
  refine ⟨ε, ?_⟩
  let oneS : 𝟙_ (Sheaf K (Type w)) ⟶ underS.obj (𝟙_ (SheafOfModules.{w} (ringCatSheaf S))) :=
    ObjectProperty.homMk
      { app := fun U => TypeCat.ofHom fun _ => (1 : (ringCatSheaf S).obj.obj U)
        naturality := fun U V f => by
          ext _
          exact (map_one ((ringCatSheaf S).obj.map f).hom).symm }
  have hdiag0 : nFoldDiagSheaf S (F.obj M) 0 =
      CartesianMonoidalCategory.toUnit (underS.obj (F.obj M)) ≫ oneS := by
    apply InducedCategory.hom_ext
    ext U x
    exact (nFoldDiagSheaf_hom_app_apply S (F.obj M) 0 U x).trans rfl
  have htoUnit {T : Sheaf J (Type w)}
      (h : T ⟶ φ.geometric.R.obj (underS.obj (F.obj M))) :
      h ≫ φ.geometric.R.map (CartesianMonoidalCategory.toUnit (underS.obj (F.obj M))) =
      CartesianMonoidalCategory.toUnit T ≫ Functor.LaxMonoidal.ε φ.geometric.R := by
    rw [← Category.comp_id (h ≫ _), ← Functor.Monoidal.η_ε φ.geometric.R, ← Category.assoc]
    exact congrArg (· ≫ Functor.LaxMonoidal.ε φ.geometric.R) (Subsingleton.elim _ _)
  have hRHS :
      (show underR.obj M ⟶ φ.geometric.R.obj (underS.obj (F.obj M)) from
        underR.map (adj.unit.app M)) ≫
      φ.geometric.R.map (nFoldDiagSheaf S (F.obj M) 0) =
      CartesianMonoidalCategory.toUnit (underR.obj M) ≫
        (Functor.LaxMonoidal.ε φ.geometric.R ≫ φ.geometric.R.map oneS) := by
    have h1 : φ.geometric.R.map (nFoldDiagSheaf S (F.obj M) 0) =
        φ.geometric.R.map (CartesianMonoidalCategory.toUnit (underS.obj (F.obj M))) ≫
          φ.geometric.R.map oneS := by
      rw [hdiag0, φ.geometric.R.map_comp]
    rw [h1, ← Category.assoc, htoUnit _, Category.assoc]
  have hLHSε :
      nFoldDiagSheaf R M 0 ≫
        underR.map (adj.unit.app (TauCeti.SheafOfModules.nFoldSheafTensorPower R M 0).1 ≫
          G.map ε.inv) =
      nFoldDiagSheaf R M 0 ≫ underR.map (Sheaf.moduleDirectImageLaxMonoidalEpsilon φ) :=
    congrArg (fun m : 𝟙_ (SheafOfModules.{w} (ringCatSheaf R)) ⟶
        G.obj (𝟙_ (SheafOfModules.{w} (ringCatSheaf S))) =>
      nFoldDiagSheaf R M 0 ≫ underR.map m) hε
  refine hLHSε.trans (Eq.trans ?_ hRHS.symm)
  apply InducedCategory.hom_ext
  ext V x
  have hLHS0 :
      ((nFoldDiagSheaf R M 0 ≫
        underR.map (Sheaf.moduleDirectImageLaxMonoidalEpsilon φ)).hom.app V) x =
      ((Sheaf.moduleDirectImageLaxMonoidalEpsilon φ).val.app V).hom
        (1 : (ringCatSheaf R).obj.obj V) := by
    change ((Sheaf.moduleDirectImageLaxMonoidalEpsilon φ).val.app V).hom
      ((nFoldDiagSheaf R M 0).hom.app V x) = _
    rw [nFoldDiagSheaf_hom_app_apply]
    rfl
  exact hLHS0.trans (moduleDirectImageLaxMonoidalEpsilon_one R S φ V)

/-- Degree-one case of `exists_nFoldPullbackIso_diag_directImage`. -/
private theorem exists_nFoldPullbackIso_diag_directImage_one
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [HasWeakSheafify K AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : Sheaf.RingedToposMorphism R S)
    (M : SheafOfModules.{w} (ringCatSheaf R)) :
    let underR := SheafOfModules.toSheaf (ringCatSheaf R) ⋙
      sheafCompose J (CategoryTheory.forget AddCommGrpCat.{w})
    let F := Sheaf.modulePullback R S φ
    let G := Sheaf.moduleDirectImage φ
    let adj := Sheaf.modulePullbackDirectImageAdjunction R S φ
    ∃ ψ : (TauCeti.SheafOfModules.nFoldSheafTensorPower S (F.obj M) 1).1 ≅
          F.obj (TauCeti.SheafOfModules.nFoldSheafTensorPower R M 1).1,
      nFoldDiagSheaf R M 1 ≫
        underR.map (adj.unit.app (TauCeti.SheafOfModules.nFoldSheafTensorPower R M 1).1 ≫
          G.map ψ.inv) =
      underR.map (adj.unit.app M) ≫
        φ.geometric.R.map (nFoldDiagSheaf S (F.obj M) 1) := by
  dsimp only
  let underR := SheafOfModules.toSheaf (ringCatSheaf R) ⋙
    sheafCompose J (CategoryTheory.forget AddCommGrpCat.{w})
  let F := Sheaf.modulePullback R S φ
  let adj := Sheaf.modulePullbackDirectImageAdjunction R S φ
  refine ⟨Iso.refl _, ?_⟩
  have h1 := adj_unit_comp_refl adj M
  rw [nFoldDiagSheaf_one R M, nFoldDiagSheaf_one S (F.obj M), φ.geometric.R.map_id,
    Category.id_comp]
  exact (congrArg (fun m => underR.map m) h1).trans (Category.comp_id _).symm

/-- Inductive step `n + 1 → n + 2` of `exists_nFoldPullbackIso_diag_directImage`. -/
private theorem exists_nFoldPullbackIso_diag_directImage_step
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [HasWeakSheafify K AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : Sheaf.RingedToposMorphism R S)
    (M : SheafOfModules.{w} (ringCatSheaf R)) (n : ℕ)
    (ψPrev : (TauCeti.SheafOfModules.nFoldSheafTensorPower S
        ((Sheaf.modulePullback R S φ).obj M) (n + 1)).1 ≅
      (Sheaf.modulePullback R S φ).obj
        (TauCeti.SheafOfModules.nFoldSheafTensorPower R M (n + 1)).1)
    (hψPrev :
      nFoldDiagSheaf R M (n + 1) ≫
        (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
          sheafCompose J (CategoryTheory.forget AddCommGrpCat.{w})).map
          ((Sheaf.modulePullbackDirectImageAdjunction R S φ).unit.app
              (TauCeti.SheafOfModules.nFoldSheafTensorPower R M (n + 1)).1 ≫
            (Sheaf.moduleDirectImage φ).map ψPrev.inv) =
      (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
          sheafCompose J (CategoryTheory.forget AddCommGrpCat.{w})).map
          ((Sheaf.modulePullbackDirectImageAdjunction R S φ).unit.app M) ≫
        φ.geometric.R.map (nFoldDiagSheaf S ((Sheaf.modulePullback R S φ).obj M) (n + 1))) :
    let underR := SheafOfModules.toSheaf (ringCatSheaf R) ⋙
      sheafCompose J (CategoryTheory.forget AddCommGrpCat.{w})
    let F := Sheaf.modulePullback R S φ
    let G := Sheaf.moduleDirectImage φ
    let adj := Sheaf.modulePullbackDirectImageAdjunction R S φ
    ∃ ψ : (TauCeti.SheafOfModules.nFoldSheafTensorPower S (F.obj M) (n + 2)).1 ≅
          F.obj (TauCeti.SheafOfModules.nFoldSheafTensorPower R M (n + 2)).1,
      nFoldDiagSheaf R M (n + 2) ≫
        underR.map (adj.unit.app (TauCeti.SheafOfModules.nFoldSheafTensorPower R M (n + 2)).1 ≫
          G.map ψ.inv) =
      underR.map (adj.unit.app M) ≫
        φ.geometric.R.map (nFoldDiagSheaf S (F.obj M) (n + 2)) := by
  dsimp only
  let F := Sheaf.modulePullback R S φ
  let G := Sheaf.moduleDirectImage φ
  let adj := Sheaf.modulePullbackDirectImageAdjunction R S φ
  let prevR := (TauCeti.SheafOfModules.nFoldSheafTensorPower R M (n + 1)).1
  let prevS := (TauCeti.SheafOfModules.nFoldSheafTensorPower S (F.obj M) (n + 1)).1
  obtain ⟨ψ, hMainMor⟩ := exists_nFoldPullbackStepIso R S φ M prevR prevS ψPrev
  exact transport_nFold_succ_exists R S φ (Sheaf.modulePullback R S φ)
    (Sheaf.modulePullbackDirectImageAdjunction R S φ) M n ψPrev ψ hMainMor hψPrev

/-- Direct-image compatibility of an isomorphism `(nFold S (F M) k).1 ≅ F((nFold R M k).1)`
with diagonal pure tensor powers, proved by two-step induction on `k`. -/
private theorem exists_nFoldPullbackIso_diag_directImage
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [HasWeakSheafify K AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : Sheaf.RingedToposMorphism R S)
    (M : SheafOfModules.{w} (ringCatSheaf R)) (k : ℕ) :
    let underR := SheafOfModules.toSheaf (ringCatSheaf R) ⋙
      sheafCompose J (CategoryTheory.forget AddCommGrpCat.{w})
    let F := Sheaf.modulePullback R S φ
    let G := Sheaf.moduleDirectImage φ
    let adj := Sheaf.modulePullbackDirectImageAdjunction R S φ
    ∃ ψ : (TauCeti.SheafOfModules.nFoldSheafTensorPower S (F.obj M) k).1 ≅
          F.obj (TauCeti.SheafOfModules.nFoldSheafTensorPower R M k).1,
      nFoldDiagSheaf R M k ≫
        underR.map (adj.unit.app (TauCeti.SheafOfModules.nFoldSheafTensorPower R M k).1 ≫
          G.map ψ.inv) =
      underR.map (adj.unit.app M) ≫
        φ.geometric.R.map (nFoldDiagSheaf S (F.obj M) k) := by
  induction k using Nat.twoStepInduction with
  | zero => exact exists_nFoldPullbackIso_diag_directImage_zero R S φ M
  | one => exact exists_nFoldPullbackIso_diag_directImage_one R S φ M
  | more n _ ih =>
      rcases ih with ⟨ψPrev, hψPrev⟩
      exact exists_nFoldPullbackIso_diag_directImage_step R S φ M n ψPrev hψPrev

/-- Existence of a pullback-tensor-power comparison isomorphism compatible with
`Sheaf.modulePullbackUnitUnderlyingMap`, diagonal pure tensor powers, precomposed sheaf maps, and
postcomposed module morphisms. -/
theorem exists_nFoldPullbackIso_diag_pullbackUnit_comp
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [HasWeakSheafify K AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : Sheaf.RingedToposMorphism R S)
    (M : SheafOfModules.{w} (ringCatSheaf R)) (k : ℕ) :
    let underR := SheafOfModules.toSheaf (ringCatSheaf R) ⋙
      sheafCompose J (CategoryTheory.forget AddCommGrpCat.{w})
    let underS := SheafOfModules.toSheaf (ringCatSheaf S) ⋙
      sheafCompose K (CategoryTheory.forget AddCommGrpCat.{w})
    let F := Sheaf.modulePullback R S φ
    ∃ ψ : (TauCeti.SheafOfModules.nFoldSheafTensorPower S (F.obj M) k).1 ≅
          F.obj (TauCeti.SheafOfModules.nFoldSheafTensorPower R M k).1,
      ∀ {T : Sheaf J (Type w)} (g : T ⟶ underR.obj M)
        {P' : SheafOfModules.{w} (ringCatSheaf R)}
        (θ : (TauCeti.SheafOfModules.nFoldSheafTensorPower R M k).1 ⟶ P'),
        φ.geometric.L.map (g ≫ nFoldDiagSheaf R M k ≫ underR.map θ) ≫
          Sheaf.modulePullbackUnitUnderlyingMap φ P' =
        φ.geometric.L.map g ≫ Sheaf.modulePullbackUnitUnderlyingMap φ M ≫
          nFoldDiagSheaf S (F.obj M) k ≫
          underS.map (ψ.hom ≫ F.map θ) := by
  dsimp only
  let underR := SheafOfModules.toSheaf (ringCatSheaf R) ⋙
    sheafCompose J (CategoryTheory.forget AddCommGrpCat.{w})
  let underS := SheafOfModules.toSheaf (ringCatSheaf S) ⋙
    sheafCompose K (CategoryTheory.forget AddCommGrpCat.{w})
  let F := Sheaf.modulePullback R S φ
  obtain ⟨ψ, hdir⟩ := exists_nFoldPullbackIso_diag_directImage R S φ M k
  have hinv :
      φ.geometric.L.map (nFoldDiagSheaf R M k) ≫
        Sheaf.modulePullbackUnitUnderlyingMap φ (TauCeti.SheafOfModules.nFoldSheafTensorPower R M k).1 ≫
        underS.map ψ.inv =
      Sheaf.modulePullbackUnitUnderlyingMap φ M ≫ nFoldDiagSheaf S (F.obj M) k := by
    apply (φ.geometric.adj.homEquiv _ _).injective
    rw [← Category.assoc (φ.geometric.L.map (nFoldDiagSheaf R M k)),
      Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_left,
      Adjunction.homEquiv_naturality_right,
      modulePullbackTypeUnit_adj R S φ (TauCeti.SheafOfModules.nFoldSheafTensorPower R M k).1,
      modulePullbackTypeUnit_adj R S φ M,
      directImage_under_map φ ψ.inv, Category.assoc, ← underR.map_comp]
    exact hdir
  have hunit :
      φ.geometric.L.map (nFoldDiagSheaf R M k) ≫
        Sheaf.modulePullbackUnitUnderlyingMap φ (TauCeti.SheafOfModules.nFoldSheafTensorPower R M k).1 =
      Sheaf.modulePullbackUnitUnderlyingMap φ M ≫ nFoldDiagSheaf S (F.obj M) k ≫ underS.map ψ.hom := by
    calc φ.geometric.L.map (nFoldDiagSheaf R M k) ≫
          Sheaf.modulePullbackUnitUnderlyingMap φ (TauCeti.SheafOfModules.nFoldSheafTensorPower R M k).1
        = (φ.geometric.L.map (nFoldDiagSheaf R M k) ≫
            Sheaf.modulePullbackUnitUnderlyingMap φ (TauCeti.SheafOfModules.nFoldSheafTensorPower R M k).1 ≫
            underS.map ψ.inv) ≫ underS.map ψ.hom := by
          rw [Category.assoc, Category.assoc, ← underS.map_comp, Iso.inv_hom_id, underS.map_id,
            Category.comp_id]
      _ = (Sheaf.modulePullbackUnitUnderlyingMap φ M ≫ nFoldDiagSheaf S (F.obj M) k) ≫
            underS.map ψ.hom := by
          rw [hinv]
      _ = Sheaf.modulePullbackUnitUnderlyingMap φ M ≫ nFoldDiagSheaf S (F.obj M) k ≫
            underS.map ψ.hom := Category.assoc _ _ _
  refine ⟨ψ, fun {T} g {P'} θ => ?_⟩
  calc φ.geometric.L.map (g ≫ nFoldDiagSheaf R M k ≫ underR.map θ) ≫
        Sheaf.modulePullbackUnitUnderlyingMap φ _
      = φ.geometric.L.map g ≫ φ.geometric.L.map (nFoldDiagSheaf R M k) ≫
          (φ.geometric.L.map (underR.map θ) ≫ Sheaf.modulePullbackUnitUnderlyingMap φ _) := by
        rw [φ.geometric.L.map_comp, φ.geometric.L.map_comp, Category.assoc, Category.assoc]
    _ = φ.geometric.L.map g ≫
          (φ.geometric.L.map (nFoldDiagSheaf R M k) ≫
            Sheaf.modulePullbackUnitUnderlyingMap φ (TauCeti.SheafOfModules.nFoldSheafTensorPower R M k).1) ≫
          underS.map (F.map θ) := by
        rw [modulePullbackTypeUnit_nat R S φ θ, Category.assoc]
    _ = φ.geometric.L.map g ≫ Sheaf.modulePullbackUnitUnderlyingMap φ M ≫
          nFoldDiagSheaf S (F.obj M) k ≫
          underS.map (ψ.hom ≫ F.map θ) := by
        rw [hunit, underS.map_comp]
        simp only [Category.assoc]

end IrreducibleDiag

end HodgeAtoms.Stack
