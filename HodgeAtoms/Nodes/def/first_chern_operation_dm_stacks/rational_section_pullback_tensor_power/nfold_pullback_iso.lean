module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ringed_space_module_symmetric_power.tensor_sheaf_components.n_fold_sheaf_tensor_power
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.nfold_pure_tensor_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3_oplax_is_iso

public section

open CategoryTheory Opposite MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

/-- The diagonal pure-tensor-power morphism of underlying sheaves of types from `|M|` to
`|(nFoldSheafTensorPower R M k).1|`. -/
noncomputable def nFoldDiagSheaf
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w})
    (M : SheafOfModules.{w} (ringCatSheaf R)) (k : ℕ) :
    (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
        sheafCompose J (CategoryTheory.forget AddCommGrpCat.{w})).obj M ⟶
      (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
        sheafCompose J (CategoryTheory.forget AddCommGrpCat.{w})).obj
          (TauCeti.SheafOfModules.nFoldSheafTensorPower R M k).1 :=
  ObjectProperty.homMk
    { app := fun U => TypeCat.ofHom fun x =>
        (TauCeti.SheafOfModules.nFoldSheafTensorPower R M k).2 U (fun _ => x)
      naturality := fun U V f => by
        ext x
        exact (nFoldSheafTensorPower_pureTensor_map R M k f (fun _ => x)).symm }

/-- Sectionwise formula for `nFoldDiagSheaf`. -/
theorem nFoldDiagSheaf_hom_app_apply
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w})
    (M : SheafOfModules.{w} (ringCatSheaf R)) (k : ℕ) (U : Cᵒᵖ) (x : M.val.obj U) :
    (nFoldDiagSheaf R M k).hom.app U x =
      (TauCeti.SheafOfModules.nFoldSheafTensorPower R M k).2 U (fun _ => x) := by
  rfl

/-- In degree `1`, `nFoldDiagSheaf` is the identity morphism on the underlying sheaf of types. -/
theorem nFoldDiagSheaf_one
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w})
    (M : SheafOfModules.{w} (ringCatSheaf R)) :
    nFoldDiagSheaf R M 1 =
      𝟙 ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
        sheafCompose J (CategoryTheory.forget AddCommGrpCat.{w})).obj M) := by
  apply InducedCategory.hom_ext
  ext V x
  rfl

/-- Abstract monoidal mate step: for an adjunction `adj : F ⊣ G` between monoidal categories,
commuting `adj.unit` past the inverse of a composite isomorphism
`tpS ≪≫ (Iso.refl (F.obj A) ⊗ᵢ e) ≪≫ μIso ≪≫ F.mapIso tpR.symm`. -/
private theorem adj_unit_comp_monoidal_step
    {C₁ C₂ : Type*} [Category C₁] [Category C₂]
    [MonoidalCategory C₁] [MonoidalCategory C₂]
    {F : C₁ ⥤ C₂} {G : C₂ ⥤ C₁} (adj : F ⊣ G)
    {A B P : C₁} {B' Q : C₂}
    (tpR : P ≅ A ⊗ B) (tpS : Q ≅ F.obj A ⊗ B') (e : B' ≅ F.obj B)
    (μIso : F.obj A ⊗ F.obj B ≅ F.obj (A ⊗ B))
    (μG₁ : G.obj (F.obj A) ⊗ G.obj (F.obj B) ⟶ G.obj (F.obj A ⊗ F.obj B))
    (μG₂ : G.obj (F.obj A) ⊗ G.obj B' ⟶ G.obj (F.obj A ⊗ B'))
    (hμ : adj.unit.app (A ⊗ B) ≫ G.map μIso.inv = (adj.unit.app A ⊗ₘ adj.unit.app B) ≫ μG₁)
    (hμnat : μG₁ ≫ G.map (𝟙 (F.obj A) ⊗ₘ e.inv) = (𝟙 (G.obj (F.obj A)) ⊗ₘ G.map e.inv) ≫ μG₂) :
    adj.unit.app P ≫
      G.map (tpS ≪≫ (Iso.refl (F.obj A) ⊗ᵢ e) ≪≫ μIso ≪≫ F.mapIso tpR.symm).inv =
    tpR.hom ≫ (adj.unit.app A ⊗ₘ (adj.unit.app B ≫ G.map e.inv)) ≫ μG₂ ≫ G.map tpS.inv := by
  simp only [Iso.trans_inv, Functor.mapIso_inv, Iso.symm_inv, MonoidalCategory.tensorIso_inv,
    Iso.refl_inv, Functor.map_comp, ← Category.assoc]
  have hnatR : adj.unit.app P ≫ G.map (F.map tpR.hom) = tpR.hom ≫ adj.unit.app (A ⊗ B) := by
    have h := adj.unit.naturality tpR.hom
    simpa only [Functor.id_map, Functor.comp_map] using h.symm
  rw [hnatR, Category.assoc tpR.hom, hμ]
  simp only [Category.assoc]
  rw [← Category.assoc μG₁, hμnat]
  simp only [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom_assoc]
  have hA : adj.unit.app A ≫ 𝟙 (G.obj (F.obj A)) = adj.unit.app A := Category.comp_id _
  rw [hA]

section IrreducibleAdj

attribute [local irreducible] SheafOfModules.pullback SheafOfModules.pushforward
  Sheaf.moduleDirectImage Sheaf.moduleInverseImage

/-- Existence of a unit comparison isomorphism `𝟙_ ≅ F(𝟙_)` whose inverse transposes under
`modulePullbackDirectImageAdjunction` to `moduleDirectImageLaxMonoidalEpsilon φ`. -/
theorem exists_modulePullbackUnitIso
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [HasWeakSheafify K AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : Sheaf.RingedToposMorphism R S) :
    ∃ ε : 𝟙_ (SheafOfModules.{w} (ringCatSheaf S)) ≅
          (Sheaf.modulePullback R S φ).obj (𝟙_ (SheafOfModules.{w} (ringCatSheaf R))),
      (Sheaf.modulePullbackDirectImageAdjunction R S φ).unit.app
          (𝟙_ (SheafOfModules.{w} (ringCatSheaf R))) ≫
        (Sheaf.moduleDirectImage φ).map ε.inv =
      Sheaf.moduleDirectImageLaxMonoidalEpsilon φ := by
  let : (Sheaf.moduleDirectImage φ).LaxMonoidal := Sheaf.moduleDirectImageLaxMonoidal R S φ
  let adj := Sheaf.modulePullbackDirectImageAdjunction R S φ
  have : IsIso adj.leftAdjointOplaxMonoidal.η :=
    (Sheaf.modulePullbackOplaxMonoidalIsIso R S φ).1
  refine ⟨(asIso adj.leftAdjointOplaxMonoidal.η).symm, ?_⟩
  rw [Iso.symm_inv, asIso_hom, Adjunction.leftAdjointOplaxMonoidal_η]
  exact (adj.homEquiv (𝟙_ _) (𝟙_ _)).apply_symm_apply _

/-- Existence of a tensor comparison isomorphism `F(M) ⊗ F(N) ≅ F(M ⊗ N)` whose inverse
transposes under `modulePullbackDirectImageAdjunction` to `moduleDirectImageLaxMonoidalMu`. -/
private theorem exists_modulePullbackTensorIso
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [HasWeakSheafify K AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : Sheaf.RingedToposMorphism R S)
    (M N : SheafOfModules.{w} (ringCatSheaf R)) :
    ∃ μ : (Sheaf.modulePullback R S φ).obj M ⊗ (Sheaf.modulePullback R S φ).obj N ≅
          (Sheaf.modulePullback R S φ).obj (M ⊗ N),
      (Sheaf.modulePullbackDirectImageAdjunction R S φ).unit.app (M ⊗ N) ≫
        (Sheaf.moduleDirectImage φ).map μ.inv =
      ((Sheaf.modulePullbackDirectImageAdjunction R S φ).unit.app M ⊗ₘ
        (Sheaf.modulePullbackDirectImageAdjunction R S φ).unit.app N) ≫
        Sheaf.moduleDirectImageLaxMonoidalMu φ
          ((Sheaf.modulePullback R S φ).obj M) ((Sheaf.modulePullback R S φ).obj N) := by
  let : (Sheaf.moduleDirectImage φ).LaxMonoidal := Sheaf.moduleDirectImageLaxMonoidal R S φ
  let adj := Sheaf.modulePullbackDirectImageAdjunction R S φ
  have : IsIso (adj.leftAdjointOplaxMonoidal.δ M N) :=
    (Sheaf.modulePullbackOplaxMonoidalIsIso R S φ).2 M N
  refine ⟨(asIso (adj.leftAdjointOplaxMonoidal.δ M N)).symm, ?_⟩
  rw [Iso.symm_inv, asIso_hom, Adjunction.leftAdjointOplaxMonoidal_δ]
  exact (adj.homEquiv (M ⊗ N) _).apply_symm_apply _

/-- Inductive step for building a pullback-tensor-power comparison isomorphism from an
existing isomorphism `ψPrev : prevS ≅ F(prevR)` together with its adjunction-mate formula. -/
theorem exists_nFoldPullbackStepIso
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [HasWeakSheafify K AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : Sheaf.RingedToposMorphism R S)
    (M prevR : SheafOfModules.{w} (ringCatSheaf R))
    (prevS : SheafOfModules.{w} (ringCatSheaf S))
    (ψPrev : prevS ≅ (Sheaf.modulePullback R S φ).obj prevR) :
    let F := Sheaf.modulePullback R S φ
    let G := Sheaf.moduleDirectImage φ
    let adj := Sheaf.modulePullbackDirectImageAdjunction R S φ
    let tpS : TauCeti.SheafOfModules.tensorProduct S (F.obj M) prevS ≅ F.obj M ⊗ prevS :=
      (TauCeti.SheafOfModules.tensorProductIso S (F.obj M) prevS) ≪≫
        ((F.obj M).tensorUnderlyingIso prevS).symm
    let tpR : TauCeti.SheafOfModules.tensorProduct R M prevR ≅ M ⊗ prevR :=
      (TauCeti.SheafOfModules.tensorProductIso R M prevR) ≪≫
        (M.tensorUnderlyingIso prevR).symm
    ∃ ψ : TauCeti.SheafOfModules.tensorProduct S (F.obj M) prevS ≅
          F.obj (TauCeti.SheafOfModules.tensorProduct R M prevR),
      adj.unit.app (TauCeti.SheafOfModules.tensorProduct R M prevR) ≫ G.map ψ.inv =
      tpR.hom ≫
        (adj.unit.app M ⊗ₘ (adj.unit.app prevR ≫ G.map ψPrev.inv)) ≫
        Sheaf.moduleDirectImageLaxMonoidalMu φ (F.obj M) prevS ≫
        G.map tpS.inv := by
  dsimp only
  let F := Sheaf.modulePullback R S φ
  let G := Sheaf.moduleDirectImage φ
  let adj := Sheaf.modulePullbackDirectImageAdjunction R S φ
  let tpS : TauCeti.SheafOfModules.tensorProduct S (F.obj M) prevS ≅ F.obj M ⊗ prevS :=
    (TauCeti.SheafOfModules.tensorProductIso S (F.obj M) prevS) ≪≫
      ((F.obj M).tensorUnderlyingIso prevS).symm
  let tpR : TauCeti.SheafOfModules.tensorProduct R M prevR ≅ M ⊗ prevR :=
    (TauCeti.SheafOfModules.tensorProductIso R M prevR) ≪≫
      (M.tensorUnderlyingIso prevR).symm
  obtain ⟨μIso, hμ⟩ := exists_modulePullbackTensorIso R S φ M prevR
  refine ⟨tpS ≪≫ (Iso.refl (F.obj M) ⊗ᵢ ψPrev) ≪≫ μIso ≪≫ F.mapIso tpR.symm, ?_⟩
  have hμnat :
      Sheaf.moduleDirectImageLaxMonoidalMu φ (F.obj M) (F.obj prevR) ≫
        G.map (𝟙 (F.obj M) ⊗ₘ ψPrev.inv) =
      (𝟙 (G.obj (F.obj M)) ⊗ₘ G.map ψPrev.inv) ≫
        Sheaf.moduleDirectImageLaxMonoidalMu φ (F.obj M) prevS := by
    have h := Sheaf.moduleDirectImageLaxMonoidalMuNaturality φ (𝟙 (F.obj M)) ψPrev.inv
    rw [G.map_id] at h
    exact h.symm
  exact adj_unit_comp_monoidal_step adj tpR tpS ψPrev μIso
    (Sheaf.moduleDirectImageLaxMonoidalMu φ (F.obj M) (F.obj prevR))
    (Sheaf.moduleDirectImageLaxMonoidalMu φ (F.obj M) prevS) hμ hμnat

end IrreducibleAdj

end HodgeAtoms.Stack
