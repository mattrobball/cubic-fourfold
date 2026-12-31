module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.conormal_iso
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map.square_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_difference_flat_conormal_iso
import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.action_squares
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
import TauCeti.AlgebraicGeometry.IdealSheaf.Module
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Scheme.Modules Opposite
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false

local notation "pback" => Scheme.Modules.pullback

private lemma pullbackCongr_trans_app {X Y : Scheme.{0}} {f f' f'' : X ⟶ Y}
    (h₁ : f = f') (h₂ : f' = f'') (M : Y.Modules) :
    (Scheme.Modules.pullbackCongr h₁).hom.app M ≫
      (Scheme.Modules.pullbackCongr h₂).hom.app M =
      (Scheme.Modules.pullbackCongr (h₁.trans h₂)).hom.app M := by
  subst h₁ h₂
  simp [Scheme.Modules.pullbackCongr]

set_option backward.isDefEq.respectTransparency false in
private lemma globalSectionsSmul_whiskerLeft {X : Scheme.{0}} (M N : X.Modules) (r : Γ(X, ⊤)) :
    M ◁ globalSectionsSmul N r = globalSectionsSmul (M ⊗ N) r := by
  refine TauCeti.SheafOfModules.tensor_hom_ext (R := X.sheaf) ?_
  have hnat := (Functor.LaxMonoidal.μ_natural (SheafOfModules.forget X.ringCatSheaf) (𝟙 M)
    (globalSectionsSmul N r)).symm
  rw [id_tensorHom] at hnat
  refine hnat.trans ?_
  refine PresheafOfModules.hom_ext fun U => ModuleCat.MonoidalCategory.tensor_ext fun x y => ?_
  have hsm : ∀ (K : X.Modules) (t : Γ(X, ⊤)) (z : K.val.obj U),
      ((SheafOfModules.forget _).map (globalSectionsSmul K t)).app U z =
        X.presheaf.map (TopologicalSpace.Opens.leTop U.unop).op t • z := by
    intro K t z
    exact congrArg (fun (φ : Γ(K, U.unop) ⟶ Γ(K, U.unop)) => φ z)
      (globalSectionsSmul_app K t U.unop)
  change (Functor.LaxMonoidal.μ (SheafOfModules.forget _) M N).app U
      (x ⊗ₜ ((SheafOfModules.forget _).map (globalSectionsSmul N r)).app U y) =
    ((SheafOfModules.forget _).map (globalSectionsSmul (M ⊗ N) r)).app U
      ((Functor.LaxMonoidal.μ (SheafOfModules.forget _) M N).app U (x ⊗ₜ y))
  let s : X.sheaf.obj.obj U := (X.presheaf.map (TopologicalSpace.Opens.leTop U.unop).op) r
  rw [hsm N r y, hsm (M ⊗ N) r _]
  change (Functor.LaxMonoidal.μ (SheafOfModules.forget _) M N).app U (x ⊗ₜ (s • y)) =
    s • (Functor.LaxMonoidal.μ (SheafOfModules.forget _) M N).app U (x ⊗ₜ y)
  rw [TensorProduct.tmul_smul,
    map_smul ((Functor.LaxMonoidal.μ (SheafOfModules.forget _) M N).app U).hom]

private lemma tautologicalPairing_equivariance {Z D TD : Scheme.{0}}
    (θ : D ⟶ Z) (aD qD : TD ⟶ D) (hbase : aD ≫ θ = qD ≫ θ)
    (C : Z.Modules) (B : D.Modules)
    (projN : B ⟶ (pback θ).obj ((ihom C).obj (𝟙_ Z.Modules)))
    (linB : (pback aD).obj B ⟶ (pback qD).obj B)
    (hprojN : linB ≫ (pback qD).map projN =
      (pback aD).map projN ≫
        ((Scheme.Modules.pullbackComp aD θ).hom.app ((ihom C).obj (𝟙_ Z.Modules)) ≫
          (Scheme.Modules.pullbackCongr hbase).hom.app ((ihom C).obj (𝟙_ Z.Modules)) ≫
          (Scheme.Modules.pullbackComp qD θ).inv.app ((ihom C).obj (𝟙_ Z.Modules)))) :
    let compare (F : Z.Modules) :
        (pback aD).obj ((pback θ).obj F) ⟶ (pback qD).obj ((pback θ).obj F) :=
      (Scheme.Modules.pullbackComp aD θ).hom.app F ≫
        (Scheme.Modules.pullbackCongr hbase).hom.app F ≫
        (Scheme.Modules.pullbackComp qD θ).inv.app F
    let φ : (pback θ).obj C ⊗ B ⟶ 𝟙_ D.Modules :=
      ((pback θ).obj C ◁ projN) ≫
        inv (Functor.OplaxMonoidal.δ (pback θ) C ((ihom C).obj (𝟙_ Z.Modules))) ≫
        (pback θ).map ((ihom.ev C).app (𝟙_ Z.Modules)) ≫
        (Scheme.Modules.pullbackObjUnitIso θ).hom
    (compare C ⊗ₘ linB) ≫
        inv (Functor.OplaxMonoidal.δ (pback qD) ((pback θ).obj C) B) ≫
        (pback qD).map φ ≫ (Scheme.Modules.pullbackObjUnitIso qD).hom =
      inv (Functor.OplaxMonoidal.δ (pback aD) ((pback θ).obj C) B) ≫
        (pback aD).map φ ≫ (Scheme.Modules.pullbackObjUnitIso aD).hom := by
  intro compare φ
  let N : Z.Modules := (ihom C).obj (𝟙_ Z.Modules)
  have hinvδ_nat_right : ∀ {U V : Scheme.{0}} (f : U ⟶ V) {M₁ M₂ M₃ : V.Modules} (g : M₂ ⟶ M₃),
      inv (Functor.OplaxMonoidal.δ (pback f) M₁ M₂) ≫ (pback f).map (M₁ ◁ g) =
        ((pback f).obj M₁ ◁ (pback f).map g) ≫ inv (Functor.OplaxMonoidal.δ (pback f) M₁ M₃) := by
    intro U V f M₁ M₂ M₃ g
    rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv]
    exact (Functor.OplaxMonoidal.δ_natural_right (pback f) M₁ g).symm
  have hcompare_δ : (compare C ⊗ₘ compare N) ≫
      inv (Functor.OplaxMonoidal.δ (pback qD) ((pback θ).obj C) ((pback θ).obj N)) ≫
      (pback qD).map (inv (Functor.OplaxMonoidal.δ (pback θ) C N)) =
      inv (Functor.OplaxMonoidal.δ (pback aD) ((pback θ).obj C) ((pback θ).obj N)) ≫
      (pback aD).map (inv (Functor.OplaxMonoidal.δ (pback θ) C N)) ≫ compare (C ⊗ N) := by
    have hq_inv : ((Scheme.Modules.pullbackComp qD θ).inv.app C ⊗ₘ
          (Scheme.Modules.pullbackComp qD θ).inv.app N) ≫
        inv (Functor.OplaxMonoidal.δ (pback qD) ((pback θ).obj C) ((pback θ).obj N)) ≫
        (pback qD).map (inv (Functor.OplaxMonoidal.δ (pback θ) C N)) =
        inv (Functor.OplaxMonoidal.δ (pback (qD ≫ θ)) C N) ≫
          (Scheme.Modules.pullbackComp qD θ).inv.app (C ⊗ N) := by
      have h := Scheme.Modules.inv_δ_comp_pullbackComp_hom_app qD θ C N
      have h1 := congrArg (fun t =>
        ((Scheme.Modules.pullbackComp qD θ).inv.app C ⊗ₘ
          (Scheme.Modules.pullbackComp qD θ).inv.app N) ≫ t ≫
        (Scheme.Modules.pullbackComp qD θ).inv.app (C ⊗ N)) h.symm
      rw [← Category.assoc, ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
        Iso.inv_hom_id_app, Iso.inv_hom_id_app, MonoidalCategory.id_tensorHom_id, Category.id_comp,
        Category.assoc, Category.assoc, Iso.hom_inv_id_app] at h1
      dsimp only [Functor.comp_obj] at h1
      rw [Category.comp_id] at h1
      exact h1.symm
    have hcongr_inv : ((Scheme.Modules.pullbackCongr hbase).hom.app C ⊗ₘ
          (Scheme.Modules.pullbackCongr hbase).hom.app N) ≫
        inv (Functor.OplaxMonoidal.δ (pback (qD ≫ θ)) C N) =
        inv (Functor.OplaxMonoidal.δ (pback (aD ≫ θ)) C N) ≫
          (Scheme.Modules.pullbackCongr hbase).hom.app (C ⊗ N) := by
      rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
      exact (Scheme.Modules.pullbackCongr_hom_app_comp_δ (aD ≫ θ) hbase C N).symm
    dsimp only [compare]
    rw [← MonoidalCategory.tensorHom_comp_tensorHom, ← MonoidalCategory.tensorHom_comp_tensorHom,
      Category.assoc, Category.assoc, hq_inv, reassoc_of% hcongr_inv,
      ← Scheme.Modules.inv_δ_comp_pullbackComp_hom_app_assoc aD θ C N]
  have hcompare_nat : ∀ {F₁ F₂ : Z.Modules} (g : F₁ ⟶ F₂),
      compare F₁ ≫ (pback qD).map ((pback θ).map g) =
        (pback aD).map ((pback θ).map g) ≫ compare F₂ := by
    intro F₁ F₂ g
    dsimp only [compare]
    have h1 := (Scheme.Modules.pullbackComp aD θ).hom.naturality g
    have h2 := (Scheme.Modules.pullbackCongr hbase).hom.naturality g
    have h3 := (Scheme.Modules.pullbackComp qD θ).inv.naturality g
    dsimp only [Functor.comp_map] at h1 h3
    rw [Category.assoc, Category.assoc, ← h3,
      ← Category.assoc ((Scheme.Modules.pullbackCongr hbase).hom.app F₁), ← h2,
      ← Category.assoc ((Scheme.Modules.pullbackComp aD θ).hom.app F₁),
      ← Category.assoc ((Scheme.Modules.pullbackComp aD θ).hom.app F₁), ← h1]
    simp only [Category.assoc]
  have hcompare_unit : compare (𝟙_ Z.Modules) ≫
      (pback qD).map (Scheme.Modules.pullbackObjUnitIso θ).hom ≫
      (Scheme.Modules.pullbackObjUnitIso qD).hom =
      (pback aD).map (Scheme.Modules.pullbackObjUnitIso θ).hom ≫
      (Scheme.Modules.pullbackObjUnitIso aD).hom := by
    have hcongr_u : (Scheme.Modules.pullbackCongr hbase).hom.app (𝟙_ Z.Modules) ≫
        (Scheme.Modules.pullbackObjUnitIso (qD ≫ θ)).hom =
        (Scheme.Modules.pullbackObjUnitIso (aD ≫ θ)).hom := by
      have h : ∀ {f g : TD ⟶ Z} (e : f = g),
          (Scheme.Modules.pullbackCongr e).hom.app (𝟙_ Z.Modules) ≫
            (Scheme.Modules.pullbackObjUnitIso g).hom =
            (Scheme.Modules.pullbackObjUnitIso f).hom := by
        rintro f _ rfl
        exact Category.id_comp _
      exact h hbase
    dsimp only [compare]
    rw [Category.assoc, Category.assoc, Scheme.Modules.pullbackObjUnitIso_comp qD θ, hcongr_u,
      ← Scheme.Modules.pullbackObjUnitIso_comp aD θ, Iso.hom_inv_id_app_assoc]
  dsimp only [φ]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% (hinvδ_nat_right qD projN), reassoc_of% (hinvδ_nat_right aD projN)]
  have hmid : (compare C ⊗ₘ linB) ≫ ((pback qD).obj ((pback θ).obj C) ◁ (pback qD).map projN) =
      ((pback aD).obj ((pback θ).obj C) ◁ (pback aD).map projN) ≫ (compare C ⊗ₘ compare N) := by
    rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp, hprojN, MonoidalCategory.whiskerLeft_comp,
      ← Category.assoc, ← MonoidalCategory.whisker_exchange, Category.assoc]
  have hev_nat := hcompare_nat (F₁ := C ⊗ N) (F₂ := 𝟙_ Z.Modules) ((ihom.ev C).app (𝟙_ Z.Modules))
  rw [← Category.assoc (compare C ⊗ₘ linB), hmid, Category.assoc,
    reassoc_of% hcompare_δ, reassoc_of% hev_nat, hcompare_unit]

set_option backward.isDefEq.respectTransparency false in
private lemma pullback_compare_tr_eq_id {Z D TZ TD : Scheme.{0}}
    (s : Z ⟶ D) (θ : D ⟶ Z) (qZ : TZ ⟶ Z) (Gs : TZ ⟶ TD) (aD qD : TD ⟶ D)
    (ha : Gs ≫ aD = qZ ≫ s) (hq : Gs ≫ qD = qZ ≫ s) (hbase : aD ≫ θ = qD ≫ θ)
    (F : Z.Modules) :
    ((Scheme.Modules.pullbackComp qZ s).hom.app ((pback θ).obj F) ≫
      (Scheme.Modules.pullbackCongr ha.symm).hom.app ((pback θ).obj F) ≫
      (Scheme.Modules.pullbackComp Gs aD).inv.app ((pback θ).obj F)) ≫
    (pback Gs).map ((Scheme.Modules.pullbackComp aD θ).hom.app F ≫
      (Scheme.Modules.pullbackCongr hbase).hom.app F ≫
      (Scheme.Modules.pullbackComp qD θ).inv.app F) ≫
    ((Scheme.Modules.pullbackComp Gs qD).hom.app ((pback θ).obj F) ≫
      (Scheme.Modules.pullbackCongr hq).hom.app ((pback θ).obj F) ≫
      (Scheme.Modules.pullbackComp qZ s).inv.app ((pback θ).obj F)) =
    𝟙 ((pback qZ).obj ((pback s).obj ((pback θ).obj F))) := by
  let trA : (pback qZ).obj ((pback s).obj ((pback θ).obj F)) ≅
      (pback Gs).obj ((pback aD).obj ((pback θ).obj F)) :=
    { hom := (Scheme.Modules.pullbackComp qZ s).hom.app ((pback θ).obj F) ≫
        (Scheme.Modules.pullbackCongr ha.symm).hom.app ((pback θ).obj F) ≫
        (Scheme.Modules.pullbackComp Gs aD).inv.app ((pback θ).obj F)
      inv := (Scheme.Modules.pullbackComp Gs aD).hom.app ((pback θ).obj F) ≫
        (Scheme.Modules.pullbackCongr ha.symm).inv.app ((pback θ).obj F) ≫
        (Scheme.Modules.pullbackComp qZ s).inv.app ((pback θ).obj F)
      hom_inv_id := by
        simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app_assoc,
          Iso.hom_inv_id_app]
        rfl
      inv_hom_id := by
        simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app]
        rfl }
  let trQ : (pback qZ).obj ((pback s).obj ((pback θ).obj F)) ≅
      (pback Gs).obj ((pback qD).obj ((pback θ).obj F)) :=
    { hom := (Scheme.Modules.pullbackComp qZ s).hom.app ((pback θ).obj F) ≫
        (Scheme.Modules.pullbackCongr hq.symm).hom.app ((pback θ).obj F) ≫
        (Scheme.Modules.pullbackComp Gs qD).inv.app ((pback θ).obj F)
      inv := (Scheme.Modules.pullbackComp Gs qD).hom.app ((pback θ).obj F) ≫
        (Scheme.Modules.pullbackCongr hq.symm).inv.app ((pback θ).obj F) ≫
        (Scheme.Modules.pullbackComp qZ s).inv.app ((pback θ).obj F)
      hom_inv_id := by
        simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app_assoc,
          Iso.hom_inv_id_app]
        rfl
      inv_hom_id := by
        simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app]
        rfl }
  have htrQ_inv : trQ.inv =
      (Scheme.Modules.pullbackComp Gs qD).hom.app ((pback θ).obj F) ≫
      (Scheme.Modules.pullbackCongr hq).hom.app ((pback θ).obj F) ≫
      (Scheme.Modules.pullbackComp qZ s).inv.app ((pback θ).obj F) := by
    dsimp only [trQ]
    have hsym : ∀ {f g : TZ ⟶ D} (e : f = g),
        (Scheme.Modules.pullbackCongr e.symm).inv.app ((pback θ).obj F) =
        (Scheme.Modules.pullbackCongr e).hom.app ((pback θ).obj F) := by
      rintro f _ rfl; rfl
    rw [hsym hq]
  rw [← htrQ_inv]
  change trA.hom ≫ _ ≫ trQ.inv = 𝟙 _
  apply (cancel_mono trQ.hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
  apply (cancel_epi trA.inv).mp
  rw [Iso.inv_hom_id_assoc]
  let eLHS : (pback (Gs ≫ aD ≫ θ)).obj F ≅ (pback Gs).obj ((pback aD).obj ((pback θ).obj F)) :=
    { hom := (Scheme.Modules.pullbackComp Gs (aD ≫ θ)).inv.app F ≫
        (pback Gs).map ((Scheme.Modules.pullbackComp aD θ).inv.app F)
      inv := (pback Gs).map ((Scheme.Modules.pullbackComp aD θ).hom.app F) ≫
        (Scheme.Modules.pullbackComp Gs (aD ≫ θ)).hom.app F
      hom_inv_id := by
        rw [Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id_app,
          CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_app]
      inv_hom_id := by
        rw [Category.assoc, Iso.hom_inv_id_app_assoc, ← Functor.map_comp, Iso.hom_inv_id_app]
        dsimp only [Functor.comp_obj]
        rw [CategoryTheory.Functor.map_id] }
  apply (cancel_epi eLHS.hom).mp
  refine Scheme.Modules.pullback_hom_ext fun U x => ?_
  have hsec_eq : ∀ {W₁ W₂ W₃ : Scheme.{0}} (f : W₁ ⟶ W₂) (g : W₂ ⟶ W₃) (M : W₃.Modules)
      (V : W₃.Opens) (y : Γ(M, V)),
      ((Scheme.Modules.pullbackComp f g).hom.app M).app ((f ≫ g) ⁻¹ᵁ V)
        (f.pullbackSections ((pback g).obj M) (g ⁻¹ᵁ V) (g.pullbackSections M V y)) =
      (f ≫ g).pullbackSections M V y := by
    intro W₁ W₂ W₃ f g M V y
    rw [← Scheme.Hom.pullbackSections_comp g M V f y]
    exact ConcreteCategory.congr_hom ((Scheme.Modules.pullbackComp f g).inv_hom_id_app M |>
      congrArg (fun φ => φ.app ((f ≫ g) ⁻¹ᵁ V))) _
  have hopen_eq : (Gs ≫ aD ≫ θ) ⁻¹ᵁ U = Gs ⁻¹ᵁ ((qD ≫ θ) ⁻¹ᵁ U) := by
    rw [hbase, Scheme.Hom.comp_preimage]
  have hL : (eLHS.hom ≫ (pback Gs).map ((Scheme.Modules.pullbackComp aD θ).hom.app F ≫
      (Scheme.Modules.pullbackCongr hbase).hom.app F ≫
      (Scheme.Modules.pullbackComp qD θ).inv.app F)).app ((Gs ≫ aD ≫ θ) ⁻¹ᵁ U)
      ((Gs ≫ aD ≫ θ).pullbackSections F U x) =
      ((pback Gs).obj ((pback qD).obj ((pback θ).obj F))).presheaf.map (eqToHom hopen_eq).op
        (Gs.pullbackSections ((pback qD).obj ((pback θ).obj F)) ((qD ≫ θ) ⁻¹ᵁ U)
          (qD.pullbackSections ((pback θ).obj F) (θ ⁻¹ᵁ U) (θ.pullbackSections F U x))) := by
    dsimp only [eLHS]
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    rw [Scheme.Hom.pullbackSections_comp (aD ≫ θ) F U Gs x]
    change (((pback Gs).map ((Scheme.Modules.pullbackComp aD θ).hom.app F ≫
          (Scheme.Modules.pullbackCongr hbase).hom.app F ≫
          (Scheme.Modules.pullbackComp qD θ).inv.app F)).app (Gs ⁻¹ᵁ ((aD ≫ θ) ⁻¹ᵁ U)))
        ((((pback Gs).map ((Scheme.Modules.pullbackComp aD θ).inv.app F)).app (Gs ⁻¹ᵁ ((aD ≫ θ) ⁻¹ᵁ U)))
          (Gs.pullbackSections ((pback (aD ≫ θ)).obj F) ((aD ≫ θ) ⁻¹ᵁ U) ((aD ≫ θ).pullbackSections F U x))) = _
    rw [Scheme.Hom.pullbackSections_naturality, Scheme.Hom.pullbackSections_naturality]
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    have hid1 : ((Scheme.Modules.pullbackComp aD θ).hom.app F).app ((aD ≫ θ) ⁻¹ᵁ U)
        (((Scheme.Modules.pullbackComp aD θ).inv.app F).app ((aD ≫ θ) ⁻¹ᵁ U)
          ((aD ≫ θ).pullbackSections F U x)) = (aD ≫ θ).pullbackSections F U x :=
      congrArg (fun ψ => ψ.app ((aD ≫ θ) ⁻¹ᵁ U) ((aD ≫ θ).pullbackSections F U x))
        ((Scheme.Modules.pullbackComp aD θ).inv_hom_id_app F)
    rw [hid1]
    have hsub : ∀ {f : TD ⟶ Z} (h : f = qD ≫ θ),
        (Gs.pullbackSections ((pback qD).obj ((pback θ).obj F)) (f ⁻¹ᵁ U)
          (((Scheme.Modules.pullbackComp qD θ).inv.app F).app (f ⁻¹ᵁ U)
            (((Scheme.Modules.pullbackCongr h).hom.app F).app (f ⁻¹ᵁ U) (f.pullbackSections F U x)))) =
        (((pback Gs).obj ((pback qD).obj ((pback θ).obj F))).presheaf.map
          (eqToHom (by subst h; rfl)).op)
          (Gs.pullbackSections ((pback qD).obj ((pback θ).obj F)) ((qD ≫ θ) ⁻¹ᵁ U)
            (((Scheme.Modules.pullbackComp qD θ).inv.app F).app ((qD ≫ θ) ⁻¹ᵁ U)
              ((qD ≫ θ).pullbackSections F U x))) := by
      rintro _ rfl
      dsimp only [Scheme.Modules.pullbackCongr]
      simp
    have h1 := hsub hbase
    rw [Scheme.Hom.pullbackSections_comp θ F U qD x] at h1
    exact h1
  have hR : (eLHS.hom ≫ trA.inv ≫ trQ.hom).app ((Gs ≫ aD ≫ θ) ⁻¹ᵁ U)
      ((Gs ≫ aD ≫ θ).pullbackSections F U x) =
      ((pback Gs).obj ((pback qD).obj ((pback θ).obj F))).presheaf.map (eqToHom hopen_eq).op
        (Gs.pullbackSections ((pback qD).obj ((pback θ).obj F)) ((qD ≫ θ) ⁻¹ᵁ U)
          (qD.pullbackSections ((pback θ).obj F) (θ ⁻¹ᵁ U) (θ.pullbackSections F U x))) := by
    have htr_simp : trA.inv ≫ trQ.hom =
        (Scheme.Modules.pullbackComp Gs aD).hom.app ((pback θ).obj F) ≫
        (Scheme.Modules.pullbackCongr (ha.trans hq.symm)).hom.app ((pback θ).obj F) ≫
        (Scheme.Modules.pullbackComp Gs qD).inv.app ((pback θ).obj F) := by
      have hcongr_inv_hom : ∀ {f g h : TZ ⟶ D} (e₁ : g = f) (e₂ : g = h),
          (Scheme.Modules.pullbackCongr e₁).inv.app ((pback θ).obj F) ≫
            (Scheme.Modules.pullbackCongr e₂).hom.app ((pback θ).obj F) =
            (Scheme.Modules.pullbackCongr (e₁.symm.trans e₂)).hom.app ((pback θ).obj F) := by
        rintro f _ _ rfl rfl; simp [Scheme.Modules.pullbackCongr]
      dsimp only [trA, trQ]
      simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
      rw [← Category.assoc ((Scheme.Modules.pullbackCongr ha.symm).inv.app _),
        hcongr_inv_hom ha.symm hq.symm]
    rw [htr_simp]
    dsimp only [eLHS]
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    rw [Scheme.Hom.pullbackSections_comp (aD ≫ θ) F U Gs x]
    change (((Scheme.Modules.pullbackComp Gs qD).inv.app ((pback θ).obj F)).app (Gs ⁻¹ᵁ ((aD ≫ θ) ⁻¹ᵁ U)))
        ((((Scheme.Modules.pullbackCongr (ha.trans hq.symm)).hom.app ((pback θ).obj F)).app (Gs ⁻¹ᵁ ((aD ≫ θ) ⁻¹ᵁ U)))
          ((((Scheme.Modules.pullbackComp Gs aD).hom.app ((pback θ).obj F)).app (Gs ⁻¹ᵁ ((aD ≫ θ) ⁻¹ᵁ U)))
            ((((pback Gs).map ((Scheme.Modules.pullbackComp aD θ).inv.app F)).app (Gs ⁻¹ᵁ ((aD ≫ θ) ⁻¹ᵁ U)))
              (Gs.pullbackSections ((pback (aD ≫ θ)).obj F) ((aD ≫ θ) ⁻¹ᵁ U) ((aD ≫ θ).pullbackSections F U x))))) = _
    rw [Scheme.Hom.pullbackSections_naturality, Scheme.Hom.pullbackSections_comp θ F U aD x]
    have hpre := hsec_eq Gs aD ((pback θ).obj F) (θ ⁻¹ᵁ U) (θ.pullbackSections F U x)
    change (((Scheme.Modules.pullbackComp Gs qD).inv.app ((pback θ).obj F)).app ((Gs ≫ aD) ⁻¹ᵁ (θ ⁻¹ᵁ U)))
        ((((Scheme.Modules.pullbackCongr (ha.trans hq.symm)).hom.app ((pback θ).obj F)).app ((Gs ≫ aD) ⁻¹ᵁ (θ ⁻¹ᵁ U)))
          ((((Scheme.Modules.pullbackComp Gs aD).hom.app ((pback θ).obj F)).app ((Gs ≫ aD) ⁻¹ᵁ (θ ⁻¹ᵁ U)))
            (Gs.pullbackSections ((pback aD).obj ((pback θ).obj F)) (aD ⁻¹ᵁ (θ ⁻¹ᵁ U))
              (aD.pullbackSections ((pback θ).obj F) (θ ⁻¹ᵁ U) (θ.pullbackSections F U x))))) = _
    rw [hpre]
    have hsub2 : ∀ {f : TZ ⟶ D} (h : f = Gs ≫ qD),
        (((Scheme.Modules.pullbackComp Gs qD).inv.app ((pback θ).obj F)).app (f ⁻¹ᵁ (θ ⁻¹ᵁ U))
          (((Scheme.Modules.pullbackCongr h).hom.app ((pback θ).obj F)).app (f ⁻¹ᵁ (θ ⁻¹ᵁ U))
            (f.pullbackSections ((pback θ).obj F) (θ ⁻¹ᵁ U) (θ.pullbackSections F U x)))) =
        ((pback Gs).obj ((pback qD).obj ((pback θ).obj F))).presheaf.map
          (eqToHom (by subst h; rfl)).op
          (((Scheme.Modules.pullbackComp Gs qD).inv.app ((pback θ).obj F)).app ((Gs ≫ qD) ⁻¹ᵁ (θ ⁻¹ᵁ U))
            ((Gs ≫ qD).pullbackSections ((pback θ).obj F) (θ ⁻¹ᵁ U) (θ.pullbackSections F U x))) := by
      rintro _ rfl
      dsimp only [Scheme.Modules.pullbackCongr]
      simp
    have h2 := hsub2 (ha.trans hq.symm)
    rw [Scheme.Hom.pullbackSections_comp qD ((pback θ).obj F) (θ ⁻¹ᵁ U) Gs (θ.pullbackSections F U x)] at h2
    exact h2
  exact hL.trans hR.symm

set_option backward.isDefEq.respectTransparency false in
/-- For a flat group scheme action on `D` with equivariant fixed section `s : Z ⟶ D` of `θ : D ⟶ Z`,
an equivariant tautological pairing with weight `wD` on the trivial summand induces a conormal map
`ψ_D : C ⟶ s.left.conormal.obj` intertwining `(equivariantConormalPullbackIso s).hom` with scalar
multiplication by `wZ = (G ◁ s)^* wD`. -/
theorem tautologicalConormal_weight_of_equivariance {Base : Scheme.{0}}
    {G : Over Base} [GrpObj G] [Flat G.hom]
    {Z D : Over Base} [ModObj G D]
    (s : Z ⟶ D) [IsClosedImmersion s.left]
    (θ : D.left ⟶ Z.left) (hsθ : s.left ≫ θ = 𝟙 Z.left)
    (hbase : (ModObj.smul (M := G) (X := D)).left ≫ θ = (snd G D).left ≫ θ)
    (C : Z.left.Modules) (B : D.left.Modules)
    (projN : B ⟶ (pback θ).obj ((ihom C).obj (𝟙_ Z.left.Modules)))
    (projO : B ⟶ (pback θ).obj (𝟙_ Z.left.Modules))
    (hOiso : IsIso ((pback s.left).map projO))
    (linB : (pback (ModObj.smul (M := G) (X := D)).left).obj B ⟶
      (pback (snd G D).left).obj B)
    (wD : Γ((G ⊗ D).left, ⊤)) (wZ : Γ((G ⊗ Z).left, ⊤))
    (hw_app : (G ◁ s).left.appTop wD = wZ)
    (hprojN : linB ≫ (pback (snd G D).left).map projN =
      (pback (ModObj.smul (M := G) (X := D)).left).map projN ≫
        ((Scheme.Modules.pullbackComp (ModObj.smul (M := G) (X := D)).left θ).hom.app _ ≫
          (Scheme.Modules.pullbackCongr hbase).hom.app _ ≫
          (Scheme.Modules.pullbackComp (snd G D).left θ).inv.app _))
    (hprojO : linB ≫ (pback (snd G D).left).map projO =
      (pback (ModObj.smul (M := G) (X := D)).left).map projO ≫
        ((Scheme.Modules.pullbackComp (ModObj.smul (M := G) (X := D)).left θ).hom.app _ ≫
          (Scheme.Modules.pullbackCongr hbase).hom.app _ ≫
          (Scheme.Modules.pullbackComp (snd G D).left θ).inv.app _) ≫
        globalSectionsSmul _ wD) :
    letI : ModObj G Z := ModObj.trivialAction G Z
    ∀ [IsModHom G s]
      (φ_ker : (pback θ).obj C ⊗ B ⟶ s.left.ker.sheaf),
      φ_ker ≫ s.left.ker.sheafι =
        ((pback θ).obj C ◁ projN) ≫
          inv (Functor.OplaxMonoidal.δ (pback θ) C ((ihom C).obj (𝟙_ Z.left.Modules))) ≫
          (pback θ).map ((ihom.ev C).app (𝟙_ Z.left.Modules)) ≫
          (Scheme.Modules.pullbackObjUnitIso θ).hom →
      let qZ := (snd G Z).left
      let ψ_D : C ⟶ s.left.conormal.obj :=
        (ρ_ C).inv ≫
          (((Scheme.Modules.pullbackId Z.left).inv.app C ≫
              (Scheme.Modules.pullbackCongr hsθ.symm).hom.app C ≫
              (Scheme.Modules.pullbackComp s.left θ).inv.app C) ⊗ₘ
            ((Scheme.Modules.pullbackId Z.left).inv.app (𝟙_ Z.left.Modules) ≫
              (Scheme.Modules.pullbackCongr hsθ.symm).hom.app (𝟙_ Z.left.Modules) ≫
              (Scheme.Modules.pullbackComp s.left θ).inv.app (𝟙_ Z.left.Modules) ≫
              (@asIso _ _ _ _ ((pback s.left).map projO) hOiso).inv)) ≫
          inv (Functor.OplaxMonoidal.δ (pback s.left) ((pback θ).obj C) B) ≫
          (pback s.left).map φ_ker ≫
          s.left.conormalObjIsoPullbackKer.inv
      (pback qZ).map ψ_D ≫ (equivariantConormalPullbackIso (G := G) s).hom =
        globalSectionsSmul ((pback qZ).obj C) wZ ≫ (pback qZ).map ψ_D := by
  let : ModObj G Z := ModObj.trivialAction G Z
  intro hmods φ_ker hφ_ker qZ ψ_D
  let aD := (ModObj.smul (M := G) (X := D)).left
  let qD := (snd G D).left
  let Gs := (G ◁ s).left
  have hsq := equivariantActionSquares (G := G) s
  have : IsClosedImmersion Gs := MorphismProperty.of_isPullback hsq.1.flip inferInstance
  have : Flat qD := hsq.2.2.1
  have hiso_q : IsIso (Stack.conormalCartesianMap hsq.1) :=
    Stack.relativeAmbientDifferenceFlatConormalIso hsq.1
  have ha : Gs ≫ aD = qZ ≫ s.left := hsq.2.1.w
  have hq : Gs ≫ qD = qZ ≫ s.left := hsq.1.w
  let compare (F : Z.left.Modules) :
      (pback aD).obj ((pback θ).obj F) ⟶ (pback qD).obj ((pback θ).obj F) :=
    (Scheme.Modules.pullbackComp aD θ).hom.app F ≫
      (Scheme.Modules.pullbackCongr hbase).hom.app F ≫
      (Scheme.Modules.pullbackComp qD θ).inv.app F
  let trA (M : D.left.Modules) :
      (pback qZ).obj ((pback s.left).obj M) ≅ (pback Gs).obj ((pback aD).obj M) :=
    { hom := (Scheme.Modules.pullbackComp qZ s.left).hom.app M ≫
        (Scheme.Modules.pullbackCongr ha.symm).hom.app M ≫
        (Scheme.Modules.pullbackComp Gs aD).inv.app M
      inv := (Scheme.Modules.pullbackComp Gs aD).hom.app M ≫
        (Scheme.Modules.pullbackCongr ha.symm).inv.app M ≫
        (Scheme.Modules.pullbackComp qZ s.left).inv.app M
      hom_inv_id := by
        simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app_assoc,
          Iso.hom_inv_id_app]
        rfl
      inv_hom_id := by
        simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app]
        rfl }
  let trQ (M : D.left.Modules) :
      (pback qZ).obj ((pback s.left).obj M) ≅ (pback Gs).obj ((pback qD).obj M) :=
    { hom := (Scheme.Modules.pullbackComp qZ s.left).hom.app M ≫
        (Scheme.Modules.pullbackCongr hq.symm).hom.app M ≫
        (Scheme.Modules.pullbackComp Gs qD).inv.app M
      inv := (Scheme.Modules.pullbackComp Gs qD).hom.app M ≫
        (Scheme.Modules.pullbackCongr hq.symm).inv.app M ≫
        (Scheme.Modules.pullbackComp qZ s.left).inv.app M
      hom_inv_id := by
        simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app_assoc,
          Iso.hom_inv_id_app]
        rfl
      inv_hom_id := by
        simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app]
        rfl }
  have htr_compare (F : Z.left.Modules) :
      (trA ((pback θ).obj F)).hom ≫ (pback Gs).map (compare F) ≫ (trQ ((pback θ).obj F)).inv =
        𝟙 ((pback qZ).obj ((pback s.left).obj ((pback θ).obj F))) := by
    have hsym : ∀ {f g : (G ⊗ Z).left ⟶ D.left} (e : f = g),
        (Scheme.Modules.pullbackCongr e.symm).inv.app ((pback θ).obj F) =
        (Scheme.Modules.pullbackCongr e).hom.app ((pback θ).obj F) := by
      rintro f _ rfl; rfl
    dsimp only [trA, trQ, compare]
    rw [hsym hq]
    exact pullback_compare_tr_eq_id s.left θ qZ Gs aD qD ha hq hbase F
  let linB_Z : (pback qZ).obj ((pback s.left).obj B) ⟶ (pback qZ).obj ((pback s.left).obj B) :=
    (trA B).hom ≫ (pback Gs).map linB ≫ (trQ B).inv
  have hlinB_Z : linB_Z = globalSectionsSmul ((pback qZ).obj ((pback s.left).obj B)) wZ := by
    have hnatA (M₁ M₂ : D.left.Modules) (f : M₁ ⟶ M₂) :
        (pback qZ).map ((pback s.left).map f) ≫ (trA M₂).hom =
          (trA M₁).hom ≫ (pback Gs).map ((pback aD).map f) := by
      dsimp only [trA]
      have h1 := (Scheme.Modules.pullbackComp qZ s.left).hom.naturality f
      have h2 := (Scheme.Modules.pullbackCongr ha.symm).hom.naturality f
      have h3 := (Scheme.Modules.pullbackComp Gs aD).inv.naturality f
      dsimp only [Functor.comp_map] at h1 h3
      rw [← Category.assoc, h1, Category.assoc, ← Category.assoc ((pback (qZ ≫ s.left)).map f),
        h2, Category.assoc, h3]
      simp only [Category.assoc]
    have hnatQ (M₁ M₂ : D.left.Modules) (f : M₁ ⟶ M₂) :
        (trQ M₁).inv ≫ (pback qZ).map ((pback s.left).map f) =
          (pback Gs).map ((pback qD).map f) ≫ (trQ M₂).inv := by
      dsimp only [trQ]
      have h1 := (Scheme.Modules.pullbackComp Gs qD).hom.naturality f
      have h2 := (Scheme.Modules.pullbackCongr hq.symm).inv.naturality f
      have h3 := (Scheme.Modules.pullbackComp qZ s.left).inv.naturality f
      dsimp only [Functor.comp_map] at h1 h3
      rw [Category.assoc, Category.assoc, ← h3,
        ← Category.assoc ((Scheme.Modules.pullbackCongr hq.symm).inv.app M₁), ← h2,
        ← Category.assoc ((Scheme.Modules.pullbackComp Gs qD).hom.app M₁),
        ← Category.assoc ((Scheme.Modules.pullbackComp Gs qD).hom.app M₁), ← h1]
      simp only [Category.assoc]
    have hconj : linB_Z ≫ (pback qZ).map ((pback s.left).map projO) =
        (pback qZ).map ((pback s.left).map projO) ≫
          globalSectionsSmul ((pback qZ).obj ((pback s.left).obj ((pback θ).obj (𝟙_ Z.left.Modules)))) wZ := by
      change ((trA B).hom ≫ (pback Gs).map linB ≫ (trQ B).inv) ≫ _ = _
      rw [Category.assoc ((trA B).hom), Category.assoc ((pback Gs).map linB),
        hnatQ B _ projO, ← Functor.map_comp_assoc, hprojO,
        Functor.map_comp, Functor.map_comp]
      have hnatA_projO := hnatA B _ projO
      dsimp only [aD] at hnatA_projO
      simp only [Category.assoc]
      rw [← Category.assoc ((trA B).hom), ← hnatA_projO,
        Category.assoc, Category.assoc, Scheme.Modules.pullback_map_globalSectionsSmul, hw_app,
        globalSectionsSmul_naturality]
      have htrO := htr_compare (𝟙_ Z.left.Modules)
      dsimp only [compare, aD, qD] at htrO
      change (pback qZ).map ((pback s.left).map projO) ≫
          ((trA ((pback θ).obj (𝟙_ Z.left.Modules))).hom ≫
            (pback Gs).map ((Scheme.Modules.pullbackComp (ModObj.smul (M := G) (X := D)).left θ).hom.app (𝟙_ Z.left.Modules) ≫
              (Scheme.Modules.pullbackCongr hbase).hom.app (𝟙_ Z.left.Modules) ≫
              (Scheme.Modules.pullbackComp (snd G D).left θ).inv.app (𝟙_ Z.left.Modules)) ≫
            (trQ ((pback θ).obj (𝟙_ Z.left.Modules))).inv) ≫ _ = _
      rw [htrO, Category.id_comp]
    have : IsIso ((pback qZ).map ((pback s.left).map projO)) :=
      (pback qZ).map_isIso ((pback s.left).map projO)
    apply (cancel_mono ((pback qZ).map ((pback s.left).map projO))).mp
    rw [hconj, globalSectionsSmul_naturality]
  obtain ⟨Φ_q, hΦq_ι, hsq_q⟩ := Stack.conormalSquareMap_spec hq
  obtain ⟨Φ_a, hΦa_ι, hsq_a⟩ := Stack.conormalSquareMap_spec ha
  have hpair := tautologicalPairing_equivariance θ aD qD hbase C B projN linB hprojN
  have hΦ_eq : (compare C ⊗ₘ linB) ≫
      inv (Functor.OplaxMonoidal.δ (pback qD) ((pback θ).obj C) B) ≫
      (pback qD).map φ_ker ≫ Φ_q =
      inv (Functor.OplaxMonoidal.δ (pback aD) ((pback θ).obj C) B) ≫
      (pback aD).map φ_ker ≫ Φ_a := by
    apply (cancel_mono Gs.ker.sheafι).mp
    simp only [Category.assoc, hΦq_ι, hΦa_ι, ← Functor.map_comp_assoc, hφ_ker]
    exact hpair
  have htr_tensor (M₁ M₂ : D.left.Modules) :
      inv (Functor.OplaxMonoidal.δ (pback qZ) ((pback s.left).obj M₁) ((pback s.left).obj M₂)) ≫
        (pback qZ).map (inv (Functor.OplaxMonoidal.δ (pback s.left) M₁ M₂)) ≫
        (trA (M₁ ⊗ M₂)).hom =
      ((trA M₁).hom ⊗ₘ (trA M₂).hom) ≫
        inv (Functor.OplaxMonoidal.δ (pback Gs) ((pback aD).obj M₁) ((pback aD).obj M₂)) ≫
        (pback Gs).map (inv (Functor.OplaxMonoidal.δ (pback aD) M₁ M₂)) := by
    dsimp only [trA]
    have hcongr_inv : ((Scheme.Modules.pullbackCongr ha.symm).hom.app M₁ ⊗ₘ
          (Scheme.Modules.pullbackCongr ha.symm).hom.app M₂) ≫
        inv (Functor.OplaxMonoidal.δ (pback (Gs ≫ aD)) M₁ M₂) =
        inv (Functor.OplaxMonoidal.δ (pback (qZ ≫ s.left)) M₁ M₂) ≫
          (Scheme.Modules.pullbackCongr ha.symm).hom.app (M₁ ⊗ M₂) := by
      rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
      exact (Scheme.Modules.pullbackCongr_hom_app_comp_δ (qZ ≫ s.left) ha.symm M₁ M₂).symm
    have hcomp_inv : ((Scheme.Modules.pullbackComp Gs aD).inv.app M₁ ⊗ₘ
          (Scheme.Modules.pullbackComp Gs aD).inv.app M₂) ≫
        inv (Functor.OplaxMonoidal.δ (pback Gs) ((pback aD).obj M₁) ((pback aD).obj M₂)) ≫
        (pback Gs).map (inv (Functor.OplaxMonoidal.δ (pback aD) M₁ M₂)) =
        inv (Functor.OplaxMonoidal.δ (pback (Gs ≫ aD)) M₁ M₂) ≫
          (Scheme.Modules.pullbackComp Gs aD).inv.app (M₁ ⊗ M₂) := by
      have h := Scheme.Modules.inv_δ_comp_pullbackComp_hom_app Gs aD M₁ M₂
      have h1 := congrArg (fun t =>
        ((Scheme.Modules.pullbackComp Gs aD).inv.app M₁ ⊗ₘ
          (Scheme.Modules.pullbackComp Gs aD).inv.app M₂) ≫ t ≫
        (Scheme.Modules.pullbackComp Gs aD).inv.app (M₁ ⊗ M₂)) h.symm
      rw [← Category.assoc, ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
        Iso.inv_hom_id_app, Iso.inv_hom_id_app, MonoidalCategory.id_tensorHom_id, Category.id_comp,
        Category.assoc, Category.assoc, Iso.hom_inv_id_app] at h1
      dsimp only [Functor.comp_obj] at h1
      rw [Category.comp_id] at h1
      exact h1.symm
    rw [Scheme.Modules.inv_δ_comp_pullbackComp_hom_app_assoc qZ s.left M₁ M₂,
      ← Category.assoc (inv _), ← hcongr_inv, Category.assoc, ← hcomp_inv,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc]
    simp only [Category.assoc]
  have htrQ_tensor (M₁ M₂ : D.left.Modules) :
      inv (Functor.OplaxMonoidal.δ (pback qZ) ((pback s.left).obj M₁) ((pback s.left).obj M₂)) ≫
        (pback qZ).map (inv (Functor.OplaxMonoidal.δ (pback s.left) M₁ M₂)) ≫
        (trQ (M₁ ⊗ M₂)).hom =
      ((trQ M₁).hom ⊗ₘ (trQ M₂).hom) ≫
        inv (Functor.OplaxMonoidal.δ (pback Gs) ((pback qD).obj M₁) ((pback qD).obj M₂)) ≫
        (pback Gs).map (inv (Functor.OplaxMonoidal.δ (pback qD) M₁ M₂)) := by
    dsimp only [trQ]
    have hcongr_inv : ((Scheme.Modules.pullbackCongr hq.symm).hom.app M₁ ⊗ₘ
          (Scheme.Modules.pullbackCongr hq.symm).hom.app M₂) ≫
        inv (Functor.OplaxMonoidal.δ (pback (Gs ≫ qD)) M₁ M₂) =
        inv (Functor.OplaxMonoidal.δ (pback (qZ ≫ s.left)) M₁ M₂) ≫
          (Scheme.Modules.pullbackCongr hq.symm).hom.app (M₁ ⊗ M₂) := by
      rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
      exact (Scheme.Modules.pullbackCongr_hom_app_comp_δ (qZ ≫ s.left) hq.symm M₁ M₂).symm
    have hcomp_inv : ((Scheme.Modules.pullbackComp Gs qD).inv.app M₁ ⊗ₘ
          (Scheme.Modules.pullbackComp Gs qD).inv.app M₂) ≫
        inv (Functor.OplaxMonoidal.δ (pback Gs) ((pback qD).obj M₁) ((pback qD).obj M₂)) ≫
        (pback Gs).map (inv (Functor.OplaxMonoidal.δ (pback qD) M₁ M₂)) =
        inv (Functor.OplaxMonoidal.δ (pback (Gs ≫ qD)) M₁ M₂) ≫
          (Scheme.Modules.pullbackComp Gs qD).inv.app (M₁ ⊗ M₂) := by
      have h := Scheme.Modules.inv_δ_comp_pullbackComp_hom_app Gs qD M₁ M₂
      have h1 := congrArg (fun t =>
        ((Scheme.Modules.pullbackComp Gs qD).inv.app M₁ ⊗ₘ
          (Scheme.Modules.pullbackComp Gs qD).inv.app M₂) ≫ t ≫
        (Scheme.Modules.pullbackComp Gs qD).inv.app (M₁ ⊗ M₂)) h.symm
      rw [← Category.assoc, ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
        Iso.inv_hom_id_app, Iso.inv_hom_id_app, MonoidalCategory.id_tensorHom_id, Category.id_comp,
        Category.assoc, Category.assoc, Iso.hom_inv_id_app] at h1
      dsimp only [Functor.comp_obj] at h1
      rw [Category.comp_id] at h1
      exact h1.symm
    rw [Scheme.Modules.inv_δ_comp_pullbackComp_hom_app_assoc qZ s.left M₁ M₂,
      ← Category.assoc (inv _), ← hcongr_inv, Category.assoc, ← hcomp_inv,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc]
    simp only [Category.assoc]
  have htrA_nat_ker : (pback qZ).map ((pback s.left).map φ_ker) ≫ (trA s.left.ker.sheaf).hom =
      (trA ((pback θ).obj C ⊗ B)).hom ≫ (pback Gs).map ((pback aD).map φ_ker) := by
    dsimp only [trA]
    have h1 := (Scheme.Modules.pullbackComp qZ s.left).hom.naturality φ_ker
    have h2 := (Scheme.Modules.pullbackCongr ha.symm).hom.naturality φ_ker
    have h3 := (Scheme.Modules.pullbackComp Gs aD).inv.naturality φ_ker
    dsimp only [Functor.comp_map] at h1 h3
    rw [← Category.assoc, h1, Category.assoc, ← Category.assoc ((pback (qZ ≫ s.left)).map φ_ker),
      h2, Category.assoc, h3]
    simp only [Category.assoc]
  have htrQ_nat_ker : (pback qZ).map ((pback s.left).map φ_ker) ≫ (trQ s.left.ker.sheaf).hom =
      (trQ ((pback θ).obj C ⊗ B)).hom ≫ (pback Gs).map ((pback qD).map φ_ker) := by
    dsimp only [trQ]
    have h1 := (Scheme.Modules.pullbackComp qZ s.left).hom.naturality φ_ker
    have h2 := (Scheme.Modules.pullbackCongr hq.symm).hom.naturality φ_ker
    have h3 := (Scheme.Modules.pullbackComp Gs qD).inv.naturality φ_ker
    dsimp only [Functor.comp_map] at h1 h3
    rw [← Category.assoc, h1, Category.assoc, ← Category.assoc ((pback (qZ ≫ s.left)).map φ_ker),
      h2, Category.assoc, h3]
    simp only [Category.assoc]
  have hsq_a_eq : (pback qZ).map s.left.conormalObjIsoPullbackKer.inv ≫
      Stack.conormalSquareMap ha =
      (trA s.left.ker.sheaf).hom ≫ (pback Gs).map Φ_a ≫ Gs.conormalObjIsoPullbackKer.inv := by
    rw [hsq_a]
    dsimp only [trA]
    rw [← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
    simp only [Category.assoc]
  have hsq_q_eq : (pback qZ).map s.left.conormalObjIsoPullbackKer.inv ≫
      Stack.conormalSquareMap hq =
      (trQ s.left.ker.sheaf).hom ≫ (pback Gs).map Φ_q ≫ Gs.conormalObjIsoPullbackKer.inv := by
    rw [hsq_q]
    dsimp only [trQ]
    rw [← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
    simp only [Category.assoc]
  have hcore : (𝟙 ((pback qZ).obj ((pback s.left).obj ((pback θ).obj C))) ⊗ₘ linB_Z) ≫
      inv (Functor.OplaxMonoidal.δ (pback qZ) ((pback s.left).obj ((pback θ).obj C))
        ((pback s.left).obj B)) ≫
      (pback qZ).map (inv (Functor.OplaxMonoidal.δ (pback s.left) ((pback θ).obj C) B) ≫
        (pback s.left).map φ_ker ≫ s.left.conormalObjIsoPullbackKer.inv) ≫
      Stack.conormalSquareMap hq =
      inv (Functor.OplaxMonoidal.δ (pback qZ) ((pback s.left).obj ((pback θ).obj C))
        ((pback s.left).obj B)) ≫
      (pback qZ).map (inv (Functor.OplaxMonoidal.δ (pback s.left) ((pback θ).obj C) B) ≫
        (pback s.left).map φ_ker ≫ s.left.conormalObjIsoPullbackKer.inv) ≫
      Stack.conormalSquareMap ha := by
    simp only [Functor.map_comp, Category.assoc, hsq_q_eq, hsq_a_eq,
      reassoc_of% htrQ_nat_ker, reassoc_of% htrA_nat_ker,
      reassoc_of% (htrQ_tensor ((pback θ).obj C) B),
      reassoc_of% (htr_tensor ((pback θ).obj C) B)]
    have hcomp_tens : (𝟙 ((pback qZ).obj ((pback s.left).obj ((pback θ).obj C))) ⊗ₘ linB_Z) ≫
        ((trQ ((pback θ).obj C)).hom ⊗ₘ (trQ B).hom) =
        ((trA ((pback θ).obj C)).hom ⊗ₘ (trA B).hom) ≫
        ((pback Gs).map (compare C) ⊗ₘ (pback Gs).map linB) := by
      rw [MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom]
      congr 1
      · rw [Category.id_comp]
        have h := congrArg (· ≫ (trQ ((pback θ).obj C)).hom) (htr_compare C)
        simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp] using h.symm
      · dsimp only [linB_Z]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← Category.assoc _ ((trQ ((pback θ).obj C)).hom ⊗ₘ (trQ B).hom), hcomp_tens]
    simp only [Category.assoc]
    congr 1
    have hinvδ_nat : ((pback Gs).map (compare C) ⊗ₘ (pback Gs).map linB) ≫
        inv (Functor.OplaxMonoidal.δ (pback Gs) ((pback qD).obj ((pback θ).obj C))
          ((pback qD).obj B)) =
        inv (Functor.OplaxMonoidal.δ (pback Gs) ((pback aD).obj ((pback θ).obj C))
          ((pback aD).obj B)) ≫ (pback Gs).map (compare C ⊗ₘ linB) := by
      rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
      exact Functor.OplaxMonoidal.δ_natural (pback Gs) (compare C) linB
    rw [reassoc_of% hinvδ_nat]
    congr 1
    rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
      ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
    simp only [Category.assoc] at hΦ_eq ⊢
    rw [hΦ_eq]
  have hhom_comp : (equivariantConormalPullbackIso (G := G) s).hom ≫
      Stack.conormalCartesianMap hsq.1 = Stack.conormalCartesianMap hsq.2.1 :=
    equivariantConormalPullbackIso_hom_comp (G := G) s hsq.2.1 hsq.1
  have hcart_q : Stack.conormalCartesianMap hsq.1 = Stack.conormalSquareMap hq :=
    Stack.conormalCartesianMap_eq_conormalSquareMap hsq.1
  have hcart_a : Stack.conormalCartesianMap hsq.2.1 = Stack.conormalSquareMap ha :=
    Stack.conormalCartesianMap_eq_conormalSquareMap hsq.2.1
  have : Mono (Stack.conormalSquareMap hq) := by
    rw [← hcart_q]; exact IsIso.mono_of_iso _
  apply (cancel_mono (Stack.conormalSquareMap hq)).mp
  rw [Category.assoc, Category.assoc]
  conv_lhs => rw [← hcart_q, hhom_comp, hcart_a]
  let eC : C ⟶ (pback s.left).obj ((pback θ).obj C) :=
    (Scheme.Modules.pullbackId Z.left).inv.app C ≫
      (Scheme.Modules.pullbackCongr hsθ.symm).hom.app C ≫
      (Scheme.Modules.pullbackComp s.left θ).inv.app C
  let eO : 𝟙_ Z.left.Modules ⟶ (pback s.left).obj B :=
    (Scheme.Modules.pullbackId Z.left).inv.app (𝟙_ Z.left.Modules) ≫
      (Scheme.Modules.pullbackCongr hsθ.symm).hom.app (𝟙_ Z.left.Modules) ≫
      (Scheme.Modules.pullbackComp s.left θ).inv.app (𝟙_ Z.left.Modules) ≫
      (@asIso _ _ _ _ ((pback s.left).map projO) hOiso).inv
  have hψD : ψ_D = (ρ_ C).inv ≫ (eC ⊗ₘ eO) ≫
      inv (Functor.OplaxMonoidal.δ (pback s.left) ((pback θ).obj C) B) ≫
      (pback s.left).map φ_ker ≫ s.left.conormalObjIsoPullbackKer.inv := rfl
  have hqZ_tens : (pback qZ).map (eC ⊗ₘ eO) ≫
      Functor.OplaxMonoidal.δ (pback qZ) ((pback s.left).obj ((pback θ).obj C))
        ((pback s.left).obj B) =
      Functor.OplaxMonoidal.δ (pback qZ) C (𝟙_ Z.left.Modules) ≫
        ((pback qZ).map eC ⊗ₘ (pback qZ).map eO) :=
    (Functor.OplaxMonoidal.δ_natural (pback qZ) eC eO).symm
  have hqZ_tens_inv : (pback qZ).map (eC ⊗ₘ eO) =
      Functor.OplaxMonoidal.δ (pback qZ) C (𝟙_ Z.left.Modules) ≫
        ((pback qZ).map eC ⊗ₘ (pback qZ).map eO) ≫
        inv (Functor.OplaxMonoidal.δ (pback qZ) ((pback s.left).obj ((pback θ).obj C))
          ((pback s.left).obj B)) := by
    rw [← Category.assoc, ← hqZ_tens, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have hlin_smul : (𝟙 ((pback qZ).obj ((pback s.left).obj ((pback θ).obj C))) ⊗ₘ linB_Z) =
      globalSectionsSmul _ wZ := by
    rw [hlinB_Z, MonoidalCategory.id_tensorHom, globalSectionsSmul_whiskerLeft]
  rw [hlin_smul] at hcore
  simp only [Functor.map_comp, Category.assoc] at hcore
  rw [hψD]
  simp only [Functor.map_comp, Category.assoc]
  rw [hqZ_tens_inv]
  simp only [Category.assoc]
  rw [← hcore, ← globalSectionsSmul_naturality_assoc ((pback qZ).map eC ⊗ₘ (pback qZ).map eO),
    ← globalSectionsSmul_naturality_assoc (Functor.OplaxMonoidal.δ (pback qZ) C (𝟙_ Z.left.Modules)),
    ← globalSectionsSmul_naturality_assoc ((pback qZ).map (ρ_ C).inv)]

end HodgeAtoms
