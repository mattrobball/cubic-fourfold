module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.master_fixed_normal_z.projective_completion_conormal_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_square_flat_iso
import StacksFrontier.AlgebraicGeometry.Quot.PolarizedStackIsom
import StacksFrontier.Topology.Sheaves.Modules.ModuleGlueing.PullbackChartRefine
import TauCeti.AlgebraicGeometry.IdealSheaf.Module
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory Scheme.Modules Opposite
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms

set_option quotPrecheck false

local notation "pback" => Scheme.Modules.pullback

/-- Transporting the tautological pairing `p^* C ⊗ L_P ⟶ 𝒪_P` along a morphism `e : D ⟶ P`
and an identification `uB : L_D ≅ e^* L_P` gives the tautological pairing
`(e ≫ p)^* C ⊗ L_D ⟶ 𝒪_D`. -/
theorem tautologicalPairing_transport {Z D P : Scheme.{0}}
    (p : P ⟶ Z) (e : D ⟶ P)
    (C : Z.Modules) (L_P : P.Modules) (L_D : D.Modules)
    (uB : L_D ≅ (pback e).obj L_P)
    (projN_P : L_P ⟶ (pback p).obj ((ihom C).obj (𝟙_ Z.Modules)))
    (projN_D : L_D ⟶ (pback (e ≫ p)).obj ((ihom C).obj (𝟙_ Z.Modules)))
    (hprojN : projN_D = uB.hom ≫ (pback e).map projN_P ≫
      (Scheme.Modules.pullbackComp e p).hom.app ((ihom C).obj (𝟙_ Z.Modules))) :
    ((Scheme.Modules.pullbackComp e p).inv.app C ⊗ₘ uB.hom) ≫
      inv (Functor.OplaxMonoidal.δ (pback e) ((pback p).obj C) L_P) ≫
      (pback e).map
        (((pback p).obj C ◁ projN_P) ≫
          inv (Functor.OplaxMonoidal.δ (pback p) C ((ihom C).obj (𝟙_ Z.Modules))) ≫
          (pback p).map ((ihom.ev C).app (𝟙_ Z.Modules)) ≫
          (Scheme.Modules.pullbackObjUnitIso p).hom) ≫
      (Scheme.Modules.pullbackObjUnitIso e).hom =
    ((pback (e ≫ p)).obj C ◁ projN_D) ≫
      inv (Functor.OplaxMonoidal.δ (pback (e ≫ p)) C ((ihom C).obj (𝟙_ Z.Modules))) ≫
      (pback (e ≫ p)).map ((ihom.ev C).app (𝟙_ Z.Modules)) ≫
      (Scheme.Modules.pullbackObjUnitIso (e ≫ p)).hom := by
  let N : Z.Modules := (ihom C).obj (𝟙_ Z.Modules)
  rw [Functor.map_comp_assoc, Functor.map_comp_assoc, Functor.map_comp_assoc]
  have hinvδ_nat : inv (Functor.OplaxMonoidal.δ (pback e) ((pback p).obj C) L_P) ≫
      (pback e).map ((pback p).obj C ◁ projN_P) =
      ((pback e).obj ((pback p).obj C) ◁ (pback e).map projN_P) ≫
      inv (Functor.OplaxMonoidal.δ (pback e) ((pback p).obj C) ((pback p).obj N)) := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv]
    exact (Functor.OplaxMonoidal.δ_natural_right (pback e) _ projN_P).symm
  rw [reassoc_of% hinvδ_nat]
  have hcomp_inv : ((Scheme.Modules.pullbackComp e p).inv.app C ⊗ₘ
        (Scheme.Modules.pullbackComp e p).inv.app N) ≫
      inv (Functor.OplaxMonoidal.δ (pback e) ((pback p).obj C) ((pback p).obj N)) ≫
      (pback e).map (inv (Functor.OplaxMonoidal.δ (pback p) C N)) =
      inv (Functor.OplaxMonoidal.δ (pback (e ≫ p)) C N) ≫
        (Scheme.Modules.pullbackComp e p).inv.app (C ⊗ N) := by
    have h := Scheme.Modules.inv_δ_comp_pullbackComp_hom_app e p C N
    have h1 := congrArg (fun t =>
      ((Scheme.Modules.pullbackComp e p).inv.app C ⊗ₘ
        (Scheme.Modules.pullbackComp e p).inv.app N) ≫ t ≫
      (Scheme.Modules.pullbackComp e p).inv.app (C ⊗ N)) h.symm
    rw [← Category.assoc, ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
      Iso.inv_hom_id_app, Iso.inv_hom_id_app, MonoidalCategory.id_tensorHom_id, Category.id_comp,
      Category.assoc, Category.assoc, Iso.hom_inv_id_app] at h1
    dsimp only [Functor.comp_obj] at h1
    rw [Category.comp_id] at h1
    exact h1.symm
  have hmid : ((Scheme.Modules.pullbackComp e p).inv.app C ⊗ₘ uB.hom) ≫
      ((pback e).obj ((pback p).obj C) ◁ (pback e).map projN_P) =
      ((pback (e ≫ p)).obj C ◁ projN_D) ≫
      ((Scheme.Modules.pullbackComp e p).inv.app C ⊗ₘ
        (Scheme.Modules.pullbackComp e p).inv.app N) := by
    have hN' : uB.hom ≫ (pback e).map projN_P =
        projN_D ≫ (Scheme.Modules.pullbackComp e p).inv.app N := by
      rw [hprojN, Category.assoc, Category.assoc, Iso.hom_inv_id_app]
      change uB.hom ≫ (pback e).map projN_P =
        uB.hom ≫ (pback e).map projN_P ≫ 𝟙 ((pback e).obj ((pback p).obj N))
      rw [Category.comp_id]
    have hmid_gen : ∀ {X₁ X₂ Y₁ Y₂ Y₃ Y₄ : D.Modules}
        (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) (h : Y₂ ⟶ Y₃) (k : Y₁ ⟶ Y₄) (l : Y₄ ⟶ Y₃),
        g ≫ h = k ≫ l → (f ⊗ₘ g) ≫ (X₂ ◁ h) = (X₁ ◁ k) ≫ (f ⊗ₘ l) := by
      intro X₁ X₂ Y₁ Y₂ Y₃ Y₄ f g h k l hgh
      rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def, Category.assoc,
        ← MonoidalCategory.whiskerLeft_comp, hgh, MonoidalCategory.whiskerLeft_comp,
        ← Category.assoc (X₁ ◁ k), MonoidalCategory.whisker_exchange, Category.assoc]
    exact hmid_gen _ _ _ _ _ hN'
  rw [← Category.assoc ((Scheme.Modules.pullbackComp e p).inv.app C ⊗ₘ uB.hom),
    hmid, Category.assoc, reassoc_of% hcomp_inv]
  have hnat_ev :
      (pback (e ≫ p)).map ((ihom.ev C).app (𝟙_ Z.Modules)) ≫
        (Scheme.Modules.pullbackComp e p).inv.app (𝟙_ Z.Modules) =
      (Scheme.Modules.pullbackComp e p).inv.app (C ⊗ N) ≫
        (pback e).map ((pback p).map ((ihom.ev C).app (𝟙_ Z.Modules))) :=
    (Scheme.Modules.pullbackComp e p).inv.naturality ((ihom.ev C).app (𝟙_ Z.Modules))
  rw [reassoc_of% hnat_ev.symm, Scheme.Modules.pullbackObjUnitIso_comp e p]

set_option backward.isDefEq.respectTransparency false in
/-- For a closed immersion `s : Z ⟶ D` and an isomorphism `e : D ≅ P`, the conormal square map
for `s ≫ e.hom = 𝟙 Z ≫ (s ≫ e.hom)` induces an isomorphism `(s ≫ e.hom).conormal ≅ s.conormal`
compatible with the pullback of ideal sheaves. -/
theorem conormalSquareMap_id_transport {Z D P : Scheme.{0}}
    (e : D ≅ P) (s : Z ⟶ D) [IsClosedImmersion s] :
    ∃ (e_conorm : (s ≫ e.hom).conormal.obj ≅ s.conormal.obj)
      (Φ : (pback e.hom).obj (s ≫ e.hom).ker.sheaf ⟶ s.ker.sheaf),
      Φ ≫ s.ker.sheafι =
        (pback e.hom).map (s ≫ e.hom).ker.sheafι ≫ (Scheme.Modules.pullbackObjUnitIso e.hom).hom ∧
      (s ≫ e.hom).conormalObjIsoPullbackKer.inv ≫ e_conorm.hom =
        (Scheme.Modules.pullbackComp s e.hom).inv.app (s ≫ e.hom).ker.sheaf ≫
          (pback s).map Φ ≫ s.conormalObjIsoPullbackKer.inv := by
  let sG := s ≫ e.hom
  have hc_e : s ≫ e.hom = 𝟙 Z ≫ sG := (Category.id_comp sG).symm
  have hsq_e : IsPullback s (𝟙 Z) e.hom sG := by
    have : IsIso e.hom := inferInstance
    have : IsIso (𝟙 Z) := inferInstance
    exact IsPullback.of_vert_isIso ⟨hc_e⟩
  have hiso_conorm : IsIso (Stack.conormalSquareMap hc_e) := conormalSquareFlatIso hsq_e
  let e_conorm : (sG.conormal.obj : Z.Modules) ≅ (s.conormal.obj : Z.Modules) :=
    ((Scheme.Modules.pullbackId Z).app sG.conormal.obj).symm ≪≫
      @asIso _ _ _ _ (Stack.conormalSquareMap hc_e) hiso_conorm
  obtain ⟨Φ, hΦ_ι, hsq⟩ := Stack.conormalSquareMap_spec hc_e
  refine ⟨e_conorm, Φ, hΦ_ι, ?_⟩
  dsimp only [e_conorm, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, asIso_hom]
  rw [hsq]
  have hnat_id := (Scheme.Modules.pullbackId Z).inv.naturality sG.conormalObjIsoPullbackKer.inv
  dsimp only [Functor.id_map] at hnat_id
  rw [← Category.assoc, hnat_id, Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp]
  have hunit_id : (Scheme.Modules.pullbackId Z).inv.app ((pback sG).obj sG.ker.sheaf) ≫
      (Scheme.Modules.pullbackComp (𝟙 Z) sG).hom.app sG.ker.sheaf ≫
      (Scheme.Modules.pullbackCongr hc_e.symm).hom.app sG.ker.sheaf =
      𝟙 ((pback sG).obj sG.ker.sheaf) := by
    have hru := Scheme.Modules.pseudofunctor_right_unitality_app sG sG.ker.sheaf
    have hcongr : (Scheme.Modules.pullbackCongr hc_e.symm).hom.app sG.ker.sheaf =
        eqToHom (by rw [hc_e.symm]) :=
      congrArg Iso.hom
        (Stacks.AlgebraicGeometry.Scheme.Modules.pullbackCongr_app_eq_eqToIso
          hc_e.symm sG.ker.sheaf)
    rw [hcongr, ← hru, Iso.hom_inv_id_app_assoc, Iso.inv_hom_id_app]
    rfl
  rw [reassoc_of% hunit_id]

set_option backward.isDefEq.respectTransparency false in
/-- General transport of a tautological conormal map along an isomorphism `e : D ≅ P` over `Z`. -/
theorem tautologicalConormal_transport_general {Z D P : Scheme.{0}}
    (p : P ⟶ Z) (e : D ≅ P) (s : Z ⟶ D) [IsClosedImmersion s]
    (hsθ : s ≫ e.hom ≫ p = 𝟙 Z)
    (C : Z.Modules) (L_P : P.Modules) (L_D : D.Modules)
    (uB : L_D ≅ (pback e.hom).obj L_P)
    (projN_P : L_P ⟶ (pback p).obj ((ihom C).obj (𝟙_ Z.Modules)))
    (projO_P : L_P ⟶ (pback p).obj (𝟙_ Z.Modules))
    (projN_D : L_D ⟶ (pback (e.hom ≫ p)).obj ((ihom C).obj (𝟙_ Z.Modules)))
    (projO_D : L_D ⟶ (pback (e.hom ≫ p)).obj (𝟙_ Z.Modules))
    (hprojN : projN_D = uB.hom ≫ (pback e.hom).map projN_P ≫
      (Scheme.Modules.pullbackComp e.hom p).hom.app ((ihom C).obj (𝟙_ Z.Modules)))
    (hprojO : projO_D = uB.hom ≫ (pback e.hom).map projO_P ≫
      (Scheme.Modules.pullbackComp e.hom p).hom.app (𝟙_ Z.Modules))
    (hOiso : IsIso ((pback (s ≫ e.hom)).map projO_P))
    (hOiso_D : IsIso ((pback s).map projO_D))
    (φ_G_ker : (pback p).obj C ⊗ L_P ⟶ (s ≫ e.hom).ker.sheaf)
    (hφG_ι : φ_G_ker ≫ (s ≫ e.hom).ker.sheafι =
      ((pback p).obj C ◁ projN_P) ≫
        inv (Functor.OplaxMonoidal.δ (pback p) C ((ihom C).obj (𝟙_ Z.Modules))) ≫
        (pback p).map ((ihom.ev C).app (𝟙_ Z.Modules)) ≫
        (Scheme.Modules.pullbackObjUnitIso p).hom) :
    have hsG : (s ≫ e.hom) ≫ p = 𝟙 Z := by rw [Category.assoc]; exact hsθ
    ∃ (e_conorm : (s ≫ e.hom).conormal.obj ≅ s.conormal.obj)
      (φ_D_ker : (pback (e.hom ≫ p)).obj C ⊗ L_D ⟶ s.ker.sheaf),
      φ_D_ker ≫ s.ker.sheafι =
        ((pback (e.hom ≫ p)).obj C ◁ projN_D) ≫
          inv (Functor.OplaxMonoidal.δ (pback (e.hom ≫ p)) C ((ihom C).obj (𝟙_ Z.Modules))) ≫
          (pback (e.hom ≫ p)).map ((ihom.ev C).app (𝟙_ Z.Modules)) ≫
          (Scheme.Modules.pullbackObjUnitIso (e.hom ≫ p)).hom ∧
      ((ρ_ C).inv ≫
          (((Scheme.Modules.pullbackId Z).inv.app C ≫
              (Scheme.Modules.pullbackCongr hsG.symm).hom.app C ≫
              (Scheme.Modules.pullbackComp (s ≫ e.hom) p).inv.app C) ⊗ₘ
            ((Scheme.Modules.pullbackId Z).inv.app (𝟙_ Z.Modules) ≫
              (Scheme.Modules.pullbackCongr hsG.symm).hom.app (𝟙_ Z.Modules) ≫
              (Scheme.Modules.pullbackComp (s ≫ e.hom) p).inv.app (𝟙_ Z.Modules) ≫
              (@asIso _ _ _ _ ((pback (s ≫ e.hom)).map projO_P) hOiso).inv)) ≫
          inv (Functor.OplaxMonoidal.δ (pback (s ≫ e.hom)) ((pback p).obj C) L_P) ≫
          (pback (s ≫ e.hom)).map φ_G_ker ≫
          (s ≫ e.hom).conormalObjIsoPullbackKer.inv) ≫ e_conorm.hom =
        (ρ_ C).inv ≫
          (((Scheme.Modules.pullbackId Z).inv.app C ≫
              (Scheme.Modules.pullbackCongr hsθ.symm).hom.app C ≫
              (Scheme.Modules.pullbackComp s (e.hom ≫ p)).inv.app C) ⊗ₘ
            ((Scheme.Modules.pullbackId Z).inv.app (𝟙_ Z.Modules) ≫
              (Scheme.Modules.pullbackCongr hsθ.symm).hom.app (𝟙_ Z.Modules) ≫
              (Scheme.Modules.pullbackComp s (e.hom ≫ p)).inv.app (𝟙_ Z.Modules) ≫
              (@asIso _ _ _ _ ((pback s).map projO_D) hOiso_D).inv)) ≫
          inv (Functor.OplaxMonoidal.δ (pback s) ((pback (e.hom ≫ p)).obj C) L_D) ≫
          (pback s).map φ_D_ker ≫
          s.conormalObjIsoPullbackKer.inv := by
  intro hsG
  let θ := e.hom ≫ p
  let sG := s ≫ e.hom
  obtain ⟨e_conorm, Φ_e, hΦe_ι, he_conorm_eq⟩ := conormalSquareMap_id_transport e s
  let uC : (pback θ).obj C ≅ (pback e.hom).obj ((pback p).obj C) :=
    (Scheme.Modules.pullbackComp e.hom p).symm.app C
  let φ_D_ker : (pback θ).obj C ⊗ L_D ⟶ s.ker.sheaf :=
    (uC.hom ⊗ₘ uB.hom) ≫
      inv (Functor.OplaxMonoidal.δ (pback e.hom) ((pback p).obj C) L_P) ≫
      (pback e.hom).map φ_G_ker ≫ Φ_e
  have hφD_ι : φ_D_ker ≫ s.ker.sheafι =
      ((pback θ).obj C ◁ projN_D) ≫
        inv (Functor.OplaxMonoidal.δ (pback θ) C ((ihom C).obj (𝟙_ Z.Modules))) ≫
        (pback θ).map ((ihom.ev C).app (𝟙_ Z.Modules)) ≫
        (Scheme.Modules.pullbackObjUnitIso θ).hom := by
    dsimp only [φ_D_ker]
    rw [Category.assoc (f := uC.hom ⊗ₘ uB.hom),
      Category.assoc (f := inv (Functor.OplaxMonoidal.δ (pback e.hom) ((pback p).obj C) L_P)),
      Category.assoc (f := (pback e.hom).map φ_G_ker),
      hΦe_ι, ← Functor.map_comp_assoc, hφG_ι]
    exact tautologicalPairing_transport p e.hom C L_P L_D uB projN_P projN_D hprojN
  refine ⟨e_conorm, φ_D_ker, hφD_ι, ?_⟩
  have hmap_sG (M₁ M₂ : P.Modules) (f : M₁ ⟶ M₂) :
      (pback s).map ((pback e.hom).map f) =
        (Scheme.Modules.pullbackComp s e.hom).hom.app M₁ ≫
        (pback sG).map f ≫
        (Scheme.Modules.pullbackComp s e.hom).inv.app M₂ := by
    have hnat := (Scheme.Modules.pullbackComp s e.hom).hom.naturality f
    dsimp only [Functor.comp_map] at hnat
    rw [← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  have hassoc_inv (M : Z.Modules) :
      (Scheme.Modules.pullbackCongr hsG.symm).hom.app M ≫
        (Scheme.Modules.pullbackComp sG p).inv.app M ≫
        (Scheme.Modules.pullbackComp s e.hom).inv.app ((pback p).obj M) =
      (Scheme.Modules.pullbackCongr hsθ.symm).hom.app M ≫
        (Scheme.Modules.pullbackComp s θ).inv.app M ≫
        (pback s).map ((Scheme.Modules.pullbackComp e.hom p).inv.app M) := by
    have he_assoc : (s ≫ e.hom) ≫ p = s ≫ e.hom ≫ p := Category.assoc s e.hom p
    have hsplit : (Scheme.Modules.pullbackCongr hsG.symm).hom.app M =
        (Scheme.Modules.pullbackCongr hsθ.symm).hom.app M ≫
          (Scheme.Modules.pullbackCongr he_assoc.symm).hom.app M :=
      (Stacks.AlgebraicGeometry.Scheme.Modules.pullbackCongr_hom_app_trans
        hsθ.symm he_assoc.symm M).symm
    rw [hsplit, Category.assoc (f := (Scheme.Modules.pullbackCongr hsθ.symm).hom.app M)]
    congr 1
    rw [Stacks.AlgebraicGeometry.Scheme.Modules.pullbackCongr_symm_hom_app]
    exact Stacks.AlgebraicGeometry.Scheme.Modules.pullbackComp_assoc_inv_app s e.hom p M
  let trS (M : P.Modules) : (pback sG).obj M ≅ (pback s).obj ((pback e.hom).obj M) :=
    (Scheme.Modules.pullbackComp s e.hom).symm.app M
  have htrS_tensor :
      inv (Functor.OplaxMonoidal.δ (pback sG) ((pback p).obj C) L_P) ≫
        (trS ((pback p).obj C ⊗ L_P)).hom =
      ((trS ((pback p).obj C)).hom ⊗ₘ (trS L_P).hom) ≫
        inv (Functor.OplaxMonoidal.δ (pback s) ((pback e.hom).obj ((pback p).obj C))
          ((pback e.hom).obj L_P)) ≫
        (pback s).map (inv (Functor.OplaxMonoidal.δ (pback e.hom) ((pback p).obj C) L_P)) := by
    have h := Scheme.Modules.inv_δ_comp_pullbackComp_hom_app s e.hom ((pback p).obj C) L_P
    have h1 := congrArg (fun t =>
      ((Scheme.Modules.pullbackComp s e.hom).inv.app ((pback p).obj C) ⊗ₘ
        (Scheme.Modules.pullbackComp s e.hom).inv.app L_P) ≫ t ≫
      (Scheme.Modules.pullbackComp s e.hom).inv.app ((pback p).obj C ⊗ L_P)) h.symm
    rw [← Category.assoc, ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
      Iso.inv_hom_id_app, Iso.inv_hom_id_app, MonoidalCategory.id_tensorHom_id, Category.id_comp,
      Category.assoc, Category.assoc, Iso.hom_inv_id_app] at h1
    dsimp only [Functor.comp_obj] at h1
    rw [Category.comp_id] at h1
    exact h1
  have hC_fac :
      ((Scheme.Modules.pullbackId Z).inv.app C ≫
          (Scheme.Modules.pullbackCongr hsG.symm).hom.app C ≫
          (Scheme.Modules.pullbackComp sG p).inv.app C) ≫
        (trS ((pback p).obj C)).hom =
      ((Scheme.Modules.pullbackId Z).inv.app C ≫
          (Scheme.Modules.pullbackCongr hsθ.symm).hom.app C ≫
          (Scheme.Modules.pullbackComp s θ).inv.app C) ≫
        (pback s).map uC.hom := by
    dsimp only [trS, uC, Iso.app_hom, Iso.symm_hom]
    rw [Category.assoc (f := (Scheme.Modules.pullbackId Z).inv.app C),
      Category.assoc (f := (Scheme.Modules.pullbackCongr hsG.symm).hom.app C),
      Category.assoc (f := (Scheme.Modules.pullbackId Z).inv.app C),
      Category.assoc (f := (Scheme.Modules.pullbackCongr hsθ.symm).hom.app C)]
    exact congrArg ((Scheme.Modules.pullbackId Z).inv.app C ≫ ·) (hassoc_inv C)
  have hO_fac :
      ((Scheme.Modules.pullbackId Z).inv.app (𝟙_ Z.Modules) ≫
          (Scheme.Modules.pullbackCongr hsG.symm).hom.app (𝟙_ Z.Modules) ≫
          (Scheme.Modules.pullbackComp sG p).inv.app (𝟙_ Z.Modules) ≫
          (@asIso _ _ _ _ ((pback sG).map projO_P) hOiso).inv) ≫
        (trS L_P).hom =
      ((Scheme.Modules.pullbackId Z).inv.app (𝟙_ Z.Modules) ≫
          (Scheme.Modules.pullbackCongr hsθ.symm).hom.app (𝟙_ Z.Modules) ≫
          (Scheme.Modules.pullbackComp s θ).inv.app (𝟙_ Z.Modules) ≫
          (@asIso _ _ _ _ ((pback s).map projO_D) hOiso_D).inv) ≫
        (pback s).map uB.hom := by
    have hprojO_s : (pback s).map uB.hom ≫ (trS L_P).inv ≫
        (pback sG).map projO_P ≫ (trS ((pback p).obj (𝟙_ Z.Modules))).hom =
        (pback s).map projO_D ≫ (pback s).map ((Scheme.Modules.pullbackComp e.hom p).inv.app (𝟙_ Z.Modules)) := by
      dsimp only [trS, Iso.app_hom, Iso.app_inv, Iso.symm_hom, Iso.symm_inv]
      rw [← hmap_sG _ _ projO_P, ← Functor.map_comp, ← Functor.map_comp]
      congr 1
      rw [hprojO, Category.assoc, Category.assoc, Iso.hom_inv_id_app]
      dsimp only [Functor.comp_obj]
      rw [Category.comp_id]
    have : IsIso ((trS L_P).inv ≫ (pback sG).map projO_P ≫
        (trS ((pback p).obj (𝟙_ Z.Modules))).hom) := inferInstance
    apply (cancel_mono ((trS L_P).inv ≫ (pback sG).map projO_P ≫
      (trS ((pback p).obj (𝟙_ Z.Modules))).hom)).mp
    rw [Category.assoc (f := (Scheme.Modules.pullbackId Z).inv.app (𝟙_ Z.Modules) ≫ _),
      Category.assoc (f := (Scheme.Modules.pullbackId Z).inv.app (𝟙_ Z.Modules)),
      Category.assoc (f := (Scheme.Modules.pullbackCongr hsG.symm).hom.app (𝟙_ Z.Modules)),
      Category.assoc (f := (Scheme.Modules.pullbackComp sG p).inv.app (𝟙_ Z.Modules)),
      Iso.hom_inv_id_assoc]
    have hcancelG : (@asIso _ _ _ _ ((pback sG).map projO_P) hOiso).inv ≫
        (pback sG).map projO_P = 𝟙 _ :=
      (@asIso _ _ _ _ ((pback sG).map projO_P) hOiso).inv_hom_id
    rw [reassoc_of% hcancelG]
    rw [Category.assoc (f := (Scheme.Modules.pullbackId Z).inv.app (𝟙_ Z.Modules) ≫ _),
      Category.assoc (f := (Scheme.Modules.pullbackId Z).inv.app (𝟙_ Z.Modules)),
      Category.assoc (f := (Scheme.Modules.pullbackCongr hsθ.symm).hom.app (𝟙_ Z.Modules)),
      Category.assoc (f := (Scheme.Modules.pullbackComp s θ).inv.app (𝟙_ Z.Modules)),
      hprojO_s]
    have hcancelD : (@asIso _ _ _ _ ((pback s).map projO_D) hOiso_D).inv ≫
        (pback s).map projO_D = 𝟙 _ :=
      (@asIso _ _ _ _ ((pback s).map projO_D) hOiso_D).inv_hom_id
    rw [reassoc_of% hcancelD]
    dsimp only [trS, Iso.app_hom, Iso.symm_hom]
    exact congrArg ((Scheme.Modules.pullbackId Z).inv.app (𝟙_ Z.Modules) ≫ ·)
      (hassoc_inv (𝟙_ Z.Modules))
  rw [Category.assoc (f := (ρ_ C).inv),
    Category.assoc (f := (_ ⊗ₘ _)),
    Category.assoc (f := inv (Functor.OplaxMonoidal.δ (pback sG) _ _)),
    Category.assoc (f := (pback sG).map φ_G_ker),
    he_conorm_eq]
  have htrS_nat : (pback sG).map φ_G_ker ≫
      (Scheme.Modules.pullbackComp s e.hom).inv.app (s ≫ e.hom).ker.sheaf =
      (trS ((pback p).obj C ⊗ L_P)).hom ≫ (pback s).map ((pback e.hom).map φ_G_ker) := by
    dsimp only [trS, Iso.app_hom, Iso.symm_hom]
    have hnat := (Scheme.Modules.pullbackComp s e.hom).inv.naturality φ_G_ker
    dsimp only [Functor.comp_map] at hnat
    exact hnat
  rw [reassoc_of% htrS_nat, reassoc_of% htrS_tensor]
  rw [MonoidalCategory.tensorHom_comp_tensorHom_assoc, hC_fac, hO_fac,
    ← MonoidalCategory.tensorHom_comp_tensorHom_assoc]
  have hinvδ_nat : ((pback s).map uC.hom ⊗ₘ (pback s).map uB.hom) ≫
      inv (Functor.OplaxMonoidal.δ (pback s) ((pback e.hom).obj ((pback p).obj C))
        ((pback e.hom).obj L_P)) =
      inv (Functor.OplaxMonoidal.δ (pback s) ((pback θ).obj C) L_D) ≫
        (pback s).map (uC.hom ⊗ₘ uB.hom) := by
    rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
    exact Functor.OplaxMonoidal.δ_natural (pback s) uC.hom uB.hom
  rw [reassoc_of% hinvδ_nat, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc,
    Category.assoc (f := uC.hom ⊗ₘ uB.hom),
    Category.assoc (f := uC.hom ⊗ₘ uB.hom),
    Category.assoc (f := inv (Functor.OplaxMonoidal.δ (pback e.hom) ((pback p).obj C) L_P))]

/-- Transporting `projectiveCompletionZeroConormalMap` along an isomorphism `eHat : D ≅ P(C^∨ ⊞ 𝒪_Z)`
recovers the tautological conormal map constructed directly on `D`. -/
theorem projectiveCompletion_transport_conormal {Z D : Scheme.{0}}
    (C : FiniteLocallyFreeSheaf Z)
    (hE : Scheme.Modules.isFiniteLocallyFree Z ((ihom C.obj).obj (𝟙_ Z.Modules) ⊞ 𝟙_ Z.Modules))
    (eHat : D ≅ Scheme.Modules.projectiveBundle
      ((Stack.dualQuasicoherent (⟨(ihom C.obj).obj (𝟙_ Z.Modules) ⊞ 𝟙_ Z.Modules, hE⟩ :
        FiniteLocallyFreeSheaf Z)).obj : Z.Modules))
    (s : Z ⟶ D) [IsClosedImmersion s]
    (hsθ : s ≫ eHat.hom ≫ Scheme.Modules.projectiveBundleπ
      ((Stack.dualQuasicoherent (⟨(ihom C.obj).obj (𝟙_ Z.Modules) ⊞ 𝟙_ Z.Modules, hE⟩ :
        FiniteLocallyFreeSheaf Z)).obj : Z.Modules) = 𝟙 Z)
    (hN0 : (pback (s ≫ eHat.hom)).map
      (Stack.schemeTautologicalIncl (⟨(ihom C.obj).obj (𝟙_ Z.Modules) ⊞ 𝟙_ Z.Modules, hE⟩ :
        FiniteLocallyFreeSheaf Z) ≫
        (pback (Scheme.Modules.projectiveBundleπ
          ((Stack.dualQuasicoherent (⟨(ihom C.obj).obj (𝟙_ Z.Modules) ⊞ 𝟙_ Z.Modules, hE⟩ :
            FiniteLocallyFreeSheaf Z)).obj : Z.Modules))).map biprod.fst) = 0)
    (hOiso : IsIso ((pback (s ≫ eHat.hom)).map
      (Stack.schemeTautologicalIncl (⟨(ihom C.obj).obj (𝟙_ Z.Modules) ⊞ 𝟙_ Z.Modules, hE⟩ :
        FiniteLocallyFreeSheaf Z) ≫
        (pback (Scheme.Modules.projectiveBundleπ
          ((Stack.dualQuasicoherent (⟨(ihom C.obj).obj (𝟙_ Z.Modules) ⊞ 𝟙_ Z.Modules, hE⟩ :
            FiniteLocallyFreeSheaf Z)).obj : Z.Modules))).map biprod.snd))) :
    let Eflf : FiniteLocallyFreeSheaf Z := ⟨(ihom C.obj).obj (𝟙_ Z.Modules) ⊞ 𝟙_ Z.Modules, hE⟩
    let G := Stack.dualQuasicoherent Eflf
    let p := Scheme.Modules.projectiveBundleπ (G.obj : Z.Modules)
    let θ := eHat.hom ≫ p
    let tline := Stack.schemeTautologicalLine G
    let B := (InvertibleSheaf.pullback eHat.hom).obj tline
    let inclusion : B.obj ⟶ (pback θ).obj Eflf.obj :=
      eqToHom (InvertibleSheaf.pullback_obj_obj eHat.hom tline) ≫
        (pback eHat.hom).map (Stack.schemeTautologicalIncl Eflf) ≫
        (Scheme.Modules.pullbackComp eHat.hom p).hom.app Eflf.obj
    let projN_D : B.obj ⟶ (pback θ).obj ((ihom C.obj).obj (𝟙_ Z.Modules)) :=
      inclusion ≫ (pback θ).map biprod.fst
    let projO_D : B.obj ⟶ (pback θ).obj (𝟙_ Z.Modules) :=
      inclusion ≫ (pback θ).map biprod.snd
    have hsG : (s ≫ eHat.hom) ≫ p = 𝟙 Z := by rw [Category.assoc]; exact hsθ
    ∃ (_hN0_D : (pback s).map projN_D = 0)
      (hOiso_D : IsIso ((pback s).map projO_D))
      (e_conorm : (s ≫ eHat.hom).conormal.obj ≅ s.conormal.obj)
      (φ_D_ker : (pback θ).obj C.obj ⊗ B.obj ⟶ s.ker.sheaf),
      φ_D_ker ≫ s.ker.sheafι =
        ((pback θ).obj C.obj ◁ projN_D) ≫
          inv (Functor.OplaxMonoidal.δ (pback θ) C.obj ((ihom C.obj).obj (𝟙_ Z.Modules))) ≫
          (pback θ).map ((ihom.ev C.obj).app (𝟙_ Z.Modules)) ≫
          (Scheme.Modules.pullbackObjUnitIso θ).hom ∧
      projectiveCompletionZeroConormalMap C hE (s ≫ eHat.hom) hsG hN0 hOiso ≫ e_conorm.hom =
        (ρ_ C.obj).inv ≫
          (((Scheme.Modules.pullbackId Z).inv.app C.obj ≫
              (Scheme.Modules.pullbackCongr hsθ.symm).hom.app C.obj ≫
              (Scheme.Modules.pullbackComp s θ).inv.app C.obj) ⊗ₘ
            ((Scheme.Modules.pullbackId Z).inv.app (𝟙_ Z.Modules) ≫
              (Scheme.Modules.pullbackCongr hsθ.symm).hom.app (𝟙_ Z.Modules) ≫
              (Scheme.Modules.pullbackComp s θ).inv.app (𝟙_ Z.Modules) ≫
              (@asIso _ _ _ _ ((pback s).map projO_D) hOiso_D).inv)) ≫
          inv (Functor.OplaxMonoidal.δ (pback s) ((pback θ).obj C.obj) B.obj) ≫
          (pback s).map φ_D_ker ≫
          s.conormalObjIsoPullbackKer.inv := by
  intro Eflf G p θ tline B inclusion projN_D projO_D hsG
  let N : Z.Modules := (ihom C.obj).obj (𝟙_ Z.Modules)
  let sG := s ≫ eHat.hom
  let projN_G : tline.obj ⟶ (pback p).obj N :=
    Stack.schemeTautologicalIncl Eflf ≫ (pback p).map biprod.fst
  let projO_G : tline.obj ⟶ (pback p).obj (𝟙_ Z.Modules) :=
    Stack.schemeTautologicalIncl Eflf ≫ (pback p).map biprod.snd
  have hprojN_eq : projN_D =
      (eqToIso (InvertibleSheaf.pullback_obj_obj eHat.hom tline)).hom ≫
      (pback eHat.hom).map projN_G ≫
      (Scheme.Modules.pullbackComp eHat.hom p).hom.app N := by
    dsimp only [projN_D, inclusion, projN_G, eqToIso.hom]
    have hnat := (Scheme.Modules.pullbackComp eHat.hom p).hom.naturality
      (biprod.fst : N ⊞ 𝟙_ Z.Modules ⟶ N)
    dsimp only [Functor.comp_map] at hnat
    rw [Category.assoc, Category.assoc, ← hnat, Functor.map_comp, Category.assoc]
  have hprojO_eq : projO_D =
      (eqToIso (InvertibleSheaf.pullback_obj_obj eHat.hom tline)).hom ≫
      (pback eHat.hom).map projO_G ≫
      (Scheme.Modules.pullbackComp eHat.hom p).hom.app (𝟙_ Z.Modules) := by
    dsimp only [projO_D, inclusion, projO_G, eqToIso.hom]
    have hnat := (Scheme.Modules.pullbackComp eHat.hom p).hom.naturality
      (biprod.snd : N ⊞ 𝟙_ Z.Modules ⟶ 𝟙_ Z.Modules)
    dsimp only [Functor.comp_map] at hnat
    rw [Category.assoc, Category.assoc, ← hnat, Functor.map_comp, Category.assoc]
  have hmap_sG (M₁ M₂ : _) (f : M₁ ⟶ M₂) :
      (pback s).map ((pback eHat.hom).map f) =
        (Scheme.Modules.pullbackComp s eHat.hom).hom.app M₁ ≫
        (pback sG).map f ≫
        (Scheme.Modules.pullbackComp s eHat.hom).inv.app M₂ := by
    have hnat := (Scheme.Modules.pullbackComp s eHat.hom).hom.naturality f
    dsimp only [Functor.comp_map] at hnat
    rw [← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  have hN0_D : (pback s).map projN_D = 0 := by
    rw [hprojN_eq, Functor.map_comp, Functor.map_comp, hmap_sG _ _ projN_G, hN0,
      zero_comp, comp_zero, zero_comp, comp_zero]
  have hOiso_D : IsIso ((pback s).map projO_D) := by
    rw [hprojO_eq, Functor.map_comp, Functor.map_comp, hmap_sG _ _ projO_G]
    infer_instance
  obtain ⟨φ_G_ker, hφG_ι, hψG⟩ := projectiveCompletionZeroConormalMap_spec C hE sG hsG hN0 hOiso
  obtain ⟨e_conorm, φ_D_ker, hφD_ι, htr⟩ := tautologicalConormal_transport_general p eHat s hsθ
    C.obj tline.obj B.obj (eqToIso (InvertibleSheaf.pullback_obj_obj eHat.hom tline))
    projN_G projO_G projN_D projO_D hprojN_eq hprojO_eq hOiso hOiso_D φ_G_ker hφG_ι
  refine ⟨hN0_D, hOiso_D, e_conorm, φ_D_ker, hφD_ι, ?_⟩
  rw [hψG]
  exact htr

end HodgeAtoms
