module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_ordered_conormal_determinant
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.frames
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.nodalFrame.smooth.restrictedChartData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.conormal_sheaf.kernel_unit_form
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Sections
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_ordered_conormal_determinant.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.nodalFrame.smooth.smoothLocusSigma
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.sheaf_contraction_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.pullback_wedge_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.pullback_sections_etale
import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Coherence
import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic

public section

open CategoryTheory AlgebraicGeometry Opposite
open Scheme.Modules (pullback pullbackComp pullbackCongr pullbackObjUnitIso
  pullbackExteriorPowerComparison)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

/-- Evaluating `N ⊗ (N ⟹ 𝟙_ Y) ⟶ 𝟙_ Y` on the sections `e.inv 1` and `eDual.inv 1` gives `1`. -/
theorem dualEval_unitIso_one {Y : Scheme.{u}} {N : Y.Modules} (e : N ≅ 𝟙_ Y.Modules) :
    let eDual : (ihom N).obj (𝟙_ Y.Modules) ≅ 𝟙_ Y.Modules :=
      (MonoidalClosed.internalHom.mapIso e.symm.op).app (𝟙_ Y.Modules) ≪≫
        (MonoidalClosed.unitNatIso.app (𝟙_ Y.Modules)).symm
    ((ihom.ev N).app (𝟙_ Y.Modules)).app ⊤
      (Scheme.Modules.tmulRight N (eDual.inv.app ⊤ (1 : Γ(Y, ⊤)))
        (e.inv.app ⊤ (1 : Γ(Y, ⊤)))) = (1 : Γ(Y, ⊤)) := by
  intro eDual
  have h1 := sheafTensorHom_app_tmulRight (Y := Y) ⊤ e.inv eDual.inv (1 : Γ(Y, ⊤)) (1 : Γ(Y, ⊤))
  rw [← h1]
  have h2 := congrArg (fun φ : 𝟙_ Y.Modules ⊗ 𝟙_ Y.Modules ⟶ 𝟙_ Y.Modules =>
      φ.app ⊤ (Scheme.Modules.tmulRight (𝟙_ Y.Modules) (1 : Γ(Y, ⊤)) (1 : Γ(Y, ⊤))))
    (monoidalClosed_ev_unitIso_inv e)
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at h2
  rw [h2]
  erw [Scheme.Modules.leftUnitor_hom_app_tmulRight]
  exact one_smul (Γ(Y, ⊤)) (1 : Γ(Y, ⊤))

set_option backward.isDefEq.respectTransparency false in
/-- Under an ordered conormal determinant trivialization `eE` for a sequence `r : Fin c → A`,
the transported section `Φ_N(eE⁻¹(1))` is the exterior wedge of `c` global sections `sY m` of
`q.conormal.obj` whose images under the conormal-to-differentials map `a_Y` are the pullbacks of
`d(r m)`. -/
theorem orderedConormal_image_eq_differential
    {C S P : Scheme.{u}} {c : ℕ} (p : P ⟶ S) (i : C ⟶ P) [IsClosedImmersion i]
    (A : CommRingCat.{u}) (r : Fin c → A) (a : Spec A ⟶ P) [IsOpenImmersion a]
    (k : Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) ⟶ C)
    (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) i a)
    (eI : (pullback a).obj i.ker.sheaf ≅ tilde (ModuleCat.of A
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))
    (eE : (pullback k).obj ((SheafOfModules.exteriorPower C.sheaf c).obj i.conormal.obj) ≅ 𝟙_ _)
    (hord : IsOrderedConormalDeterminant i r a k sq eI eE) :
    let I := Ideal.span (Set.range (dotProductEquiv A (Fin c) r))
    let Y := Spec (CommRingCat.of (A ⧸ I))
    let q : Y ⟶ Spec A := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
    letI : IsClosedImmersion q :=
      IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
    let adj := Scheme.Modules.pullbackPushforwardAdjunction q
    let η := adj.unit.app (SheafOfModules.unit (Spec A).ringCatSheaf)
    ∀ (a_Y : (q.conormal.obj : Y.Modules) ⟶ (pullback q).obj (schemeDifferentialPair (a ≫ p)).1),
      (∀ (U : (Spec A).Opens) (s : Γ(Limits.kernel η, U)),
        ((adj.homEquiv (Limits.kernel η) ((pullback q).obj (schemeDifferentialPair (a ≫ p)).1)
          ((conormalSheafKernelUnitIso q).inv ≫ a_Y)).app U) s =
          (adj.unit.app (schemeDifferentialPair (a ≫ p)).1).app U
            ((schemeDifferentialPair (a ≫ p)).2.d ((Limits.kernel.ι η).app U s))) →
      let t₁ : (pullback k).obj i.conormal.obj ≅ q.conormal.obj := restrictedConormalIso sq
      let Φ_N : (pullback k).obj ((SheafOfModules.exteriorPower C.sheaf c).obj i.conormal.obj) ≅
          (SheafOfModules.exteriorPower Y.sheaf c).obj q.conormal.obj :=
        asIso ((pullbackExteriorPowerComparison k c).app i.conormal.obj) ≪≫
          (SheafOfModules.exteriorPower Y.sheaf c).mapIso t₁
      ∃ sY : Fin c → Γ(q.conormal.obj, ⊤),
        Φ_N.hom.app ⊤ (eE.inv.app ⊤ (1 : Γ(Y, ⊤))) =
          Scheme.Modules.exteriorPowerSections (M := (q.conormal.obj : Y.Modules)) ⊤ c
            (ModuleCat.exteriorPower.mk sY) ∧
        ∀ m : Fin c,
          (Scheme.Modules.Hom.app a_Y ⊤) (sY m) =
            q.pullbackSections (schemeDifferentialPair (a ≫ p)).1 ⊤
              ((schemeDifferentialPair (a ≫ p)).2.d ((Scheme.ΓSpecIso A).inv (r m))) := by
  intro I Y q adj η a_Y ha_Y t₁ Φ_N
  let E_Y := (pullback q).obj (schemeDifferentialPair (a ≫ p)).1
  have : IsClosedImmersion q :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨hI_compat, heE_eq⟩ := (isOrderedConormalDeterminant_iff i r a k sq eI eE).mp hord
  let F := tilde.functor A
  let u : tilde (ModuleCat.of A A) ≅ 𝟙_ (Spec A).Modules := tildeSelf
  let v : (pullback q).obj ((pullback a).obj i.ker.sheaf) ≅ (pullback k).obj i.conormal.obj :=
    (pullbackComp q a).app i.ker.sheaf ≪≫ (pullbackCongr sq.w.symm).app i.ker.sheaf ≪≫
      ((pullbackComp k i).app i.ker.sheaf).symm ≪≫
      (pullback k).mapIso i.conormalObjIsoPullbackKer.symm
  let rI (m : Fin c) : I := ⟨r m, by
    change r m ∈ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))
    rw [koszulSequenceIdeal_eq_functionalRange]
    exact Ideal.subset_span (by simp [List.mem_ofFn])⟩
  let mk (m : Fin c) : 𝟙_ (Spec A).Modules ⟶ (pullback a).obj i.ker.sheaf :=
    u.inv ≫ F.map (ModuleCat.ofHom (LinearMap.toSpanSingleton A I (rI m))) ≫ eI.inv
  let s (m : Fin c) : Γ((pullback k).obj i.conormal.obj, ⊤) :=
    ((pullbackObjUnitIso q).inv ≫ (pullback q).map (mk m) ≫ v.hom).app ⊤ (1 : Γ(Y, ⊤))
  let sY (m : Fin c) : Γ(q.conormal.obj, ⊤) := t₁.hom.app ⊤ (s m)
  refine ⟨sY, ?_, ?_⟩
  · -- Part 1: Φ_N(eE.inv 1) = exteriorPowerSections ⊤ c (mk sY)
    have hcmp : ((pullbackExteriorPowerComparison k c).app i.conormal.obj).app ⊤
        (eE.inv.app ⊤ (1 : Γ(Y, ⊤))) =
        ((pullback k).obj i.conormal.obj).exteriorPowerSections ⊤ c
          (ModuleCat.exteriorPower.mk s) := by
      rw [Scheme.Modules.exteriorPowerSections_mk]
      exact heE_eq.trans
        (SheafOfModules.exteriorPowerMk_def ((pullback k).obj i.conormal.obj) (op ⊤) s).symm
    have hnat := congrArg (fun φ => φ (ModuleCat.exteriorPower.mk s))
      (((pullback k).obj i.conormal.obj).exteriorPowerSections_naturality t₁.hom ⊤ c)
    simp only [ConcreteCategory.comp_apply, ModuleCat.exteriorPower.map_mk] at hnat
    dsimp only [Φ_N]
    erw [Iso.trans_hom, asIso_hom, Functor.mapIso_hom, Scheme.Modules.Hom.comp_app,
      ConcreteCategory.comp_apply, hcmp]
    exact hnat.symm
  · -- Part 2: a_Y (sY m) = q.pullbackSections (d (ΓSpecIso.inv (r m)))
    intro m
    have hker : q.ker = i.ker.comap a :=
      Scheme.IdealSheafData.ker_eq_comap_of_isPullback i sq.flip
    have : IsIso (i.ker.pullbackSheafHom a) :=
      Scheme.IdealSheafData.isIso_pullbackSheafHom_of_flat i.ker a
    let e_ker : (pullback a).obj i.ker.sheaf ≅ q.ker.sheaf :=
      asIso (i.ker.pullbackSheafHom a) ≪≫
        eqToIso (congrArg Scheme.IdealSheafData.sheaf hker.symm)
    -- `v ≪≫ t₁` cancels the pullback comparisons and `i.conormalObjIsoPullbackKer`.
    have hcongr_symm : ∀ {X₁ X₂ : Scheme.{u}} {g₁ g₂ : X₁ ⟶ X₂} (hw : g₁ = g₂) (M : X₂.Modules),
        (pullbackCongr hw.symm).app M = ((pullbackCongr hw).app M).symm := by
      rintro X₁ X₂ g₁ _ rfl M
      rfl
    have hvt : v.hom ≫ t₁.hom = (pullback q).map e_ker.hom ≫ q.conormalObjIsoPullbackKer.inv := by
      have hcancel4 : ∀ {X₁ X₂ X₃ X₄ X₅ X₆ : Y.Modules}
          (α : X₁ ≅ X₂) (β : X₃ ≅ X₂) (γ : X₄ ≅ X₃) (δ : X₅ ≅ X₄) (ε : X₁ ≅ X₆),
          (α ≪≫ β.symm ≪≫ γ.symm ≪≫ δ.symm).hom ≫
            (δ ≪≫ γ ≪≫ β ≪≫ α.symm ≪≫ ε).hom = ε.hom := by
        intro X₁ X₂ X₃ X₄ X₅ X₆ α β γ δ ε
        simp
      have hv_eq : v = (pullbackComp q a).app i.ker.sheaf ≪≫
          ((pullbackCongr sq.w).app i.ker.sheaf).symm ≪≫
          ((pullbackComp k i).app i.ker.sheaf).symm ≪≫
          ((pullback k).mapIso i.conormalObjIsoPullbackKer).symm := by
        dsimp only [v]
        rw [hcongr_symm sq.w i.ker.sheaf]
        rfl
      have ht_eq : t₁ = (pullback k).mapIso i.conormalObjIsoPullbackKer ≪≫
          (pullbackComp k i).app i.ker.sheaf ≪≫
          (pullbackCongr sq.w).app i.ker.sheaf ≪≫
          ((pullbackComp q a).app i.ker.sheaf).symm ≪≫
          ((pullback q).mapIso e_ker ≪≫ q.conormalObjIsoPullbackKer.symm) := by
        dsimp only [t₁]
        rw [restrictedConormalIso_eq]
      rw [hv_eq, ht_eq]
      exact hcancel4 ((pullbackComp q a).app i.ker.sheaf)
        ((pullbackCongr sq.w).app i.ker.sheaf)
        ((pullbackComp k i).app i.ker.sheaf)
        ((pullback k).mapIso i.conormalObjIsoPullbackKer)
        ((pullback q).mapIso e_ker ≪≫ q.conormalObjIsoPullbackKer.symm)
    -- Build the kernel-unit isomorphism `e_unit : kernel η ≅ q.ker.sheaf` matching `conormalSheafKernelUnitIso q`.
    have hη_comp : η ≫ (Scheme.Modules.pushforward q).map (pullbackObjUnitIso q).hom =
        SheafOfModules.unitToPushforwardObjUnit q.toRingCatSheafHom := by
      dsimp only [η, adj]
      rw [← Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom,
        Adjunction.homEquiv_unit]
      rfl
    have hsheafι_comp : q.ker.sheafι ≫ η = 0 := by
      rw [← cancel_mono ((Scheme.Modules.pushforward q).map (pullbackObjUnitIso q).hom),
        Limits.zero_comp, Category.assoc, hη_comp]
      apply SheafOfModules.Hom.ext
      apply PresheafOfModules.Hom.ext
      funext U
      ext t
      exact (Scheme.Hom.mem_ker_sections_iff q).1 (q.ker.sheafι_app_mem U.unop t)
    let j_unit : q.ker.sheaf ⟶ Limits.kernel η := Limits.kernel.lift η q.ker.sheafι hsheafι_comp
    have hconorm_hom : (conormalSheafKernelUnitIso q).hom =
        q.conormalObjIsoPullbackKer.hom ≫ (pullback q).map j_unit := by
      dsimp only [conormalSheafKernelUnitIso]
      rfl
    have hconorm_inv : (pullback q).map j_unit ≫ (conormalSheafKernelUnitIso q).inv =
        q.conormalObjIsoPullbackKer.inv := by
      rw [← cancel_epi q.conormalObjIsoPullbackKer.hom, ← Category.assoc, ← hconorm_hom,
        Iso.hom_inv_id, Iso.hom_inv_id]
    -- Compute `mk m ≫ e_ker.hom ≫ q.ker.sheafι`.
    have heq_sheafι : ∀ {I₁ I₂ : (Spec A).IdealSheafData} (h : I₁ = I₂),
        eqToHom (congrArg Scheme.IdealSheafData.sheaf h) ≫ I₂.sheafι = I₁.sheafι := by
      rintro I₁ _ rfl
      exact Category.id_comp _
    have heker_sheafι : e_ker.hom ≫ q.ker.sheafι =
        (pullback a).map i.ker.sheafι ≫ (pullbackObjUnitIso a).hom := by
      dsimp only [e_ker]
      rw [Iso.trans_hom, asIso_hom, eqToIso.hom, Category.assoc, heq_sheafι hker.symm,
        i.ker.pullbackSheafHom_sheafι a]
    have hlin : ModuleCat.ofHom (LinearMap.toSpanSingleton A I (rI m)) ≫
        ModuleCat.ofHom (Submodule.subtype I) =
        ModuleCat.ofHom (LinearMap.toSpanSingleton A A (r m)) := by
      ext
      simp [rI]
    have hmk_sheafι : mk m ≫ e_ker.hom ≫ q.ker.sheafι =
        u.inv ≫ F.map (ModuleCat.ofHom (LinearMap.toSpanSingleton A A (r m))) ≫ u.hom := by
      dsimp only [mk]
      rw [Category.assoc, Category.assoc, heker_sheafι, ← hI_compat, Iso.inv_hom_id_assoc]
      change u.inv ≫ F.map (ModuleCat.ofHom (LinearMap.toSpanSingleton A I (rI m))) ≫
          F.map (ModuleCat.ofHom (Submodule.subtype I)) ≫ u.hom = _
      rw [← F.map_comp_assoc, hlin]
    let σ_m : Γ(Limits.kernel η, ⊤) := (mk m ≫ e_ker.hom ≫ j_unit).app ⊤ (1 : Γ(Spec A, ⊤))
    have hι_σ : (Limits.kernel.ι η).app ⊤ σ_m = (Scheme.ΓSpecIso A).inv (r m) := by
      have h1 : (mk m ≫ e_ker.hom ≫ j_unit) ≫ Limits.kernel.ι η =
          mk m ≫ e_ker.hom ≫ q.ker.sheafι := by
        simp only [Category.assoc, j_unit, Limits.kernel.lift_ι]
      have h2 := congrArg (fun φ => φ.app ⊤ (1 : Γ(Spec A, ⊤))) (h1.trans hmk_sheafι)
      simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at h2
      refine h2.trans ?_
      have hto1 : u.inv.app ⊤ (1 : Γ(Spec A, ⊤)) = tilde.toOpen (ModuleCat.of A A) ⊤ (1 : A) := by
        change (1 : Γ(Spec A, ⊤)) = (Scheme.ΓSpecIso A).inv (1 : A)
        rw [map_one]
      have hmap := TauCeti.AlgebraicGeometry.tilde_map_val_app_toOpen
        (ModuleCat.ofHom (LinearMap.toSpanSingleton A A (r m))) ⊤ (1 : A)
      simp only [ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply, one_smul] at hmap
      rw [hto1]
      exact congrArg (u.hom.app ⊤) hmap
    have hsY_eq : sY m =
        (conormalSheafKernelUnitIso q).inv.app ⊤ (q.pullbackSections (Limits.kernel η) ⊤ σ_m) := by
      dsimp only [sY, s]
      have hcomp : ((pullbackObjUnitIso q).inv ≫ (pullback q).map (mk m) ≫ v.hom) ≫ t₁.hom =
          (pullbackObjUnitIso q).inv ≫ (pullback q).map (mk m ≫ e_ker.hom ≫ j_unit) ≫
            (conormalSheafKernelUnitIso q).inv := by
        rw [Category.assoc, Category.assoc, hvt, ← hconorm_inv, ← (pullback q).map_comp_assoc,
          ← (pullback q).map_comp_assoc, Category.assoc]
      have hstep := congrArg (fun φ => φ.app ⊤ (1 : Γ(Y, ⊤))) hcomp
      change t₁.hom.app ⊤ (((pullbackObjUnitIso q).inv ≫ (pullback q).map (mk m) ≫ v.hom).app ⊤ (1 : Γ(Y, ⊤))) = _
      refine hstep.trans ?_
      simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
        Scheme.Hom.pullbackObjUnitIso_inv_app_one]
      exact congrArg ((conormalSheafKernelUnitIso q).inv.app ⊤)
        (Scheme.Hom.pullbackSections_naturality q (𝟙_ (Spec A).Modules) ⊤
          (mk m ≫ e_ker.hom ≫ j_unit) (1 : Γ(Spec A, ⊤)))
    rw [hsY_eq]
    have hadj : (Scheme.Modules.Hom.app a_Y ⊤) ((conormalSheafKernelUnitIso q).inv.app ⊤
        (q.pullbackSections (Limits.kernel η) ⊤ σ_m)) =
        ((adj.homEquiv (Limits.kernel η) ((pullback q).obj (schemeDifferentialPair (a ≫ p)).1)
          ((conormalSheafKernelUnitIso q).inv ≫ a_Y)).app ⊤) σ_m := by
      rw [Scheme.Hom.pullbackSections_apply]
      rfl
    rw [hadj, ha_Y ⊤ σ_m, hι_σ, Scheme.Hom.pullbackSections_apply]

/-- Transporting the pulled-back ambient wedge section `δ` along `Φ_D` produces the exterior wedge
of the pulled-back differentials `q*(d(Fin.snoc r t₀ m))` on `Y = Spec (A ⧸ I)`. -/
theorem ambientWedge_transport_eq
    {C S P : Scheme.{u}} {c : ℕ} (p : P ⟶ S) (i : C ⟶ P)
    (A : CommRingCat.{u}) (r : Fin c → A) (a : Spec A ⟶ P) [IsOpenImmersion a]
    (k : Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) ⟶ C)
    (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) i a)
    (t₀ : A) :
    let I := Ideal.span (Set.range (dotProductEquiv A (Fin c) r))
    let Y := Spec (CommRingCat.of (A ⧸ I))
    let q : Y ⟶ Spec A := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
    let H := (SheafOfModules.exteriorPower P.sheaf (c + 1)).obj (relativeDifferentialSheaf p)
    let w := affineChartWedge p a (Fin.snoc r t₀ : Fin (c + 1) → A)
    let z := a.pullbackSectionsLE H (a ''ᵁ ⊤) ⊤ (a.preimage_image_eq ⊤).ge w
    let δ := ((pullbackComp q a).hom.app H ≫ (pullbackCongr sq.w).inv.app H ≫
      (pullbackComp k i).inv.app H ≫ (pullback k).map
        ((pullbackExteriorPowerComparison i (c + 1)).app (relativeDifferentialSheaf p))).app ⊤
        (q.pullbackSections ((pullback a).obj H) ⊤ z)
    let t₀_iso := restrictedAmbientDiffIso p sq
    let Φ_D : (pullback k).obj ((SheafOfModules.exteriorPower C.sheaf (c + 1)).obj
          ((pullback i).obj (relativeDifferentialSheaf p))) ≅
        (SheafOfModules.exteriorPower Y.sheaf (c + 1)).obj
          ((pullback q).obj (schemeDifferentialPair (a ≫ p)).1) :=
      asIso ((pullbackExteriorPowerComparison k (c + 1)).app
          ((pullback i).obj (relativeDifferentialSheaf p))) ≪≫
        (SheafOfModules.exteriorPower Y.sheaf (c + 1)).mapIso t₀_iso
    Φ_D.hom.app ⊤ δ =
      ((pullback q).obj (schemeDifferentialPair (a ≫ p)).1).exteriorPowerSections ⊤ (c + 1)
        (ModuleCat.exteriorPower.mk (fun m : Fin (c + 1) =>
          q.pullbackSections (schemeDifferentialPair (a ≫ p)).1 ⊤
            ((schemeDifferentialPair (a ≫ p)).2.d
              ((Scheme.ΓSpecIso A).inv ((Fin.snoc r t₀ : Fin (c + 1) → A) m))))) := by
  intro I Y q H w z δ t₀_iso Φ_D
  let Ωp : P.Modules := relativeDifferentialSheaf p
  let H' : P.Modules := (SheafOfModules.exteriorPower P.sheaf (c + 1)).obj Ωp
  let e_a := (schemeDifferentialPair_etaleComparison p (a ≫ p) a (𝟙 S)
    (Category.comp_id _).symm).exists.choose
  have he_a := (schemeDifferentialPair_etaleComparison p (a ≫ p) a (𝟙 S)
    (Category.comp_id _).symm).exists.choose_spec
  -- First simplify the composite morphism acting on `q.pullbackSections ((pullback a).obj H) ⊤ z`.
  have hcongr_ext : ∀ {X₁ X₂ : Scheme.{u}} {g₁ g₂ : X₁ ⟶ X₂} (h : g₁ = g₂) (M : X₂.Modules),
      (pullbackCongr h).inv.app ((SheafOfModules.exteriorPower X₂.sheaf (c + 1)).obj M) ≫
        (pullbackExteriorPowerComparison g₁ (c + 1)).app M ≫
        (SheafOfModules.exteriorPower X₁.sheaf (c + 1)).map ((pullbackCongr h).hom.app M) =
      (pullbackExteriorPowerComparison g₂ (c + 1)).app M := by
    intro X₁ X₂ g₁ g₂ h M
    subst h
    erw [Category.id_comp, (SheafOfModules.exteriorPower X₁.sheaf (c + 1)).map_id, Category.comp_id]
  have hmor :
      (pullbackComp q a).hom.app H' ≫ (pullbackCongr sq.w).inv.app H' ≫
        (pullbackComp k i).inv.app H' ≫
        (pullback k).map ((pullbackExteriorPowerComparison i (c + 1)).app Ωp) ≫ Φ_D.hom =
      (pullback q).map ((pullbackExteriorPowerComparison a (c + 1)).app Ωp ≫
        (SheafOfModules.exteriorPower (Spec A).sheaf (c + 1)).map e_a.hom) ≫
        (pullbackExteriorPowerComparison q (c + 1)).app (schemeDifferentialPair (a ≫ p)).1 := by
    have hki := TauCeti.AlgebraicGeometry.pullbackExteriorPowerComparison_comp k i (c + 1) Ωp
    have hqa := TauCeti.AlgebraicGeometry.pullbackExteriorPowerComparison_comp q a (c + 1) Ωp
    let FY := SheafOfModules.exteriorPower Y.sheaf (c + 1)
    have hki' : (pullbackComp k i).inv.app H' ≫
        (pullback k).map ((pullbackExteriorPowerComparison i (c + 1)).app Ωp) ≫
        (pullbackExteriorPowerComparison k (c + 1)).app ((pullback i).obj Ωp) ≫
        FY.map ((pullbackComp k i).hom.app Ωp) =
        (pullbackExteriorPowerComparison (k ≫ i) (c + 1)).app Ωp := by
      have haux : ∀ {X₁ X₂ X₂' X₃ X₄ : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf)}
          (a1 : X₁ ⟶ X₂) (a2a : X₂ ⟶ X₂') (a2b : X₂' ⟶ X₃)
          (b1 : X₁ ⟶ X₄) (i1 : X₃ ≅ X₄)
          (h1 : b1 ≫ i1.inv = a1 ≫ a2a ≫ a2b),
          a1 ≫ a2a ≫ a2b ≫ i1.hom = b1 := by
        intro _ _ _ _ _ a1 a2a a2b b1 i1 h1
        rw [← Category.assoc a2a a2b i1.hom, ← Category.assoc a1 (a2a ≫ a2b) i1.hom,
          ← h1, Category.assoc, i1.inv_hom_id, Category.comp_id]
      exact haux ((pullbackComp k i).inv.app H')
        ((pullback k).map ((pullbackExteriorPowerComparison i (c + 1)).app Ωp))
        ((pullbackExteriorPowerComparison k (c + 1)).app ((pullback i).obj Ωp))
        ((pullbackExteriorPowerComparison (k ≫ i) (c + 1)).app Ωp)
        (FY.mapIso ((pullbackComp k i).app Ωp)) hki
    have hqa' : (pullbackComp q a).hom.app H' ≫
        (pullbackExteriorPowerComparison (q ≫ a) (c + 1)).app Ωp ≫
        FY.map ((pullbackComp q a).inv.app Ωp) =
        (pullback q).map ((pullbackExteriorPowerComparison a (c + 1)).app Ωp) ≫
        (pullbackExteriorPowerComparison q (c + 1)).app ((pullback a).obj Ωp) := by
      have haux : ∀ {X₁ X₂ X₃ : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf)}
          (i1 : X₁ ≅ X₂) (f : X₂ ⟶ X₃) (g : X₁ ⟶ X₃),
          f = i1.inv ≫ g → i1.hom ≫ f = g := by
        intro _ _ _ i1 f g h
        rw [h, i1.hom_inv_id_assoc]
      exact haux ((pullbackComp q a).app H') _ _ hqa
    have hnat_ea := (pullbackExteriorPowerComparison q (c + 1)).naturality e_a.hom
    have hΦ : Φ_D.hom =
        (pullbackExteriorPowerComparison k (c + 1)).app ((pullback i).obj Ωp) ≫
        FY.map ((pullbackComp k i).hom.app Ωp) ≫
        FY.map ((pullbackCongr sq.w).hom.app Ωp) ≫
        FY.map ((pullbackComp q a).inv.app Ωp) ≫
        FY.map ((pullback q).map e_a.hom) := by
      have hmap4 : ∀ {X₁ X₂ X₃ X₄ X₅ : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf)}
          (f₁ : X₁ ⟶ X₂) (f₂ : X₂ ⟶ X₃) (f₃ : X₃ ⟶ X₄) (f₄ : X₄ ⟶ X₅),
          FY.map (f₁ ≫ f₂ ≫ f₃ ≫ f₄) = FY.map f₁ ≫ FY.map f₂ ≫ FY.map f₃ ≫ FY.map f₄ := by
        intro X₁ X₂ X₃ X₄ X₅ f₁ f₂ f₃ f₄
        simp only [FY.map_comp]
      change (pullbackExteriorPowerComparison k (c + 1)).app ((pullback i).obj Ωp) ≫
        FY.map (restrictedAmbientDiffIso p sq).hom = _
      rw [restrictedAmbientDiffIso_eq]
      exact congrArg ((pullbackExteriorPowerComparison k (c + 1)).app ((pullback i).obj Ωp) ≫ ·)
        (hmap4 ((pullbackComp k i).hom.app Ωp) ((pullbackCongr sq.w).hom.app Ωp)
          ((pullbackComp q a).inv.app Ωp) ((pullback q).map e_a.hom))
    have hchase : ∀ {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ :
          SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf)}
        (m1 : X₀ ⟶ X₁) (m2 : X₁ ⟶ X₂) (m3 : X₂ ⟶ X₃) (m4 : X₃ ⟶ X₄)
        (m5 : X₄ ⟶ X₅) (m6 : X₅ ⟶ X₆) (m7 : X₆ ⟶ X₇) (m8 : X₇ ⟶ X₈) (m9 : X₈ ⟶ X₉)
        (g1 : X₂ ⟶ X₆) (g2 : X₁ ⟶ X₇) (n1 : X₀ ⟶ X₁₀) (n2 : X₁₀ ⟶ X₈) (p1 : X₁₀ ⟶ X₉)
        (e1 : m3 ≫ m4 ≫ m5 ≫ m6 = g1)
        (e2 : m2 ≫ g1 ≫ m7 = g2)
        (e3 : m1 ≫ g2 ≫ m8 = n1 ≫ n2)
        (e4 : p1 = n2 ≫ m9),
        m1 ≫ m2 ≫ m3 ≫ m4 ≫ (m5 ≫ m6 ≫ m7 ≫ m8 ≫ m9) = n1 ≫ p1 := by
      intro _ _ _ _ _ _ _ _ _ _ _ m1 m2 m3 m4 m5 m6 m7 m8 m9 g1 g2 n1 n2 p1 e1 e2 e3 e4
      rw [e4, ← Category.assoc n1 n2 m9, ← e3]
      simp only [Category.assoc] at e1 e2 ⊢
      rw [← e2, ← e1]
      simp only [Category.assoc]
    have hq_map_comp : (pullback q).map ((pullbackExteriorPowerComparison a (c + 1)).app Ωp ≫
        (SheafOfModules.exteriorPower (Spec A).sheaf (c + 1)).map e_a.hom) ≫
        (pullbackExteriorPowerComparison q (c + 1)).app (schemeDifferentialPair (a ≫ p)).1 =
      (pullback q).map ((pullbackExteriorPowerComparison a (c + 1)).app Ωp) ≫
        ((pullback q).map ((SheafOfModules.exteriorPower (Spec A).sheaf (c + 1)).map e_a.hom) ≫
        (pullbackExteriorPowerComparison q (c + 1)).app (schemeDifferentialPair (a ≫ p)).1) := by
      have haux : ∀ {X₁ X₂ X₃ : (Spec A).Modules} {X₄ : Y.Modules}
          (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃) (h : (pullback q).obj X₃ ⟶ X₄),
          (pullback q).map (f ≫ g) ≫ h = (pullback q).map f ≫ ((pullback q).map g ≫ h) := by
        intro _ _ _ _ f g h
        rw [(pullback q).map_comp, Category.assoc]
      exact haux _ _ _
    rw [hΦ, hq_map_comp]
    exact hchase
      ((pullbackComp q a).hom.app H')
      ((pullbackCongr sq.w).inv.app H')
      ((pullbackComp k i).inv.app H')
      ((pullback k).map ((pullbackExteriorPowerComparison i (c + 1)).app Ωp))
      ((pullbackExteriorPowerComparison k (c + 1)).app ((pullback i).obj Ωp))
      (FY.map ((pullbackComp k i).hom.app Ωp))
      (FY.map ((pullbackCongr sq.w).hom.app Ωp))
      (FY.map ((pullbackComp q a).inv.app Ωp))
      (FY.map ((pullback q).map e_a.hom))
      ((pullbackExteriorPowerComparison (k ≫ i) (c + 1)).app Ωp)
      ((pullbackExteriorPowerComparison (q ≫ a) (c + 1)).app Ωp)
      ((pullback q).map ((pullbackExteriorPowerComparison a (c + 1)).app Ωp))
      ((pullbackExteriorPowerComparison q (c + 1)).app ((pullback a).obj Ωp))
      ((pullback q).map ((SheafOfModules.exteriorPower (Spec A).sheaf (c + 1)).map e_a.hom) ≫
        (pullbackExteriorPowerComparison q (c + 1)).app (schemeDifferentialPair (a ≫ p)).1)
      hki' (hcongr_ext sq.w Ωp) hqa' hnat_ea
  have happ := congrArg (fun φ => φ.app ⊤ (q.pullbackSections ((pullback a).obj H') ⊤ z)) hmor
  change Φ_D.hom.app ⊤ δ = _
  refine happ.trans ?_
  erw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  have hnat_q := Scheme.Hom.pullbackSections_naturality q ((pullback a).obj H') ⊤
    ((pullbackExteriorPowerComparison a (c + 1)).app Ωp ≫
      (SheafOfModules.exteriorPower (Spec A).sheaf (c + 1)).map e_a.hom) z
  erw [hnat_q]
  let f : Fin (c + 1) → A := Fin.snoc r t₀
  -- Evaluate the inner map on `z = a.pullbackSectionsLE H (a ''ᵁ ⊤) ⊤ _ w`.
  have hz_cmp : ((pullbackExteriorPowerComparison a (c + 1)).app Ωp).app ⊤ z =
      ((pullback a).obj Ωp).exteriorPowerSections ⊤ (c + 1)
        (ModuleCat.exteriorPower.mk (fun m =>
          a.pullbackSectionsLE Ωp (a ''ᵁ ⊤) ⊤ (a.preimage_image_eq ⊤).ge
            (affineChartDifferential p a (f m)))) := by
    dsimp only [z, w, f]
    rw [affineChartWedge_eq]
    erw [← Scheme.Modules.exteriorPowerSections_mk]
    exact pullbackExteriorPowerComparison_app_pullbackSectionsLE_mk a Ωp (c + 1)
      (a ''ᵁ ⊤) ⊤ (a.preimage_image_eq ⊤).ge (fun m => affineChartDifferential p a (f m))
  have hz_ea : ((pullbackExteriorPowerComparison a (c + 1)).app Ωp ≫
      (SheafOfModules.exteriorPower (Spec A).sheaf (c + 1)).map e_a.hom).app ⊤ z =
      Scheme.Modules.exteriorPowerSections (M := ((schemeDifferentialPair (a ≫ p)).1 : (Spec A).Modules))
        ⊤ (c + 1)
        (ModuleCat.exteriorPower.mk (fun m =>
          (schemeDifferentialPair (a ≫ p)).2.d ((Scheme.ΓSpecIso A).inv (f m)))) := by
    erw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, hz_cmp]
    have hnat := congrArg (fun φ => φ (ModuleCat.exteriorPower.mk (fun m =>
        a.pullbackSectionsLE Ωp (a ''ᵁ ⊤) ⊤ (a.preimage_image_eq ⊤).ge
          (affineChartDifferential p a (f m)))))
      (((pullback a).obj Ωp).exteriorPowerSections_naturality e_a.hom ⊤ (c + 1))
    refine hnat.symm.trans ?_
    change Scheme.Modules.exteriorPowerSections
        (M := ((schemeDifferentialPair (a ≫ p)).1 : (Spec A).Modules)) ⊤ (c + 1)
        (ModuleCat.exteriorPower.map ((Scheme.Modules.sectionsFunctor ⊤).map e_a.hom) (c + 1)
          (ModuleCat.exteriorPower.mk (fun m =>
            a.pullbackSectionsLE Ωp (a ''ᵁ ⊤) ⊤ (a.preimage_image_eq ⊤).ge
              (affineChartDifferential p a (f m))))) = _
    congr 1
    refine (ModuleCat.exteriorPower.map_mk ((Scheme.Modules.sectionsFunctor ⊤).map e_a.hom)
      (fun m => a.pullbackSectionsLE Ωp (a ''ᵁ ⊤) ⊤ (a.preimage_image_eq ⊤).ge
        (affineChartDifferential p a (f m)))).trans ?_
    congr 1
    funext m
    change e_a.hom.app ⊤ (a.pullbackSectionsLE Ωp (a ''ᵁ ⊤) ⊤ (a.preimage_image_eq ⊤).ge
      (affineChartDifferential p a (f m))) = _
    rw [affineChartDifferential_eq]
    have hed := etaleComparison_pullbackSectionsLE_d a p (a ≫ p) (Category.comp_id _).symm
      e_a he_a (a ''ᵁ ⊤) ⊤ (a.preimage_image_eq ⊤).ge (affineChartSection a (f m))
    refine hed.trans ?_
    congr 1
    rw [affineChartSection_eq]
    have happ : a.appLE (a ''ᵁ ⊤) ⊤ (a.preimage_image_eq ⊤).ge = (a.appIso ⊤).hom := by
      rw [Scheme.Hom.appIso_hom]; rfl
    rw [happ, Iso.trans_inv, ConcreteCategory.comp_apply]
    exact congrArg (fun φ => φ ((Scheme.ΓSpecIso A).inv (f m))) (a.appIso ⊤).inv_hom_id
  rw [hz_ea]
  have hle_top : ∀ (M : (Spec A).Modules) (h : (⊤ : Y.Opens) ≤ q ⁻¹ᵁ ⊤) (s : Γ(M, ⊤)),
      q.pullbackSectionsLE M ⊤ ⊤ h s = q.pullbackSections M ⊤ s := by
    intro M h s
    rw [Scheme.Hom.pullbackSectionsLE_apply]
    have hm := ((pullback q).obj M).presheaf.map_id (op (⊤ : Y.Opens))
    exact congrArg (fun φ => φ (q.pullbackSections M ⊤ s)) hm
  have hq_cmp := pullbackExteriorPowerComparison_app_pullbackSectionsLE_mk q
    (schemeDifferentialPair (a ≫ p)).1 (c + 1) ⊤ ⊤ q.preimage_top.ge
    (fun m => (schemeDifferentialPair (a ≫ p)).2.d ((Scheme.ΓSpecIso A).inv (f m)))
  have hq_lhs := hle_top
    ((SheafOfModules.exteriorPower (Spec A).sheaf (c + 1)).obj (schemeDifferentialPair (a ≫ p)).1)
    q.preimage_top.ge
    (Scheme.Modules.exteriorPowerSections
      (M := ((schemeDifferentialPair (a ≫ p)).1 : (Spec A).Modules)) ⊤ (c + 1)
      (ModuleCat.exteriorPower.mk fun m =>
        (schemeDifferentialPair (a ≫ p)).2.d ((Scheme.ΓSpecIso A).inv (f m))))
  have hq_rhs : (fun j => q.pullbackSectionsLE (schemeDifferentialPair (a ≫ p)).1 ⊤ ⊤ q.preimage_top.ge
      ((schemeDifferentialPair (a ≫ p)).2.d ((Scheme.ΓSpecIso A).inv (f j)))) =
      (fun j => q.pullbackSections (schemeDifferentialPair (a ≫ p)).1 ⊤
        ((schemeDifferentialPair (a ≫ p)).2.d ((Scheme.ΓSpecIso A).inv (f j)))) := by
    funext j
    exact hle_top (schemeDifferentialPair (a ≫ p)).1 q.preimage_top.ge _
  erw [hq_lhs, hq_rhs] at hq_cmp
  exact hq_cmp

end HodgeAtoms
