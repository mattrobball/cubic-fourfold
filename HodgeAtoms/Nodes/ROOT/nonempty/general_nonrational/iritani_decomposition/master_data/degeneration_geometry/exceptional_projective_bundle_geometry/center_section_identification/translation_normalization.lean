module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.Transform.Defs
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Hironaka.Scheme.ProjectiveBundle.Affine.Map
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import StacksFrontier.Algebra.Homology.InternalHomComplex
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.center_section_identification.translation_normalization_affine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.center_section_identification.translation_normalization_chart_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.center_section_identification.translation_normalization_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.center_section_identification.translation_normalization_line_quotient

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped AlgebraicGeometry MonoidalCategory

/-- Normalizing a section of `P(N ⊕ O_Z)` avoiding the infinity divisor: it has the form
`[v : 1]` for a section `v : O_Z ⟶ N`. Remaining geometric step of
`HodgeAtoms.centerSectionTranslationAutomorphism`. -/
@[blueprint "iritani_center_section_translation_normalization"]
theorem HodgeAtoms.centerSectionTranslationNormalization
    {Z : Scheme.{0}} (N : Z.Modules)
    (hN : Scheme.Modules.isFiniteLocallyFree Z N)
    (hF : (SheafOfModules.dual N).IsQuasicoherent)
    (hL : (SheafOfModules.dual (𝟙_ Z.Modules)).IsQuasicoherent)
    (hG : (SheafOfModules.dual (N ⊞ 𝟙_ Z.Modules : Z.Modules)).IsQuasicoherent) :
    let F : Scheme.Modules _ := SheafOfModules.dual N
    let L : Scheme.Modules _ := SheafOfModules.dual (𝟙_ Z.Modules)
    let G : Scheme.Modules _ := SheafOfModules.dual (N ⊞ 𝟙_ Z.Modules : Z.Modules)
    letI := hF
    letI := hL
    letI := hG
    ∀ (j : F.projectiveBundle ⟶ G.projectiveBundle),
      (∀ U : Z.affineOpens,
        let q := (MonoidalClosed.pre (biprod.inl : N ⟶ N ⊞ 𝟙_ Z.Modules)).app (𝟙_ Z.Modules)
        let qU : Γ(G, U.1) →ₗ[Γ(Z, U.1)] Γ(F, U.1) :=
          (q.val.app (Opposite.op U.1)).hom
        ∃ hq : Submodule.span Γ(Z, U.1) (Set.range qU) = ⊤,
          colimit.ι (projectiveBundleGluingData F).functor U ≫ j =
            affineProjectiveBundle.map (RingHom.id Γ(Z, U.1)) qU hq ≫
              colimit.ι (projectiveBundleGluingData G).functor U) →
      (hπL : IsIso L.projectiveBundleπ) →
      ∀ (a : Z ⟶ G.projectiveBundle),
        a ≫ G.projectiveBundleπ = 𝟙 Z →
        j.ker.comap a = ⊤ →
        ∃ v : (𝟙_ Z.Modules) ⟶ N,
          ∃ kv : L.projectiveBundle ⟶ G.projectiveBundle,
            (∀ U : Z.affineOpens,
              let q := (MonoidalClosed.pre
                (biprod.lift v (𝟙 (𝟙_ Z.Modules)) : (𝟙_ Z.Modules) ⟶ N ⊞ 𝟙_ Z.Modules)).app
                  (𝟙_ Z.Modules)
              let qU : Γ(G, U.1) →ₗ[Γ(Z, U.1)] Γ(L, U.1) :=
                (q.val.app (Opposite.op U.1)).hom
              ∃ hq : Submodule.span Γ(Z, U.1) (Set.range qU) = ⊤,
                colimit.ι (projectiveBundleGluingData L).functor U ≫ kv =
                  affineProjectiveBundle.map (RingHom.id Γ(Z, U.1)) qU hq ≫
                    colimit.ι (projectiveBundleGluingData G).functor U) ∧
            inv L.projectiveBundleπ ≫ kv = a := by
  intro F L G j hj hπL a ha havoid
  -- Pointwise form of a composite of module maps on sections.
  have hpt : ∀ {A B C : Z.Modules} (x : A ⟶ B) (y : B ⟶ C) (cc : A ⟶ C),
      x ≫ y = cc → ∀ (U : Z.affineOpens) (w : Γ(A, U.1)),
      (y.val.app (Opposite.op U.1)).hom ((x.val.app (Opposite.op U.1)).hom w) =
        (cc.val.app (Opposite.op U.1)).hom w := by
    intro A B C x y cc h U w
    have h2 := congrArg (fun t : A ⟶ C => ((t.val.app (Opposite.op U.1)).hom) w) h
    change (y.val.app (Opposite.op U.1)).hom ((x.val.app (Opposite.op U.1)).hom w) =
      (cc.val.app (Opposite.op U.1)).hom w at h2
    exact h2
  -- The frame of `L` from the unit iso `O ≅ L`, and its coordinate.
  let uiso := MonoidalClosed.unitNatIso.app (𝟙_ Z.Modules)
  let ℓ : ∀ U : Z.affineOpens, Γ(L, U.1) := fun U =>
    ((uiso.hom.val.app (Opposite.op U.1)).hom) (1 : Γ(Z, U.1))
  let c : ∀ U : Z.affineOpens, Γ(L, U.1) →ₗ[Γ(Z, U.1)] Γ(Z, U.1) := fun U =>
    ((uiso.inv.val.app (Opposite.op U.1)).hom)
  have hc1 : ∀ U : Z.affineOpens, c U (ℓ U) = 1 := by
    intro U
    exact hpt uiso.hom uiso.inv (𝟙 (𝟙_ Z.Modules)) (Iso.hom_inv_id uiso) U
      (1 : Γ(Z, U.1))
  have hℓeq : ∀ (U : Z.affineOpens) (y : Γ(L, U.1)), (c U y) • ℓ U = y := by
    intro U y
    have step1 : (c U y) • ℓ U =
        ((uiso.hom.val.app (Opposite.op U.1)).hom) (c U y) := by
      have h1 : ((uiso.hom.val.app (Opposite.op U.1)).hom)
            ((c U y) • ((1 : Γ(Z, U.1)) : Γ(𝟙_ Z.Modules, U.1))) =
          (c U y) • ℓ U :=
        LinearMap.map_smul _ _ _
      rw [← h1]
      congr 1
      show ((c U y) * (1 : Γ(Z, U.1))) = c U y
      rw [mul_one]
    exact step1.trans (hpt uiso.inv uiso.hom (𝟙 L)
      (Iso.inv_hom_id uiso) U y)
  have hspan : ∀ U : Z.affineOpens,
      Submodule.span Γ(Z, U.1) {ℓ U} = ⊤ := by
    intro U
    rw [Submodule.eq_top_iff']
    intro y
    rw [Submodule.mem_span_singleton]
    exact ⟨c U y, hℓeq U y⟩
  have hres : ∀ {U V : Z.affineOpens} (h : (U.1 : Z.Opens) ≤ V.1),
      L.restrictionMap h (ℓ V) = ℓ U := by
    intro U V h
    have hnat := uiso.hom.val.naturality (homOfLE h).op
    have key := ConcreteCategory.congr_hom hnat (1 : Γ(Z, V.1))
    change ((ModuleCat.restrictScalars
        (RingCat.Hom.hom (Z.ringCatSheaf.obj.map (homOfLE h).op))).map
        (uiso.hom.val.app (Opposite.op U.1)))
        ((((𝟭 Z.Modules).obj (𝟙_ Z.Modules)).val.map (homOfLE h).op)
          (1 : Γ(Z, V.1))) =
      (((ihom (𝟙_ Z.Modules)).obj (𝟙_ Z.Modules)).val.map (homOfLE h).op)
        (((uiso.hom.val.app (Opposite.op V.1)).hom) (1 : Γ(Z, V.1))) at key
    have hone := map_one ((Z.presheaf.map (homOfLE h).op).hom)
    show (((ihom (𝟙_ Z.Modules)).obj (𝟙_ Z.Modules)).val.map (homOfLE h).op)
        (((uiso.hom.val.app (Opposite.op V.1)).hom) (1 : Γ(Z, V.1))) =
      ((uiso.hom.val.app (Opposite.op U.1)).hom) (1 : Γ(Z, U.1))
    rw [← key]
    change ((uiso.hom.val.app (Opposite.op U.1)).hom)
        ((((𝟭 Z.Modules).obj (𝟙_ Z.Modules)).val.map (homOfLE h).op)
          (1 : Γ(Z, V.1))) =
      ((uiso.hom.val.app (Opposite.op U.1)).hom) (1 : Γ(Z, U.1))
    congr 1
  -- The split biproduct maps between the duals.
  let s := (MonoidalClosed.pre
    (biprod.snd : (N ⊞ 𝟙_ Z.Modules : Z.Modules) ⟶ 𝟙_ Z.Modules)).app
    (𝟙_ Z.Modules)
  let pF := (MonoidalClosed.pre
    (biprod.inl : N ⟶ N ⊞ 𝟙_ Z.Modules)).app (𝟙_ Z.Modules)
  let rF := (MonoidalClosed.pre
    (biprod.fst : (N ⊞ 𝟙_ Z.Modules : Z.Modules) ⟶ N)).app (𝟙_ Z.Modules)
  let qL := (MonoidalClosed.pre
    (biprod.inr : (𝟙_ Z.Modules) ⟶ N ⊞ 𝟙_ Z.Modules)).app (𝟙_ Z.Modules)
  -- Precomposition with a sum is the sum of precompositions, at components.
  have hadd : ∀ {A B : Z.Modules} (f g : B ⟶ A) (M : Z.Modules),
      (MonoidalClosed.pre (f + g)).app M =
        (MonoidalClosed.pre f).app M + (MonoidalClosed.pre g).app M := by
    intro A B f g M
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_pre, Stacks.CategoryTheory.MonoidalClosed.uncurry_add,
      MonoidalClosed.uncurry_pre, MonoidalClosed.uncurry_pre,
      MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp]
  have hsp : s ≫ pF = 0 := by
    show ((MonoidalClosed.pre
        (biprod.snd : (N ⊞ 𝟙_ Z.Modules : Z.Modules) ⟶ 𝟙_ Z.Modules)).app
        (𝟙_ Z.Modules)) ≫
      ((MonoidalClosed.pre (biprod.inl : N ⟶ N ⊞ 𝟙_ Z.Modules)).app
        (𝟙_ Z.Modules)) = 0
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, biprod.inl_snd,
      Stacks.CategoryTheory.MonoidalClosed.pre_app_zero]
  have hdecomp : 𝟙 G = pF ≫ rF + qL ≫ s := by
    have hM : ∀ M : Z.Modules,
        ((MonoidalClosed.pre (biprod.inl : N ⟶ N ⊞ 𝟙_ Z.Modules)).app M) ≫
            ((MonoidalClosed.pre
              (biprod.fst : (N ⊞ 𝟙_ Z.Modules : Z.Modules) ⟶ N)).app M) +
          ((MonoidalClosed.pre
              (biprod.inr : (𝟙_ Z.Modules) ⟶ N ⊞ 𝟙_ Z.Modules)).app M) ≫
            ((MonoidalClosed.pre
              (biprod.snd : (N ⊞ 𝟙_ Z.Modules : Z.Modules) ⟶
                𝟙_ Z.Modules)).app M) =
          𝟙 ((ihom (N ⊞ 𝟙_ Z.Modules : Z.Modules)).obj M) := by
      intro M
      rw [Stacks.CategoryTheory.MonoidalClosed.pre_app_comp, Stacks.CategoryTheory.MonoidalClosed.pre_app_comp, ← hadd,
        biprod.total, MonoidalClosed.pre_id, NatTrans.id_app]
    exact (hM (𝟙_ Z.Modules)).symm
  -- The kernel of the sections map of `pF` is generated by `s(ℓ)`.
  have hker : ∀ V : Z.affineOpens,
      LinearMap.ker ((pF.val.app (Opposite.op V.1)).hom) =
        Submodule.span Γ(Z, V.1) {((s.val.app (Opposite.op V.1)).hom) (ℓ V)} := by
    intro V
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro hx
      have hxdec : x =
          ((rF.val.app (Opposite.op V.1)).hom)
              (((pF.val.app (Opposite.op V.1)).hom) x) +
            ((s.val.app (Opposite.op V.1)).hom)
              (((qL.val.app (Opposite.op V.1)).hom) x) := by
        have h2 := congrArg
          (fun t : G ⟶ G => ((t.val.app (Opposite.op V.1)).hom) x) hdecomp.symm
        have hsumsec : (((pF ≫ rF + qL ≫ s).val.app
              (Opposite.op V.1)).hom) x =
            ((rF.val.app (Opposite.op V.1)).hom)
                (((pF.val.app (Opposite.op V.1)).hom) x) +
              ((s.val.app (Opposite.op V.1)).hom)
                (((qL.val.app (Opposite.op V.1)).hom) x) := by
          rw [hpt pF rF (pF ≫ rF) rfl V x, hpt qL s (qL ≫ s) rfl V x]
          exact rfl
        have hid : x = (((pF ≫ rF + qL ≫ s).val.app
              (Opposite.op V.1)).hom) x := h2.symm
        exact hid.trans hsumsec
      rw [hx, LinearMap.map_zero, zero_add] at hxdec
      refine ⟨c V (((qL.val.app (Opposite.op V.1)).hom) x), ?_⟩
      calc (c V (((qL.val.app (Opposite.op V.1)).hom) x)) •
            ((s.val.app (Opposite.op V.1)).hom) (ℓ V)
          = ((s.val.app (Opposite.op V.1)).hom)
              ((c V (((qL.val.app (Opposite.op V.1)).hom) x)) • ℓ V) :=
            (LinearMap.map_smul _ _ _).symm
        _ = ((s.val.app (Opposite.op V.1)).hom)
              (((qL.val.app (Opposite.op V.1)).hom) x) :=
            congrArg _ (hℓeq V _)
        _ = x := hxdec.symm
    · rintro ⟨c0, rfl⟩
      rw [LinearMap.map_smul]
      have hz : ((pF.val.app (Opposite.op V.1)).hom)
          (((s.val.app (Opposite.op V.1)).hom) (ℓ V)) = 0 := by
        have h2 := hpt s pF 0 hsp V (ℓ V)
        change ((pF.val.app (Opposite.op V.1)).hom)
            (((s.val.app (Opposite.op V.1)).hom) (ℓ V)) = 0 at h2
        exact h2
      rw [hz, smul_zero]
  -- The `L`-chart projection is an isomorphism since `P(L) -> Z` is.
  have hπD : ∀ U : Z.affineOpens,
      IsIso (affineProjectiveBundle.π Γ(Z, U.1) Γ(L, U.1)) := by
    intro U
    have hfst := (projectiveBundleGluingData L).isPullback_natTrans_ι_toBase U
    have hiso_toBase : IsIso (projectiveBundleGluingData L).toBase := hπL
    have hisofst : IsIso ((projectiveBundleGluingData L).natTrans.app U) :=
      hfst.isIso_fst_of_isIso (inst := hiso_toBase)
    have hnat : (projectiveBundleGluingData L).natTrans.app U =
        affineProjectiveBundle.π Γ(Z, U.1) Γ(L, U.1) ≫
          (affineOpens_isAffineOpen U).isoSpec.inv := rfl
    rw [hnat] at hisofst
    exact @IsIso.of_isIso_comp_right _ _ _ _ _
      (affineProjectiveBundle.π Γ(Z, U.1) Γ(L, U.1))
      (affineOpens_isAffineOpen U).isoSpec.inv inferInstance hisofst
  -- Chart inclusions are monomorphisms.
  have hmonoι : ∀ (F : Z.Modules) [F.IsQuasicoherent] (U : Z.affineOpens),
      Mono (colimit.ι (projectiveBundleGluingData F).functor U) := by
    intro F _ U
    let i : Z.directedAffineCover.I₀ := U
    have hpb := (projectiveBundleGluingData F).isPullback_natTrans_ι_toBase i
    have hoi : IsOpenImmersion (Z.directedAffineCover.f i) := by infer_instance
    have hmono : Mono (Z.directedAffineCover.f i) :=
      IsOpenImmersion.mono (f := Z.directedAffineCover.f i)
    exact hpb.mono_snd_of_mono (inst := hmono)
  -- The mixed normalized maps, from the chart section and affine normalization.
  let kG : L.projectiveBundle ⟶ G.projectiveBundle :=
    L.projectiveBundleπ ≫ a
  have hmix : ∀ (U V : Z.affineOpens) (h : (U.1 : Z.Opens) ≤ V.1),
      ∃! f : Γ(G, V.1) →ₛₗ[(Z.presheaf.map (homOfLE h).op).hom] Γ(L, U.1),
        f ((s.val.app (Opposite.op V.1)).hom (ℓ V)) = ℓ U ∧
        ∀ hf : Submodule.span Γ(Z, U.1) (Set.range f) = ⊤,
          affineProjectiveBundle.map
              (Z.presheaf.map (homOfLE h).op).hom f hf ≫
            colimit.ι (projectiveBundleGluingData G).functor V =
          colimit.ι (projectiveBundleGluingData L).functor U ≫ kG := by
    intro U V h
    obtain ⟨hqinfV, aV, haV1, haV2, hdisjV⟩ :=
      HodgeAtoms.centerSectionTranslationNormalizationChartSection
        N hF hG j hj a ha havoid V
    have hpspanV : Submodule.span Γ(Z, V.1)
        (Set.range ((pF.val.app (Opposite.op V.1)).hom)) = ⊤ := hqinfV
    have hpsurjV : Function.Surjective ((pF.val.app (Opposite.op V.1)).hom) := by
      apply LinearMap.range_eq_top.mp
      have h1 : Submodule.span Γ(Z, V.1)
          (Set.range ((pF.val.app (Opposite.op V.1)).hom)) =
          LinearMap.range ((pF.val.app (Opposite.op V.1)).hom) := by
        apply le_antisymm
        · rw [Submodule.span_le]
          rintro y ⟨x, rfl⟩
          exact ⟨x, rfl⟩
        · rintro y ⟨x, rfl⟩
          apply Submodule.subset_span
          exact ⟨x, rfl⟩
      rw [← h1]
      exact hpspanV
    let bV := (affineOpens_isAffineOpen U).isoSpec.inv ≫ Z.homOfLE h ≫ aV
    have haVπ : aV ≫ affineProjectiveBundle.π Γ(Z, V.1) Γ(G, V.1) =
        (affineOpens_isAffineOpen V).isoSpec.hom := by
      have h1 : (aV ≫ affineProjectiveBundle.π Γ(Z, V.1) Γ(G, V.1)) ≫
            (affineOpens_isAffineOpen V).isoSpec.inv =
          𝟙 V.1.toScheme :=
        (Category.assoc _ _ _).trans haV1
      calc aV ≫ affineProjectiveBundle.π Γ(Z, V.1) Γ(G, V.1)
          = ((aV ≫ affineProjectiveBundle.π Γ(Z, V.1) Γ(G, V.1)) ≫
              (affineOpens_isAffineOpen V).isoSpec.inv) ≫
              (affineOpens_isAffineOpen V).isoSpec.hom :=
            (((Category.assoc _ _ _).trans
              (congrArg _ (Iso.inv_hom_id
                (affineOpens_isAffineOpen V).isoSpec))).trans
                (Category.comp_id _)).symm
        _ = 𝟙 V.1.toScheme ≫ (affineOpens_isAffineOpen V).isoSpec.hom :=
            congrArg (· ≫ _) h1
        _ = (affineOpens_isAffineOpen V).isoSpec.hom := Category.id_comp _
    have hbπ : bV ≫ affineProjectiveBundle.π Γ(Z, V.1) Γ(G, V.1) =
        Spec.map (CommRingCat.ofHom ((Z.presheaf.map (homOfLE h).op).hom)) := by
      have key := IsAffineOpen.SpecMap_presheaf_map_comp_isoSpec_inv
        (affineOpens_isAffineOpen V) (affineOpens_isAffineOpen U) h
      have step1 : bV ≫ affineProjectiveBundle.π Γ(Z, V.1) Γ(G, V.1) =
          (affineOpens_isAffineOpen U).isoSpec.inv ≫ Z.homOfLE h ≫
            (aV ≫ affineProjectiveBundle.π Γ(Z, V.1) Γ(G, V.1)) :=
        (Category.assoc _ _ _).trans (Category.assoc _ _ _)
      have step2 : (affineOpens_isAffineOpen U).isoSpec.inv ≫ Z.homOfLE h ≫
            (aV ≫ affineProjectiveBundle.π Γ(Z, V.1) Γ(G, V.1)) =
          (affineOpens_isAffineOpen U).isoSpec.inv ≫ Z.homOfLE h ≫
            (affineOpens_isAffineOpen V).isoSpec.hom :=
        congrArg (fun t => (affineOpens_isAffineOpen U).isoSpec.inv ≫
          Z.homOfLE h ≫ t) haVπ
      have step3 : (affineOpens_isAffineOpen U).isoSpec.inv ≫ Z.homOfLE h ≫
            (affineOpens_isAffineOpen V).isoSpec.hom =
          Spec.map (CommRingCat.ofHom
            ((Z.presheaf.map (homOfLE h).op).hom)) := by
        rw [← Category.assoc, ← key, Category.assoc, Iso.inv_hom_id,
          Category.comp_id, CommRingCat.ofHom_hom]
      exact step1.trans (step2.trans step3)
    have hbdisj : Disjoint (Set.range bV)
        (Set.range (affineProjectiveBundle.map (RingHom.id Γ(Z, V.1))
          ((pF.val.app (Opposite.op V.1)).hom) hpspanV)) := by
      have hsub : Set.range bV ⊆ Set.range aV := by
        rintro x ⟨y, rfl⟩
        exact ⟨((affineOpens_isAffineOpen U).isoSpec.inv ≫ Z.homOfLE h) y, rfl⟩
      exact Disjoint.mono_left hsub hdisjV
    have hpbw : colimit.ι (projectiveBundleGluingData L).functor U ≫
          L.projectiveBundleπ =
        affineProjectiveBundle.π Γ(Z, U.1) Γ(L, U.1) ≫
          (affineOpens_isAffineOpen U).isoSpec.inv ≫ U.1.ι := by
      have hpb := (projectiveBundleGluingData L).isPullback_natTrans_ι_toBase U
      have hw : (affineProjectiveBundle.π Γ(Z, U.1) Γ(L, U.1) ≫
            (affineOpens_isAffineOpen U).isoSpec.inv) ≫ U.1.ι =
          colimit.ι (projectiveBundleGluingData L).functor U ≫
            L.projectiveBundleπ := hpb.w
      exact hw.symm.trans (Category.assoc _ _ _)
    have hbι : bV ≫ colimit.ι (projectiveBundleGluingData G).functor V =
        (affineOpens_isAffineOpen U).isoSpec.inv ≫ U.1.ι ≫ a := by
      have step1 : bV ≫ colimit.ι (projectiveBundleGluingData G).functor V =
          (affineOpens_isAffineOpen U).isoSpec.inv ≫ Z.homOfLE h ≫
            (aV ≫ colimit.ι (projectiveBundleGluingData G).functor V) :=
        (Category.assoc _ _ _).trans (Category.assoc _ _ _)
      have step2 : (affineOpens_isAffineOpen U).isoSpec.inv ≫ Z.homOfLE h ≫
            (aV ≫ colimit.ι (projectiveBundleGluingData G).functor V) =
          (affineOpens_isAffineOpen U).isoSpec.inv ≫ Z.homOfLE h ≫
            (V.1.ι ≫ a) :=
        congrArg (fun t => (affineOpens_isAffineOpen U).isoSpec.inv ≫
          Z.homOfLE h ≫ t) haV2
      have step3 : (affineOpens_isAffineOpen U).isoSpec.inv ≫ Z.homOfLE h ≫
            (V.1.ι ≫ a) =
          (affineOpens_isAffineOpen U).isoSpec.inv ≫ U.1.ι ≫ a := by
        rw [← Category.assoc (Z.homOfLE h) V.1.ι a, Scheme.homOfLE_ι]
      exact step1.trans (step2.trans step3)
    obtain ⟨f, ⟨hft, hfmap⟩, hfuniq⟩ :=
      HodgeAtoms.centerSectionTranslationNormalizationAffine
        ((Z.presheaf.map (homOfLE h).op).hom)
        ((pF.val.app (Opposite.op V.1)).hom) hpsurjV hpspanV
        (((s.val.app (Opposite.op V.1)).hom) (ℓ V)) (hker V) (ℓ U) (hspan U)
        ⟨c U, hc1 U⟩ (hπD U) bV hbπ hbdisj
    have hπb : (affineProjectiveBundle.π Γ(Z, U.1) Γ(L, U.1) ≫ bV) ≫
          colimit.ι (projectiveBundleGluingData G).functor V =
        colimit.ι (projectiveBundleGluingData L).functor U ≫ kG := by
      rw [Category.assoc, hbι]
      show affineProjectiveBundle.π Γ(Z, U.1) Γ(L, U.1) ≫
          ((affineOpens_isAffineOpen U).isoSpec.inv ≫ U.1.ι ≫ a) =
        colimit.ι (projectiveBundleGluingData L).functor U ≫
          (L.projectiveBundleπ ≫ a)
      rw [← Category.assoc (colimit.ι (projectiveBundleGluingData L).functor U) L.projectiveBundleπ a, hpbw]
      exact ((Category.assoc _ _ _).trans
        (congrArg _ (Category.assoc _ _ _))).symm
    have hfS : ∀ hf : Submodule.span Γ(Z, U.1) (Set.range f) = ⊤,
        affineProjectiveBundle.map
            ((Z.presheaf.map (homOfLE h).op).hom) f hf ≫
          colimit.ι (projectiveBundleGluingData G).functor V =
        colimit.ι (projectiveBundleGluingData L).functor U ≫ kG := by
      intro hf
      rw [hfmap hf]
      exact hπb
    have hfuniq' : ∀ g : Γ(G, V.1) →ₛₗ[((Z.presheaf.map (homOfLE h).op).hom)]
          Γ(L, U.1),
        g (((s.val.app (Opposite.op V.1)).hom) (ℓ V)) = ℓ U ∧
        (∀ hg : Submodule.span Γ(Z, U.1) (Set.range g) = ⊤,
          affineProjectiveBundle.map
              ((Z.presheaf.map (homOfLE h).op).hom) g hg ≫
            colimit.ι (projectiveBundleGluingData G).functor V =
          colimit.ι (projectiveBundleGluingData L).functor U ≫ kG) →
        g = f := by
      intro g ⟨hgt, hgmap⟩
      apply hfuniq g
      refine ⟨hgt, ?_⟩
      intro hg
      haveI : Mono (colimit.ι (projectiveBundleGluingData G).functor V) :=
        hmonoι G V
      apply (cancel_mono
        (colimit.ι (projectiveBundleGluingData G).functor V)).mp
      exact (hgmap hg).trans hπb.symm
    exact ⟨f, ⟨hft, hfS⟩, fun g hg => hfuniq' g hg⟩
  obtain ⟨q, hsq, hqchart⟩ :=
    HodgeAtoms.centerSectionTranslationNormalizationDescent
      G L ℓ hspan hres s kG hmix
  have hsiso : IsIso (s ≫ q) :=
    ⟨⟨𝟙 L, (congrArg (· ≫ 𝟙 L) hsq).trans (Category.comp_id _),
      (congrArg (𝟙 L ≫ ·) hsq).trans (Category.id_comp _)⟩⟩
  obtain ⟨v, e, hehom, hqeq, hspans⟩ :=
    HodgeAtoms.centerSectionTranslationLineQuotient N hN L q hsiso
  have he1 : e.hom = 𝟙 L := by
    rw [hehom]
    exact hsq
  have hqnorm : q = (MonoidalClosed.pre
      (biprod.lift v (𝟙 (𝟙_ Z.Modules)) :
        (𝟙_ Z.Modules) ⟶ N ⊞ 𝟙_ Z.Modules)).app (𝟙_ Z.Modules) := by
    rw [hqeq, he1]
    exact Category.comp_id _
  refine ⟨v, kG, ?_, ?_⟩
  · intro U
    obtain ⟨hq2, hchart2⟩ := hqchart U
    have hsec : ((q.val.app (Opposite.op U.1)).hom) =
        ((((MonoidalClosed.pre
          (biprod.lift v (𝟙 (𝟙_ Z.Modules)) :
            (𝟙_ Z.Modules) ⟶ N ⊞ 𝟙_ Z.Modules)).app
              (𝟙_ Z.Modules)).val.app (Opposite.op U.1)).hom) :=
      congrArg (fun t : G ⟶ L => ((t.val.app (Opposite.op U.1)).hom)) hqnorm
    refine ⟨(hspans U).1, ?_⟩
    rw [hchart2]
    congr 2
  · show inv L.projectiveBundleπ ≫ (L.projectiveBundleπ ≫ a) = a
    rw [← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
