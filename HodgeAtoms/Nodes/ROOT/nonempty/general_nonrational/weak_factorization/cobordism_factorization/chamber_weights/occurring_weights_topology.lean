module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_character_weights.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api
import Hironaka.Algebra.SymmetricAlgebra.Away

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

local notation "S[" R "]" => Spec (CommRingCat.of R)
local notation "G[" R "]" => Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))

open AlgebraicGeometry.Scheme.Modules in
/-- A point of the projective bundle that lies on the weight-`b` summand stratum has occurring
character weights exactly `{b}`. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.closed_fixed_point_weight.0.HodgeAtoms.occurringCharacterWeights_of_summand_point"]
theorem occurringCharacterWeights_of_summand_point {R : Type} [CommRing R] {X : Scheme}
    (p : X ⟶ S[R]) [ModObj (G[R]) (Over.mk p)] (E : X.Modules) [E.IsQuasicoherent]
    (L : @CoherentLinearizationGeneral (S[R]) (G[R]) inferInstance X p inferInstance E)
    (haq : (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) =
      (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
    (D : CharacterWeightDecomposition p E L haq) (b : ℤ)
    (hqc : ∀ c : ℤ, ((D.summand c).toSheafOfModules).IsQuasicoherent)
    (pt : E.projectiveBundle)
    (hpt : letI : ∀ c : ℤ, ((D.summand c).toSheafOfModules).IsQuasicoherent := hqc
      letI : ∀ c : ℤ, Epi ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection c) := fun c =>
        have : Epi (D.projection c) :=
          SplitEpi.epi ⟨(D.summand c).ι, D.inclusion_projection c⟩
        epi_comp _ _
      pt ∈ Set.range (Scheme.Modules.projectiveBundleMap (𝟙 X) E (D.summand b).toSheafOfModules
        ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b))) :
    occurringCharacterWeights p E L haq D pt = {b} := by
  letI : ∀ c : ℤ, ((D.summand c).toSheafOfModules).IsQuasicoherent := hqc
  letI : ∀ c : ℤ, Epi ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection c) := fun c =>
    have : Epi (D.projection c) :=
      SplitEpi.epi ⟨(D.summand c).ι, D.inclusion_projection c⟩
    epi_comp _ _
  obtain ⟨ptb, hptb⟩ := hpt
  let Eb : ℤ → X.Modules := fun c => (D.summand c).toSheafOfModules
  have hπ : E.projectiveBundleπ pt =
      Scheme.Modules.projectiveBundleπ ((Eb b)) ptb := by
    have hcomp := Scheme.Modules.projectiveBundleMap_comp_projectiveBundleπ (𝟙 X) E
      ((Eb b))
      ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b)
    have h2 : ((Scheme.Modules.projectiveBundleMap (𝟙 X) E
        ((Eb b))
        ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b)) ≫
        E.projectiveBundleπ) ptb =
        (Scheme.Modules.projectiveBundleπ ((Eb b)) ≫ (𝟙 X)) ptb := by
      rw [hcomp]
    simp only [Scheme.Hom.comp_apply, CategoryTheory.Category.comp_id] at h2
    rw [← hptb]
    exact h2
  have hbase_of_chart : ∀ {F : X.Modules} [F.IsQuasicoherent] (U : X.affineOpens)
      (q : affineProjectiveBundle Γ(X, U) Γ(F, U)),
      F.projectiveBundleπ ((projectiveBundleGluingData F).cover.f U q) ∈
        Set.range (X.directedAffineCover.f U) := by
    intro F _ U q
    have h := Scheme.Cover.RelativeGluingData.preimage_toBase_eq_range_ι
      (projectiveBundleGluingData F) U
    have hmem : (projectiveBundleGluingData F).cover.f U q ∈
        Set.range ⇑(colimit.ι (projectiveBundleGluingData F).functor U) := ⟨q, rfl⟩
    have hmem' : (projectiveBundleGluingData F).cover.f U q ∈
        ⇑(projectiveBundleGluingData F).toBase ⁻¹' Set.range ⇑(X.directedAffineCover.f U) :=
      h.symm ▸ hmem
    exact hmem'
  have hchart_rep : ∀ {F : X.Modules} [F.IsQuasicoherent] (U : X.affineOpens)
      (pt' : F.projectiveBundle),
      F.projectiveBundleπ pt' ∈ Set.range (X.directedAffineCover.f U) →
      ∃ q : affineProjectiveBundle Γ(X, U) Γ(F, U),
        (projectiveBundleGluingData F).cover.f U q = pt' := by
    intro F _ U pt' hbase'
    have h := Scheme.Cover.RelativeGluingData.preimage_toBase_eq_range_ι
      (projectiveBundleGluingData F) U
    have hbase'' : (projectiveBundleGluingData F).toBase pt' ∈
        Set.range (X.directedAffineCover.f U) := hbase'
    obtain ⟨q, hq⟩ := (Set.ext_iff.mp h pt').mp hbase''
    exact ⟨q, hq⟩
  have hmem_aff : ∀ {R' S' : Type} [CommRing R'] [CommRing S'] {M' N' : Type}
      [AddCommGroup M'] [Module R' M'] [AddCommGroup N'] [Module S' N']
      (ψ : R' →+* S') (m' : M' →ₛₗ[ψ] N')
      (hs' : Submodule.span S' (Set.range m') = ⊤)
      (qb' : affineProjectiveBundle S' N') (a : SymmetricAlgebra R' M'),
      a ∈ ((affineProjectiveBundle.map ψ m' hs') qb').asHomogeneousIdeal.toIdeal ↔
        (SymmetricAlgebra.hironakaGradedMap ψ m') a ∈ qb'.asHomogeneousIdeal.toIdeal := by
    intro R' S' _ _ M' N' _ _ _ _ ψ m' hs' qb' a
    have hcar := AlgebraicGeometry.Proj.sheafedSpaceMap_hom_base_hom_apply_asHomogeneousIdeal_carrier
      (SymmetricAlgebra.hironakaGradedMap ψ m')
      (SymmetricAlgebra.irrelevant_le_map_gradedMap ψ m' hs') qb'
    constructor
    · intro ha
      have ha' : a ∈ ((TopCat.Hom.hom (AlgebraicGeometry.Proj.sheafedSpaceMap
          (SymmetricAlgebra.hironakaGradedMap ψ m')
          (SymmetricAlgebra.irrelevant_le_map_gradedMap ψ m' hs')).hom.base) qb').asHomogeneousIdeal :=
        ha
      have ha'' : a ∈ ⇑(SymmetricAlgebra.hironakaGradedMap ψ m') ⁻¹' ↑qb'.asHomogeneousIdeal :=
        hcar ▸ ha'
      exact ha''
    · intro ha
      have ha' : a ∈ ⇑(SymmetricAlgebra.hironakaGradedMap ψ m') ⁻¹' ↑qb'.asHomogeneousIdeal := ha
      have ha'' := hcar.symm ▸ ha'
      exact ha''
  have hchart_data : ∀ U : X.affineOpens, ∃ (m : Γ(E, (U : X.Opens)) →ₛₗ[
        (((X.presheaf.map (homOfLE (show (U : X.Opens) ≤ (𝟙 X) ⁻¹ᵁ (U : X.Opens) from le_rfl)).op).hom).comp
          (Scheme.Hom.app (𝟙 X) (U : X.Opens)).hom)]
        Γ((Eb b), (U : X.Opens))),
      (∀ t, m t = (Scheme.Modules.Hom.app (D.projection b) (U : X.Opens)) t) ∧
      ∃ hs : Submodule.span Γ(X, (U : X.Opens)) (Set.range m) = ⊤,
        ∀ qb : affineProjectiveBundle Γ(X, (U : X.Opens))
            Γ((Eb b), (U : X.Opens)),
          (projectiveBundleGluingData ((Eb b))).cover.f U qb = ptb →
          (projectiveBundleGluingData E).cover.f U
            ((affineProjectiveBundle.mapHom (CommRingCat.ofHom
              (((X.presheaf.map (homOfLE (show (U : X.Opens) ≤ (𝟙 X) ⁻¹ᵁ (U : X.Opens) from le_rfl)).op).hom).comp
                (Scheme.Hom.app (𝟙 X) (U : X.Opens)).hom)) m hs) qb) = pt := by
    intro U
    obtain ⟨m, hm, hs, hchart⟩ := Scheme.Modules.projectiveBundleMap_chart (𝟙 X) E
      ((Eb b))
      ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b) U U le_rfl
    refine ⟨m, ?_, hs, ?_⟩
    · intro t
      rw [hm t]
      show (Scheme.Modules.Hom.app (D.projection b) (U : X.Opens))
          ((Scheme.Modules.Hom.app ((Scheme.Modules.pullbackId X).hom.app E) (U : X.Opens))
            (Scheme.Hom.pullbackSectionsLE (𝟙 X) E (U : X.Opens) ((𝟙 X) ⁻¹ᵁ (U : X.Opens)) le_rfl t)) =
        (Scheme.Modules.Hom.app (D.projection b) (U : X.Opens)) t
      rw [Scheme.Hom.pullbackSectionsLE_self, Scheme.Hom.pullbackSections_id]
    · intro qb hqb
      have h2 : ((colimit.ι (projectiveBundleGluingData ((Eb b))).functor U) ≫
          (Scheme.Modules.projectiveBundleMap (𝟙 X) E ((Eb b))
            ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b))) qb =
          ((affineProjectiveBundle.mapHom (CommRingCat.ofHom
              (((X.presheaf.map (homOfLE (show (U : X.Opens) ≤ (𝟙 X) ⁻¹ᵁ (U : X.Opens) from le_rfl)).op).hom).comp
                (Scheme.Hom.app (𝟙 X) (U : X.Opens)).hom)) m hs) ≫
            (colimit.ι (projectiveBundleGluingData E).functor U)) qb := by
        rw [hchart]
        rfl
      have h2' : (Scheme.Modules.projectiveBundleMap (𝟙 X) E ((Eb b))
            ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b))
          (colimit.ι (projectiveBundleGluingData ((Eb b))).functor U qb) =
          colimit.ι (projectiveBundleGluingData E).functor U
            ((affineProjectiveBundle.mapHom (CommRingCat.ofHom
              (((X.presheaf.map (homOfLE (show (U : X.Opens) ≤ (𝟙 X) ⁻¹ᵁ (U : X.Opens) from le_rfl)).op).hom).comp
                (Scheme.Hom.app (𝟙 X) (U : X.Opens)).hom)) m hs) qb) := h2
      have hqb' : colimit.ι (projectiveBundleGluingData ((Eb b))).functor U qb =
          ptb := hqb
      rw [hqb'] at h2'
      exact h2'.symm.trans hptb
  have hvanish : ∀ c : ℤ, c ≠ b → c ∉ occurringCharacterWeights p E L haq D pt := by
    intro c hc hmemc
    obtain ⟨U, q, hq, s, hs⟩ := (mem_occurringCharacterWeights_iff p E L haq D pt c).mp hmemc
    obtain ⟨m, hm_id, hs_span, hchart_pt⟩ := hchart_data U
    have hπU : Scheme.Modules.projectiveBundleπ ((Eb b)) ptb ∈
        Set.range (X.directedAffineCover.f U) := by
      rw [← hπ, ← hq]
      exact hbase_of_chart U q
    obtain ⟨qb, hqb⟩ := hchart_rep U ptb hπU
    have hq_eq : q = (affineProjectiveBundle.mapHom (CommRingCat.ofHom
        (((X.presheaf.map (homOfLE (show (U : X.Opens) ≤ (𝟙 X) ⁻¹ᵁ (U : X.Opens) from le_rfl)).op).hom).comp
          (Scheme.Hom.app (𝟙 X) (U : X.Opens)).hom)) m hs_span) qb := by
      haveI : IsOpenImmersion ((projectiveBundleGluingData E).cover.f U) :=
        (projectiveBundleGluingData E).cover.map_prop U
      apply ((projectiveBundleGluingData E).cover.f U).isOpenEmbedding.injective
      rw [hq, hchart_pt qb hqb]
    have h0 : (Scheme.Modules.Hom.app (D.projection b) (U : X.Opens)) (Scheme.Modules.Hom.app (D.summand c).ι (U : X.Opens) s) = 0 := by
      have hcomp : (Scheme.Modules.Hom.app ((D.summand c).ι ≫ D.projection b) (U : X.Opens) s) = 0 := by
        have h2 := congrArg (fun φ => Scheme.Modules.Hom.app φ (U : X.Opens) s) (D.orthogonal c b hc)
        exact h2
      exact hcomp
    have hFa : (SymmetricAlgebra.hironakaGradedMap
        ((((X.presheaf.map (homOfLE (show (U : X.Opens) ≤ (𝟙 X) ⁻¹ᵁ (U : X.Opens) from le_rfl)).op).hom).comp
          (Scheme.Hom.app (𝟙 X) (U : X.Opens)).hom)) m)
        (SymmetricAlgebra.ι _ _ (Scheme.Modules.Hom.app (D.summand c).ι (U : X.Opens) s)) = 0 := by
      rw [SymmetricAlgebra.gradedMap_ι, hm_id, h0, map_zero]
    have hmem_q : SymmetricAlgebra.ι _ _ (Scheme.Modules.Hom.app (D.summand c).ι (U : X.Opens) s) ∈
        q.asHomogeneousIdeal.toIdeal := by
      rw [hq_eq]
      exact (hmem_aff _ m hs_span qb _).mpr (hFa.symm ▸ Ideal.zero_mem _)
    exact hs hmem_q
  have hocc : b ∈ occurringCharacterWeights p E L haq D pt := by
    have hcov : E.projectiveBundleπ pt ∈ ⋃ i, Set.range (X.directedAffineCover.f i) := by
      rw [X.directedAffineCover.iUnion_range]
      exact Set.mem_univ _
    obtain ⟨U0, hU0⟩ := Set.mem_iUnion.mp hcov
    let U : X.affineOpens := U0
    have hU : E.projectiveBundleπ pt ∈ Set.range (X.directedAffineCover.f U) := hU0
    obtain ⟨qb, hqb⟩ := hchart_rep U ptb (hπ ▸ hU)
    obtain ⟨m, hm_id, hs_span, hchart_pt⟩ := hchart_data U
    obtain ⟨t, ht⟩ : ∃ t : Γ((Eb b), (U : X.Opens)),
        SymmetricAlgebra.ι _ _ t ∉ qb.asHomogeneousIdeal.toIdeal := by
      by_contra hcon
      push_neg at hcon
      have hle : (HomogeneousIdeal.irrelevant
          (SymmetricAlgebra.grading Γ(X, (U : X.Opens))
            Γ((Eb b), (U : X.Opens)))).toIdeal ≤
          qb.asHomogeneousIdeal.toIdeal :=
        SymmetricAlgebra.irrelevant_le_span_ι.trans
          (Ideal.span_le.mpr fun _ hx => by obtain ⟨x, rfl⟩ := hx; exact hcon x)
      exact qb.not_irrelevant_le (toIdeal_le_toIdeal_iff.mp hle)
    refine (mem_occurringCharacterWeights_iff p E L haq D pt b).mpr
      ⟨U, _, hchart_pt qb hqb, t, ?_⟩
    intro hmemt
    apply ht
    have h0 : (Scheme.Modules.Hom.app (D.projection b) (U : X.Opens)) (Scheme.Modules.Hom.app (D.summand b).ι (U : X.Opens) t) = t := by
      have hcomp : (Scheme.Modules.Hom.app ((D.summand b).ι ≫ D.projection b) (U : X.Opens) t) = t := by
        have h2 := congrArg (fun φ => Scheme.Modules.Hom.app φ (U : X.Opens) t) (D.inclusion_projection b)
        exact h2
      exact hcomp
    have hFa : (SymmetricAlgebra.hironakaGradedMap
        ((((X.presheaf.map (homOfLE (show (U : X.Opens) ≤ (𝟙 X) ⁻¹ᵁ (U : X.Opens) from le_rfl)).op).hom).comp
          (Scheme.Hom.app (𝟙 X) (U : X.Opens)).hom)) m)
        (SymmetricAlgebra.ι _ _ (Scheme.Modules.Hom.app (D.summand b).ι (U : X.Opens) t)) =
        SymmetricAlgebra.ι _ _ t := by
      rw [SymmetricAlgebra.gradedMap_ι, hm_id, h0]
    exact hFa ▸ (hmem_aff _ m hs_span qb _).mp hmemt
  ext c
  constructor
  · intro hc
    rw [Set.mem_singleton_iff]
    by_contra hne
    exact hvanish c hne hc
  · intro hc
    rw [Set.mem_singleton_iff] at hc
    subst hc
    exact hocc

/-- For each integer `b`, the locus of points of the projective bundle at which
the weight `b` occurs is open. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.boundary_limit_weight_bound.0.HodgeAtoms.occurringWeightSet_isOpen"]
theorem occurringWeightSet_isOpen {R : Type} [CommRing R] {X : Scheme}
    (p : X ⟶ Spec (CommRingCat.of R))
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))) (Over.mk p)]
    (E : X.Modules) [E.IsQuasicoherent]
    (L : @CoherentLinearizationGeneral (Spec (CommRingCat.of R))
      (Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))) inferInstance X p inferInstance E)
    (haq : (Over.forget (Spec (CommRingCat.of R))).map
        (ModObj.smul (M := Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1)))
          (X := Over.mk p)) =
      (Over.forget (Spec (CommRingCat.of R))).map
        (CategoryTheory.CartesianMonoidalCategory.snd
          (Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))) (Over.mk p)))
    (D : CharacterWeightDecomposition p E L haq) (b : ℤ) :
    IsOpen {pt : E.projectiveBundle | b ∈ occurringCharacterWeights p E L haq D pt} := by
  have hset : {pt : E.projectiveBundle | b ∈ occurringCharacterWeights p E L haq D pt} =
      ⋃ (U : X.affineOpens) (s : Γ((D.summand b).toSheafOfModules, U)),
        (projectiveBundleGluingData E).cover.f U ''
          {q : affineProjectiveBundle Γ(X, U) Γ(E, U) |
            q ∈ Proj.basicOpen (SymmetricAlgebra.grading Γ(X, U) Γ(E, U))
              (SymmetricAlgebra.ι Γ(X, U) Γ(E, U)
                (Scheme.Modules.Hom.app (D.summand b).ι U s))} := by
    ext pt
    constructor
    · intro h
      obtain ⟨U, q, hq, s, hs⟩ :=
        (mem_occurringCharacterWeights_iff p E L haq D pt b).mp h
      refine Set.mem_iUnion.mpr ⟨U, Set.mem_iUnion.mpr ⟨s, ⟨q, ?_, hq⟩⟩⟩
      exact (Proj.mem_basicOpen _ _ _).mpr
        (fun hmem => hs (HomogeneousIdeal.mem_iff.mpr hmem))
    · intro h
      obtain ⟨U, hU⟩ := Set.mem_iUnion.mp h
      obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hU
      obtain ⟨q, hq, rfl⟩ := hs
      have hq' := (Proj.mem_basicOpen _ _ _).mp hq
      exact (mem_occurringCharacterWeights_iff p E L haq D _ b).mpr
        ⟨U, q, rfl, s, fun hmem => hq' (HomogeneousIdeal.mem_iff.mp hmem)⟩
  rw [hset]
  apply isOpen_iUnion
  intro U
  apply isOpen_iUnion
  intro s
  haveI : AlgebraicGeometry.IsOpenImmersion ((projectiveBundleGluingData E).cover.f U) :=
    (projectiveBundleGluingData E).cover.map_prop U
  exact Scheme.Hom.isOpenMap _ _ (Proj.basicOpen _ _).isOpen

end HodgeAtoms
