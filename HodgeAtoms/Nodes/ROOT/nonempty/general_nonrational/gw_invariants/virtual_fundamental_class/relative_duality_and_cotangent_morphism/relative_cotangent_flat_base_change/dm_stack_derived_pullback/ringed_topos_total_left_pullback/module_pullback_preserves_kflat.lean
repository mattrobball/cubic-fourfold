module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions.exists.child1.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_preserves_kflat.pushforward_id_acyclic_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_preserves_kflat.pushforward_id_tensor_projection
import TauCeti.Algebra.Homology.Monoidal.KFlat.Tensor
import TauCeti.Algebra.Homology.Adjunction
import TauCeti.Algebra.Homology.HomotopyCategory.MappingCone
import TauCeti.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Abelian.Refinements
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat.inverse_image_preserves_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat.module_inverse_image_exact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_public.moduleInverseImage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.bounded_above_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.subcategory_localization
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Every cycle sheaf of an acyclic K-flat cochain complex with flat terms is flat. -/
lemma acyclic_kflat_cycles_flat
    (R : Sheaf J CommRingCat.{w})
    (Ck : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ)
    (hC_acyc : Ck.Acyclic) (hC_kflat : CochainComplex.IsKFlat Ck)
    (hC_flat : ∀ n, Flat R (Ck.X n)) (n : ℤ) :
    Flat R (Ck.cycles n) := by
  have hGen : ∀ M : SheafOfModules.{w} (ringCatSheaf R),
      ∃ (E : SheafOfModules.{w} (ringCatSheaf R)) (p : E ⟶ M), Epi p ∧ Flat R E := by
    intro M
    obtain ⟨ι, X, f, hf, hflat⟩ := flatSheafGenerators R M
    exact ⟨_, f, hf, hflat⟩
  choose E p hpE hFlatE using hGen
  have : ∀ X, Epi (p X) := hpE
  have : ∀ X, PreservesFiniteLimits (tensorLeft (E X)) := fun X => (hFlatE X).1
  have : ∀ X, PreservesFiniteColimits (tensorLeft (E X)) := fun X => (hFlatE X).2
  have : HasFilteredColimitsOfSize.{0, 0} (SheafOfModules.{w} (ringCatSheaf R)) :=
    hasFilteredColimitsOfSize_shrink.{0, 0, w, w}
  have : AB5OfSize.{0, 0} (SheafOfModules.{w} (ringCatSheaf R)) :=
    AB5OfSize_shrink.{0, 0, w, w} _
  have : HasFiniteBiproducts (SheafOfModules.{w} (ringCatSheaf R)) := Abelian.hasFiniteBiproducts
  have : CountableAB4 (SheafOfModules.{w} (ringCatSheaf R)) := CountableAB4.of_countableAB5 _
  have hLeftRes : (CochainComplex.KFlat.localizerMorphism
      (SheafOfModules.{w} (ringCatSheaf R))).HasLeftResolutions := fun A =>
    ⟨{ X₁ := CochainComplex.KFlat.mk (CochainComplex.kFlatResolution E p A)
       w := eqToHom (by
          rw [CochainComplex.KFlat.localizerMorphism_functor]
          exact CochainComplex.KFlat.mk_obj _) ≫ CochainComplex.kFlatResolution.π E p A
       hw := (HomologicalComplex.mem_quasiIso_iff _).2 inferInstance }⟩
  have hCM : ∀ M : SheafOfModules.{w} (ringCatSheaf R),
      (((tensorRight M).mapHomologicalComplex (.up ℤ)).obj Ck).Acyclic := by
    open ZeroObject in
    have hZeroKFlat : CochainComplex.IsKFlat
        (0 : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ) := by
      constructor
      intro A _ i
      have hz : IsZero (HomologicalComplex.tensorObj
          (0 : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ) A) :=
        ((MonoidalCategory.curriedTensor _).map₂CochainComplex.flip.obj A).map_isZero
          (Limits.isZero_zero _)
      exact HomologicalComplex.acyclic_of_isZero _ hz i
    have hZeroToCk : QuasiIso
        (0 : (0 : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ) ⟶ Ck) :=
      (quasiIso_iff _).2 fun i =>
        (quasiIsoAt_iff_exactAt' _ i (hC_acyc i)).2
          (HomologicalComplex.acyclic_of_isZero _ (Limits.isZero_zero _) i)
    intro M
    let fM := ((tensorRight M).mapHomologicalComplex (.up ℤ)).map
      (0 : (0 : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ) ⟶ Ck)
    have hqi : QuasiIso fM :=
      CochainComplex.quasiIso_mapHomologicalComplex_tensorRight_of_isKFlat M _
    have hz : IsZero (((tensorRight M).mapHomologicalComplex (.up ℤ)).obj
        (0 : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ)) :=
      ((tensorRight M).mapHomologicalComplex (.up ℤ)).map_isZero (Limits.isZero_zero _)
    intro i
    have : QuasiIsoAt fM i := (quasiIso_iff fM).1 hqi i
    exact (quasiIsoAt_iff_exactAt fM i (HomologicalComplex.acyclic_of_isZero _ hz i)).1 inferInstance
  have hMonoCycles : ∀ (M : SheafOfModules.{w} (ringCatSheaf R)),
      Mono ((tensorRight M).map (Ck.iCycles n)) := by
    intro M
    have hEpiToCycles : Epi (Ck.toCycles (n - 1) n) := by
      have hZeroH : IsZero (Ck.homology n) := (exactAt_iff_isZero_homology Ck n).1 (hC_acyc n)
      have hCok := Ck.homologyIsCokernel (n - 1) n (by simp)
      refine ⟨fun {Z} g₁ g₂ hg => ?_⟩
      rw [← sub_eq_zero]
      have hsub : Ck.toCycles (n - 1) n ≫ (g₁ - g₂) = 0 := by
        rw [Preadditive.comp_sub, hg, sub_self]
      have hfac := hCok.fac (CokernelCofork.ofπ (g₁ - g₂) hsub) WalkingParallelPair.one
      change Ck.homologyπ n ≫ hCok.desc (CokernelCofork.ofπ (g₁ - g₂) hsub) = g₁ - g₂ at hfac
      rw [← hfac, hZeroH.eq_of_src (hCok.desc (CokernelCofork.ofπ (g₁ - g₂) hsub)) 0, comp_zero]
    have hEpiP : Epi ((tensorRight M).map (Ck.toCycles (n - 1) n)) := inferInstance
    have hT' : (((tensorRight M).mapHomologicalComplex (.up ℤ)).obj Ck).ExactAt (n - 1) :=
      hCM M (n - 1)
    have hEx' := ((((tensorRight M).mapHomologicalComplex (.up ℤ)).obj Ck).exactAt_iff'
      (n - 2) (n - 1) n (by simp; omega) (by simp)).1 hT'
    refine Preadditive.mono_of_cancel_zero _ fun {A} a ha => ?_
    obtain ⟨A₁, π₁, _, x, hx⟩ := surjective_up_to_refinements_of_epi
      ((tensorRight M).map (Ck.toCycles (n - 1) n)) a
    have hxg : x ≫ (((tensorRight M).mapHomologicalComplex (.up ℤ)).obj Ck).d (n - 1) n = 0 := by
      change x ≫ (tensorRight M).map (Ck.d (n - 1) n) = 0
      rw [← Ck.toCycles_i (n - 1) n, Functor.map_comp, ← reassoc_of% hx, ha, comp_zero]
    obtain ⟨A₂, π₂, _, y, hy⟩ := hEx'.exact_up_to_refinements x hxg
    have h0 : π₂ ≫ π₁ ≫ a = 0 := by
      rw [hx, ← Category.assoc, hy, Category.assoc]
      change y ≫ (tensorRight M).map (Ck.d (n - 2) (n - 1)) ≫
        (tensorRight M).map (Ck.toCycles (n - 1) n) = 0
      rw [← Functor.map_comp]
      have hcomp0 : Ck.d (n - 2) (n - 1) ≫ Ck.toCycles (n - 1) n = 0 := by
        rw [← cancel_mono (Ck.iCycles n), Category.assoc, Ck.toCycles_i, Ck.d_comp_d, zero_comp]
      rw [hcomp0, Functor.map_zero, comp_zero]
    exact (cancel_epi (π₂ ≫ π₁)).1 (by simpa [Category.assoc] using h0)
  have hPresMono : (tensorLeft (Ck.cycles n)).PreservesMonomorphisms := by
    constructor
    intro N₁ N₂ u hu
    have hFlatN := hC_flat n
    have : PreservesFiniteLimits (tensorLeft (Ck.X n)) := hFlatN.1
    have h1 : Mono (Ck.iCycles n ▷ N₁) := hMonoCycles N₁
    have h2 : Mono (Ck.X n ◁ u) := (tensorLeft (Ck.X n)).map_mono u
    have hsq : (Ck.cycles n ◁ u) ≫ (Ck.iCycles n ▷ N₂) = (Ck.iCycles n ▷ N₁) ≫ (Ck.X n ◁ u) :=
      MonoidalCategory.whisker_exchange (Ck.iCycles n) u
    have hcomp : Mono ((Ck.cycles n ◁ u) ≫ (Ck.iCycles n ▷ N₂)) := by
      rw [hsq]
      exact mono_comp _ _
    exact mono_of_mono (Ck.cycles n ◁ u) (Ck.iCycles n ▷ N₂)
  exact ⟨Functor.preservesFiniteLimits_of_preservesMonomorphisms _, inferInstance⟩

/-- A cochain complex of sheaves of modules whose terms and cycles are all flat is K-flat,
as the sequential colimit of its bounded-above canonical truncations. -/
lemma isKFlat_of_flat_terms_and_cycles
    (R : Sheaf K CommRingCat.{w})
    (Dc : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ)
    (hD_flat : ∀ i, Flat R (Dc.X i))
    (hD_cycles_flat : ∀ i, Flat R (Dc.cycles i)) :
    CochainComplex.IsKFlat Dc := by
  have : HasFilteredColimitsOfSize.{0, 0} (SheafOfModules.{w} (ringCatSheaf R)) :=
    hasFilteredColimitsOfSize_shrink.{0, 0, w, w}
  have : AB5OfSize.{0, 0} (SheafOfModules.{w} (ringCatSheaf R)) :=
    AB5OfSize_shrink.{0, 0, w, w} _
  have hFlatIso : ∀ {M N : SheafOfModules.{w} (ringCatSheaf R)},
      (M ≅ N) → Flat R M → Flat R N :=
    fun e hM => (exactFunctor _ _).prop_of_iso ((tensoringLeft _).mapIso e) hM
  have hFlatZero : ∀ {M : SheafOfModules.{w} (ringCatSheaf R)}, IsZero M → Flat R M := by
    intro M hM
    have hPresMono : (tensorLeft M).PreservesMonomorphisms := by
      constructor
      intro A B u _
      have hZA : IsZero (M ⊗ A) := (tensorRight A).map_isZero hM
      exact hZA.mono _
    exact ⟨Functor.preservesFiniteLimits_of_preservesMonomorphisms _, inferInstance⟩
  have hTm_flat : ∀ (m : ℕ) (i : ℤ), Flat R ((Dc.truncLE (m : ℤ)).X i) := by
    intro m i
    rcases lt_trichotomy i (m : ℤ) with hlt | rfl | hgt
    · exact hFlatIso (Dc.truncLEXIso (m : ℤ) i hlt).symm (hD_flat i)
    · exact hFlatIso (Dc.truncLEXIsoCycles (m : ℤ)).symm (hD_cycles_flat (m : ℤ))
    · exact hFlatZero ((Dc.truncLE (m : ℤ)).isZero_of_isStrictlyLE (m : ℤ) i hgt)
  have hTm_kflat : ∀ m : ℕ, CochainComplex.IsKFlat (Dc.truncLE (m : ℤ)) := fun m =>
    FlatKResolution.bounded_above_flat R (Dc.truncLE (m : ℤ)) (m : ℤ)
      (fun i hi => (Dc.truncLE (m : ℤ)).isZero_of_isStrictlyLE (m : ℤ) i hi) (hTm_flat m)
  have hStepIso : ∀ m : ℕ, IsIso ((Dc.truncLE (m : ℤ)).ιTruncLE ((m + 1 : ℕ) : ℤ)) := by
    intro m
    have : (Dc.truncLE (m : ℤ)).IsStrictlyLE ((m + 1 : ℕ) : ℤ) :=
      CochainComplex.isStrictlyLE_of_le (Dc.truncLE (m : ℤ)) (m : ℤ) ((m + 1 : ℕ) : ℤ) (by omega)
    infer_instance
  let step (m : ℕ) : Dc.truncLE (m : ℤ) ⟶ Dc.truncLE ((m + 1 : ℕ) : ℤ) :=
    have := hStepIso m
    inv ((Dc.truncLE (m : ℤ)).ιTruncLE ((m + 1 : ℕ) : ℤ)) ≫
      CochainComplex.truncLEMap (Dc.ιTruncLE (m : ℤ)) ((m + 1 : ℕ) : ℤ)
  have hStepComm (m : ℕ) : step m ≫ Dc.ιTruncLE ((m + 1 : ℕ) : ℤ) = Dc.ιTruncLE (m : ℤ) := by
    have := hStepIso m
    dsimp [step]
    rw [Category.assoc, CochainComplex.ιTruncLE_naturality, IsIso.inv_hom_id_assoc]
  let seq : ℕ ⥤ CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ :=
    Functor.ofSequence step
  let coc : Cocone seq :=
    { pt := Dc
      ι := NatTrans.ofSequence (fun m => Dc.ιTruncLE (m : ℤ)) fun m => by
        rw [Functor.ofSequence_map_homOfLE_succ, Functor.const_obj_map]
        exact (hStepComm m).trans (Category.comp_id _).symm }
  have hIsoTruncLE : ∀ (m : ℕ) (i : ℤ), i < (m : ℤ) → IsIso ((Dc.ιTruncLE (m : ℤ)).f i) := by
    intro m i hi
    let e := ComplexShape.embeddingUpIntLE (m : ℤ)
    change IsIso ((Dc.op.πTruncGE e.op).f i).unop
    have h1 : IsIso ((Dc.op.πTruncGE e.op).f i) := by
      let j : ℕ := ((m : ℤ) - i).natAbs
      have hj : e.op.f j = i := by
        change (m : ℤ) - (j : ℤ) = i
        dsimp [j]
        rw [Int.natAbs_of_nonneg (by omega)]
        omega
      have hnb : ¬ e.op.BoundaryGE j := by
        intro h
        have h' : e.BoundaryLE j := by simpa using h
        rw [ComplexShape.boundaryLE_embeddingUpIntLE_iff] at h'
        dsimp [j] at h'
        omega
      dsimp [HomologicalComplex.πTruncGE]
      rw [e.op.isIso_liftExtend_f_iff _ _ hj]
      exact Dc.op.isIso_restrictionToTruncGE' e.op j hnb
    infer_instance
  have hColim : IsColimit coc := by
    refine HomologicalComplex.isColimitOfEval seq coc fun i => ?_
    let N : ℕ := (max 0 (i + 1)).toNat
    have hN : i < (N : ℤ) := by
      have : (N : ℤ) = max 0 (i + 1) := Int.toNat_of_nonneg (le_max_left 0 (i + 1))
      omega
    have hIsoN : IsIso (((HomologicalComplex.eval _ _ i).mapCocone coc).ι.app N) :=
      hIsoTruncLE N i hN
    refine
      { desc := fun s => inv (((HomologicalComplex.eval _ _ i).mapCocone coc).ι.app N) ≫ s.ι.app N
        fac := fun s m => ?_
        uniq := fun s g hg => ?_ }
    · let M := max m N
      have hmM : m ≤ M := le_max_left m N
      have hNM : N ≤ M := le_max_right m N
      have hIsoM : IsIso (((HomologicalComplex.eval _ _ i).mapCocone coc).ι.app M) :=
        hIsoTruncLE M i (by omega)
      have hNm : ((seq ⋙ HomologicalComplex.eval _ _ i).map (homOfLE hNM)) ≫
          ((HomologicalComplex.eval _ _ i).mapCocone coc).ι.app M =
          ((HomologicalComplex.eval _ _ i).mapCocone coc).ι.app N :=
        ((HomologicalComplex.eval _ _ i).mapCocone coc).w (homOfLE hNM)
      have hMm : ((seq ⋙ HomologicalComplex.eval _ _ i).map (homOfLE hmM)) ≫
          ((HomologicalComplex.eval _ _ i).mapCocone coc).ι.app M =
          ((HomologicalComplex.eval _ _ i).mapCocone coc).ι.app m :=
        ((HomologicalComplex.eval _ _ i).mapCocone coc).w (homOfLE hmM)
      have hIsoMapNM : IsIso ((seq ⋙ HomologicalComplex.eval _ _ i).map (homOfLE hNM)) := by
        have : IsIso (((seq ⋙ HomologicalComplex.eval _ _ i).map (homOfLE hNM)) ≫
            ((HomologicalComplex.eval _ _ i).mapCocone coc).ι.app M) := by
          rw [hNm]
          exact hIsoN
        exact IsIso.of_isIso_comp_right ((seq ⋙ HomologicalComplex.eval _ _ i).map (homOfLE hNM))
          (((HomologicalComplex.eval _ _ i).mapCocone coc).ι.app M)
      calc ((HomologicalComplex.eval _ _ i).mapCocone coc).ι.app m ≫
            (inv (((HomologicalComplex.eval _ _ i).mapCocone coc).ι.app N) ≫ s.ι.app N)
          = ((seq ⋙ HomologicalComplex.eval _ _ i).map (homOfLE hmM)) ≫
              (((HomologicalComplex.eval _ _ i).mapCocone coc).ι.app M ≫
                inv (((HomologicalComplex.eval _ _ i).mapCocone coc).ι.app N)) ≫ s.ι.app N := by
            rw [← hMm]; simp [Category.assoc]
        _ = ((seq ⋙ HomologicalComplex.eval _ _ i).map (homOfLE hmM)) ≫
              inv ((seq ⋙ HomologicalComplex.eval _ _ i).map (homOfLE hNM)) ≫ s.ι.app N := by
            have hinv : ((HomologicalComplex.eval _ _ i).mapCocone coc).ι.app M ≫
                inv (((HomologicalComplex.eval _ _ i).mapCocone coc).ι.app N) =
                inv ((seq ⋙ HomologicalComplex.eval _ _ i).map (homOfLE hNM)) := by
              symm
              apply IsIso.inv_eq_of_hom_inv_id
              rw [← Category.assoc, hNm, IsIso.hom_inv_id]
            rw [hinv]
        _ = ((seq ⋙ HomologicalComplex.eval _ _ i).map (homOfLE hmM)) ≫ s.ι.app M := by
            congr 1
            rw [IsIso.inv_comp_eq, s.w (homOfLE hNM)]
        _ = s.ι.app m := s.w (homOfLE hmM)
    · rw [IsIso.eq_inv_comp]
      exact hg N
  have : ∀ m, CochainComplex.IsKFlat (seq.obj m) := hTm_kflat
  exact CochainComplex.isKFlat_of_isColimit hColim

/-- Degreewise module inverse image along a geometric morphism sends a K-flat complex with
flat terms to a K-flat complex. -/
lemma moduleInverseImage_preserves_kflat
    (f : GeometricMorphism J K) (R : Sheaf J CommRingCat.{w})
    [(moduleInverseImage f R).PreservesZeroMorphisms]
    (P : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ)
    (hPflat : ∀ i, Flat R (P.X i)) (hPk : CochainComplex.IsKFlat P) :
    CochainComplex.IsKFlat
      (((moduleInverseImage f R).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) := by
  let R' : Sheaf K CommRingCat.{w} := (ringedInverseImage f).obj R
  let Finv : SheafOfModules.{w} (ringCatSheaf R) ⥤ SheafOfModules.{w} (ringCatSheaf R') :=
    moduleInverseImage f R
  have hFinv_exact := moduleInverseImage_exact f R
  have : PreservesFiniteLimits Finv := hFinv_exact.1
  have : PreservesFiniteColimits Finv := hFinv_exact.2
  have : Finv.Additive := Functor.additive_of_preserves_binary_products Finv
  have hFinv_adj : ∃ (R_adj : SheafOfModules.{w} (ringCatSheaf R') ⥤ SheafOfModules.{w} (ringCatSheaf R)),
      Nonempty (Finv ⊣ R_adj) := by
    let ψ : RingedToposMorphism R R' := ⟨f, 𝟙 R'⟩
    have hadj := modulePullbackDirectImageAdjunction R R' ψ
    let αid : ringCatSheaf R' ⟶ ((𝟭 D).sheafPushforwardContinuous RingCat.{w} K K).obj (ringCatSheaf R') :=
      (sheafCompose K (forget₂ CommRingCat RingCat.{w})).map (𝟙 R') ≫
        (Functor.sheafPushforwardContinuousId RingCat.{w} K).inv.app (ringCatSheaf R')
    have hαid : αid = 𝟙 (ringCatSheaf R') := by
      ext U x
      rfl
    let : (PresheafOfModules.pushforward.{w} (F := 𝟭 D) αid.hom).IsRightAdjoint :=
      Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
        (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 D) αid.hom)
    let : (SheafOfModules.pushforward.{w} (F := 𝟭 D) (J := K) (K := K) αid).IsRightAdjoint :=
      (SheafOfModules.PullbackConstruction.adjunction.{w}
        (F := 𝟭 D) (J := K) (K := K) αid).isRightAdjoint
    have hIsoExt : SheafOfModules.pullback.{w} (F := 𝟭 D) (J := K) (K := K) αid ≅ 𝟭 _ := by
      let ePush : SheafOfModules.pushforward.{w} (F := 𝟭 D) (J := K) (K := K) αid ≅ 𝟭 _ :=
        (eqToIso (congrArg (fun x => SheafOfModules.pushforward.{w} (F := 𝟭 D) (J := K) (K := K) x) hαid)) ≪≫
          SheafOfModules.pushforwardId (ringCatSheaf R')
      exact (SheafOfModules.pullbackPushforwardAdjunction.{w} (F := 𝟭 D) (J := K) (K := K) αid).leftAdjointIdIso ePush
    have hIso : modulePullback R R' ψ ≅ Finv :=
      (Functor.isoWhiskerLeft Finv hIsoExt) ≪≫ Functor.rightUnitor Finv
    exact ⟨moduleDirectImage ψ, ⟨hadj.ofNatIsoLeft hIso⟩⟩
  obtain ⟨R_adj, ⟨adjFinv⟩⟩ := hFinv_adj
  have : Finv.IsLeftAdjoint := adjFinv.isLeftAdjoint
  have : R_adj.IsRightAdjoint := adjFinv.isRightAdjoint
  have : R_adj.PreservesZeroMorphisms := by
    have : PreservesLimits R_adj := inferInstance
    infer_instance
  have hFinv_splitSES : ∀ (S₀ : ShortComplex (CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ)),
      S₀.ShortExact → (∀ i, IsSplitMono (S₀.f.f i)) →
      let S₁ := S₀.map (Finv.mapHomologicalComplex (.up ℤ))
      S₁.ShortExact ∧ ∀ i, IsSplitMono (S₁.f.f i) := by
    intro S₀ hS₀ hsplit
    refine ⟨?_, fun i => ?_⟩
    · exact HomologicalComplex.shortExact_of_degreewise_shortExact _ fun i => by
        have hi : (S₀.map (HomologicalComplex.eval _ _ i)).ShortExact :=
          ShortComplex.ShortExact.map_of_exact hS₀ (HomologicalComplex.eval _ _ i)
        exact hi.map_of_exact Finv
    · have := hsplit i
      exact IsSplitMono.mk'
        { retraction := Finv.map (retraction (S₀.f.f i))
          id := by
            change Finv.map (S₀.f.f i) ≫ Finv.map (retraction (S₀.f.f i)) = 𝟙 _
            rw [← Finv.map_comp, IsSplitMono.id, Finv.map_id] }
  have hGen : ∀ M : SheafOfModules.{w} (ringCatSheaf R),
      ∃ (E : SheafOfModules.{w} (ringCatSheaf R)) (p : E ⟶ M), Epi p ∧ Flat R E := by
    intro M
    obtain ⟨ι, X, f', hf', hflat⟩ := flatSheafGenerators R M
    exact ⟨_, f', hf', hflat⟩
  choose E p hpE hFlatE using hGen
  have : ∀ X, Epi (p X) := hpE
  have : ∀ X, PreservesFiniteLimits (tensorLeft (E X)) := fun X => (hFlatE X).1
  have : ∀ X, PreservesFiniteColimits (tensorLeft (E X)) := fun X => (hFlatE X).2
  have : HasFilteredColimitsOfSize.{0, 0} (SheafOfModules.{w} (ringCatSheaf R)) :=
    hasFilteredColimitsOfSize_shrink.{0, 0, w, w}
  have : AB5OfSize.{0, 0} (SheafOfModules.{w} (ringCatSheaf R)) :=
    AB5OfSize_shrink.{0, 0, w, w} _
  have : HasFiniteBiproducts (SheafOfModules.{w} (ringCatSheaf R)) := Abelian.hasFiniteBiproducts
  have : CountableAB4 (SheafOfModules.{w} (ringCatSheaf R)) := CountableAB4.of_countableAB5 _
  have : HasFilteredColimitsOfSize.{0, 0} (SheafOfModules.{w} (ringCatSheaf R')) :=
    hasFilteredColimitsOfSize_shrink.{0, 0, w, w}
  have : AB5OfSize.{0, 0} (SheafOfModules.{w} (ringCatSheaf R')) :=
    AB5OfSize_shrink.{0, 0, w, w} _
  have : HasFiniteBiproducts (SheafOfModules.{w} (ringCatSheaf R')) := Abelian.hasFiniteBiproducts
  have : CountableAB4 (SheafOfModules.{w} (ringCatSheaf R')) := CountableAB4.of_countableAB5 _
  let Q := CochainComplex.kFlatResolution E p P
  let π : Q ⟶ P := CochainComplex.kFlatResolution.π E p P
  have hQ_qi : QuasiIso π := inferInstance
  have hQ_kflat : CochainComplex.IsKFlat Q := inferInstance
  have hQ_flat : ∀ n, Flat R (Q.X n) := fun n => ⟨inferInstance, inferInstance⟩
  have hFinv_graded : ∀ (G : ℤ → SheafOfModules.{w} (ringCatSheaf R)),
      (∀ n, Flat R (G n)) →
      CochainComplex.IsKFlat
        ((Finv.mapHomologicalComplex (.up ℤ)).obj (HomologicalComplex.graded (.up ℤ) G)) := by
    intro G hG
    have (i : ℤ) : PreservesFiniteLimits
        (tensorLeft (((Finv.mapHomologicalComplex (.up ℤ)).obj
          (HomologicalComplex.graded (.up ℤ) G)).X i)) :=
      (inverseImage_preserves_flat f R (G i) (hG i)).1
    have (i : ℤ) : PreservesFiniteColimits
        (tensorLeft (((Finv.mapHomologicalComplex (.up ℤ)).obj
          (HomologicalComplex.graded (.up ℤ) G)).X i)) :=
      (inverseImage_preserves_flat f R (G i) (hG i)).2
    exact CochainComplex.isKFlat_of_d_eq_zero _ fun i j => by
      simp [HomologicalComplex.graded]
  have hFinv_stage : ∀ k, CochainComplex.IsKFlat
      ((Finv.mapHomologicalComplex (.up ℤ)).obj ((CochainComplex.kFlatResolution.sequence E p P).obj k)) := by
    intro k
    induction k with
    | zero =>
      rw [CochainComplex.kFlatResolution.sequence_obj_zero]
      exact hFinv_graded _ fun n => hFlatE _
    | succ k ih =>
      rw [CochainComplex.kFlatResolution.sequence_obj_succ]
      set g := CochainComplex.kFlatResolution.attachingMap
        ((CochainComplex.kFlatResolution.toComplex E p P).app k)
        (fun n => p (CochainComplex.kFlatResolution.boundaryPairs
          ((CochainComplex.kFlatResolution.toComplex E p P).app k) n))
      let S₀ := CochainComplex.mappingCone.triangleRotateShortComplex g
      have hS₀ : S₀.ShortExact := HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n =>
        (CochainComplex.mappingCone.triangleRotateShortComplexSplitting g n).shortExact
      have hsp₀ (n : ℤ) : IsSplitMono (S₀.f.f n) :=
        (CochainComplex.mappingCone.triangleRotateShortComplexSplitting g n).isSplitMono_f
      obtain ⟨hS₁, hsp₁⟩ := hFinv_splitSES S₀ hS₀ hsp₀
      have : CochainComplex.IsKFlat (S₀.map (Finv.mapHomologicalComplex (.up ℤ))).X₁ := ih
      have hGrK : CochainComplex.IsKFlat
          ((Finv.mapHomologicalComplex (.up ℤ)).obj
            (HomologicalComplex.graded (.up ℤ) fun n =>
              E (CochainComplex.kFlatResolution.boundaryPairs
                ((CochainComplex.kFlatResolution.toComplex E p P).app k) n))) :=
        hFinv_graded _ fun n => hFlatE _
      have hShiftK : CochainComplex.IsKFlat
          ((Finv.mapHomologicalComplex (.up ℤ) ⋙
            shiftFunctor (HomologicalComplex (SheafOfModules.{w} (ringCatSheaf R')) (.up ℤ)) (1 : ℤ)).obj
            (CochainComplex.mappingCone.triangle g).obj₁) :=
        CochainComplex.isKFlat_shift
          ((Finv.mapHomologicalComplex (.up ℤ)).obj
            (HomologicalComplex.graded (.up ℤ) fun n =>
              E (CochainComplex.kFlatResolution.boundaryPairs
                ((CochainComplex.kFlatResolution.toComplex E p P).app k) n))) (1 : ℤ)
      have : CochainComplex.IsKFlat (S₀.map (Finv.mapHomologicalComplex (.up ℤ))).X₃ :=
        @CochainComplex.isKFlat_of_iso _ _ _ _ _ _ _ _
          (((Finv.mapHomologicalComplex (.up ℤ)).commShiftIso (1 : ℤ)).app _).symm hShiftK
      exact hS₁.isKFlat_X₂
  have hFinvQ_kflat : CochainComplex.IsKFlat ((Finv.mapHomologicalComplex (.up ℤ)).obj Q) := by
    have : (Finv.mapHomologicalComplex (.up ℤ)).IsLeftAdjoint :=
      ((Adjunction.mapHomologicalComplex adjFinv) (.up ℤ)).isLeftAdjoint
    have : ∀ k, CochainComplex.IsKFlat
        ((CochainComplex.kFlatResolution.sequence E p P ⋙
          Finv.mapHomologicalComplex (.up ℤ)).obj k) := hFinv_stage
    have hColim := isColimitOfPreserves (Finv.mapHomologicalComplex (.up ℤ))
      (colimit.isColimit (CochainComplex.kFlatResolution.sequence E p P))
    exact CochainComplex.isKFlat_of_isColimit (G := CochainComplex.kFlatResolution.sequence E p P ⋙
      Finv.mapHomologicalComplex (.up ℤ)) hColim
  let Ck := CochainComplex.mappingCone π
  have hC_acyc : Ck.Acyclic := (CochainComplex.quasiIso_iff_acyclic_mappingCone π).1 hQ_qi
  have hC_kflat_flat := (FlatKResolution.subcategory_localization.{w, w} R).2.1 π hQ_kflat hPk hQ_flat hPflat
  have hC_cycles_flat : ∀ n, Flat R (Ck.cycles n) :=
    acyclic_kflat_cycles_flat R Ck hC_acyc hC_kflat_flat.1 hC_kflat_flat.2
  have hFinvC_kflat : CochainComplex.IsKFlat ((Finv.mapHomologicalComplex (.up ℤ)).obj Ck) := by
    refine isKFlat_of_flat_terms_and_cycles R' _ (fun i =>
      inverseImage_preserves_flat f R (Ck.X i) (hC_kflat_flat.2 i)) (fun i => ?_)
    have eCyc : Finv.obj (Ck.cycles i) ≅ ((Finv.mapHomologicalComplex (.up ℤ)).obj Ck).cycles i :=
      (ShortComplex.mapCyclesIso (Ck.sc i) Finv).symm
    exact (exactFunctor _ _).prop_of_iso ((tensoringLeft _).mapIso eCyc)
      (inverseImage_preserves_flat f R (Ck.cycles i) (hC_cycles_flat i))
  let S₀ := CochainComplex.mappingCone.triangleRotateShortComplex π
  have hS₀ : S₀.ShortExact := HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n =>
    (CochainComplex.mappingCone.triangleRotateShortComplexSplitting π n).shortExact
  have hsp₀ (n : ℤ) : IsSplitMono (S₀.f.f n) :=
    (CochainComplex.mappingCone.triangleRotateShortComplexSplitting π n).isSplitMono_f
  obtain ⟨hS₁, hsp₁⟩ := hFinv_splitSES S₀ hS₀ hsp₀
  have : CochainComplex.IsKFlat (S₀.map (Finv.mapHomologicalComplex (.up ℤ))).X₂ := hFinvC_kflat
  have hShiftQ : CochainComplex.IsKFlat
      ((Finv.mapHomologicalComplex (.up ℤ) ⋙
        shiftFunctor (HomologicalComplex (SheafOfModules.{w} (ringCatSheaf R')) (.up ℤ)) (1 : ℤ)).obj Q) :=
    CochainComplex.isKFlat_shift ((Finv.mapHomologicalComplex (.up ℤ)).obj Q) (1 : ℤ)
  have : CochainComplex.IsKFlat (S₀.map (Finv.mapHomologicalComplex (.up ℤ))).X₃ :=
    @CochainComplex.isKFlat_of_iso _ _ _ _ _ _ _ _
      (((Finv.mapHomologicalComplex (.up ℤ)).commShiftIso (1 : ℤ)).app Q).symm hShiftQ
  exact hS₁.isKFlat_X₁

/-- Degreewise scalar extension along a morphism of ring sheaves on the same site preserves
K-flat complexes. -/
lemma scalarExtension_preserves_kflat
    (R' S : Sheaf K CommRingCat.{w})
    (α : ringCatSheaf R' ⟶ ((𝟭 D).sheafPushforwardContinuous RingCat.{w} K K).obj (ringCatSheaf S))
    [(SheafOfModules.pushforward.{w} (F := 𝟭 D) (J := K) (K := K) α).IsRightAdjoint]
    [(SheafOfModules.pullback.{w} (F := 𝟭 D) (J := K) (K := K) α).PreservesZeroMorphisms]
    (Q' : CochainComplex (SheafOfModules.{w} (ringCatSheaf R')) ℤ)
    (hQ' : CochainComplex.IsKFlat Q') :
    CochainComplex.IsKFlat
      (((SheafOfModules.pullback.{w} (F := 𝟭 D) (J := K) (K := K) α).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj Q') := by
  let U := SheafOfModules.pushforward.{w} (F := 𝟭 D) (J := K) (K := K) α
  have : PreservesFiniteLimits U := inferInstance
  have : U.Additive := Functor.additive_of_preserves_binary_products U
  constructor
  intro A hA
  have hUA := (pushforwardId_acyclic_iff α A).2 hA
  obtain ⟨e⟩ := pushforwardId_tensor_projection R' S α Q' A
  exact (pushforwardId_acyclic_iff α _).1 fun i => ExactAt.of_iso (hQ'.acyclic_tensor _ hUA i) e


end CategoryTheory.Sheaf
