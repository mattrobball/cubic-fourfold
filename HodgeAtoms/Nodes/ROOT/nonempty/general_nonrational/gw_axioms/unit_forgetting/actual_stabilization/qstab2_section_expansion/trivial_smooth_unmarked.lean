module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_groupoids
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import HodgeAtoms.Nodes.«def».stack_layer.special_point_count
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness.contracted_component_fibre_special_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness.component_normalization_points
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import StacksFrontier.AlgebraicGeometry.ComponentDegreeReduction.Basic

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The special case of the section expansion theorem where the section is smooth and
disjoint from all markings: no bubble is needed, and the curve is left unchanged. -/
theorem qstab2SectionExpansion_smooth
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (S : Over (Spec (.of ℂ)))
    (G : MarkedMapObject Y.structureMap S.hom n)
    (hGgenus : GenusZero G.of.obj.curve.toBase)
    (hGstab : PrestableMap.IsStableMap G.of.obj)
    (δ : S.left ⟶ G.of.obj.curve.total)
    (hδbase : δ ≫ G.of.obj.curve.toBase = 𝟙 S.left)
    (hδ_smooth : Set.range δ ⊆ (G.of.obj.curve.toBase.smoothLocus : Set _))
    (hδ_disj : ∀ i : Fin n,
      Disjoint (Set.range δ) (Set.range (G.of.obj.curve.marking i))) :
    ∃ (F : MarkedMapObject Y.structureMap S.hom (n + 1))
      (p : F.of.obj.curve.total ⟶ G.of.obj.curve.total)
      (hbase : p ≫ G.of.obj.curve.toBase = F.of.obj.curve.toBase),
      (p ≫ G.of.obj.map = F.of.obj.map) ∧
      (∀ i : Fin n,
        F.of.obj.curve.marking i.succ ≫ p = G.of.obj.curve.marking i) ∧
      (δ = F.of.obj.curve.marking 0 ≫ p) ∧
      IsForgottenMarkFiberContraction F.of.obj G.of.obj 0 p hbase ∧
      extraMarkFiberDescription (Nat.succ_pos n) F.of.obj G.of.obj
        (Iso.refl _) p hbase δ hδbase := by
  -- The source curve with the extra first marking at `δ`.
  let Fcurve : PointedPrestableFamily S.left (n + 1) :=
    { total := G.of.obj.curve.total
      toBase := G.of.obj.curve.toBase
      prestableFamily := G.of.obj.curve.prestableFamily
      marking := Fin.cons δ G.of.obj.curve.marking
      marking_comp_toBase := by
        intro i
        induction i using Fin.cases with
        | zero => simpa [Fin.cons_zero] using hδbase
        | succ j => simp [Fin.cons_succ]
      pairwise_disjoint_range := by
        intro i j hij
        induction i using Fin.cases with
        | zero =>
          induction j using Fin.cases with
          | zero => exact (hij rfl).elim
          | succ j' => simpa [Fin.cons_zero, Fin.cons_succ] using hδ_disj j'
        | succ i' =>
          induction j using Fin.cases with
          | zero => simpa [Fin.cons_zero, Fin.cons_succ] using (hδ_disj i').symm
          | succ j' =>
            have hne : i' ≠ j' := by
              intro hEq
              apply hij
              rw [hEq]
            simpa [Fin.cons_succ] using G.of.obj.curve.pairwise_disjoint_range hne
      range_marking_subset_smoothLocus := by
        intro i
        induction i using Fin.cases with
        | zero => simpa [Fin.cons_zero] using hδ_smooth
        | succ j => simpa [Fin.cons_succ] using G.of.obj.curve.range_marking_subset_smoothLocus j }
  let Fpm : PrestableMap (pullback.snd Y.structureMap S.hom) (n + 1) :=
    { curve := Fcurve
      map := G.of.obj.map
      w := G.of.obj.w }
  have hgen : GenusZero Fpm.curve.toBase := hGgenus
  let F : MarkedMapObject Y.structureMap S.hom (n + 1) := ⟨⟨Fpm, hgen⟩⟩
  let p : F.of.obj.curve.total ⟶ G.of.obj.curve.total := 𝟙 G.of.obj.curve.total
  have hbase : p ≫ G.of.obj.curve.toBase = F.of.obj.curve.toBase := rfl
  have hmap : p ≫ G.of.obj.map = F.of.obj.map := rfl
  have hmarks : ∀ i : Fin n,
      F.of.obj.curve.marking i.succ ≫ p = G.of.obj.curve.marking i := by
    intro i
    change (Fin.cons δ G.of.obj.curve.marking :
      Fin (n + 1) → (S.left ⟶ G.of.obj.curve.total)) i.succ ≫
        𝟙 G.of.obj.curve.total = G.of.obj.curve.marking i
    rw [Category.comp_id, Fin.cons_succ]
  have hsec : δ = F.of.obj.curve.marking 0 ≫ p := by
    change δ = (Fin.cons δ G.of.obj.curve.marking :
      Fin (n + 1) → (S.left ⟶ G.of.obj.curve.total)) 0 ≫
        𝟙 G.of.obj.curve.total
    rw [Category.comp_id, Fin.cons_zero]
  -- At every geometric fibre the section point is smooth and avoids the old markings.
  have hfiber_points : ∀ (K : Type) [Field K] [IsAlgClosed K]
      (t : Spec (.of K) ⟶ S.left),
      let δt : Spec (.of K) ⟶ Limits.pullback G.of.obj.curve.toBase t :=
        pullback.lift (t ≫ δ) (𝟙 _)
          (by rw [Category.assoc, hδbase, Category.comp_id, Category.id_comp])
      δt (IsLocalRing.closedPoint K) ∈
        (G.of.obj.pullback t).curve.toBase.smoothLocus ∧
      ∀ i : Fin n,
        (G.of.obj.pullback t).curve.marking i (IsLocalRing.closedPoint K) ≠
          δt (IsLocalRing.closedPoint K) := by
    intro K _ _ t
    let k : ↥(Spec (.of K)) := IsLocalRing.closedPoint K
    let δt : Spec (.of K) ⟶ Limits.pullback G.of.obj.curve.toBase t :=
      pullback.lift (t ≫ δ) (𝟙 _)
        (by rw [Category.assoc, hδbase, Category.comp_id, Category.id_comp])
    change δt k ∈ (G.of.obj.pullback t).curve.toBase.smoothLocus ∧
      ∀ i : Fin n, (G.of.obj.pullback t).curve.marking i k ≠ δt k
    constructor
    · have hle :=
        Scheme.Hom.preimage_smoothLocus_le_smoothLocus_pullback_snd G.of.obj.curve.toBase t
      apply hle
      have hfst : pullback.fst G.of.obj.curve.toBase t (δt k) =
          δ (t k) := by
        dsimp only [δt]
        rw [← Scheme.Hom.comp_apply, Limits.pullback.lift_fst, Scheme.Hom.comp_apply]
      show pullback.fst G.of.obj.curve.toBase t (δt k) ∈
        G.of.obj.curve.toBase.smoothLocus
      rw [hfst]
      exact hδ_smooth ⟨t k, rfl⟩
    · intro i hEq
      have hfst := congrArg (fun z => pullback.fst G.of.obj.curve.toBase t z) hEq
      have hL : pullback.fst G.of.obj.curve.toBase t
          ((G.of.obj.pullback t).curve.marking i k) =
            G.of.obj.curve.marking i (t k) := by
        change ((G.of.obj.curve.pullback t).marking i ≫
          pullback.fst G.of.obj.curve.toBase t) k =
            (t ≫ G.of.obj.curve.marking i) k
        rw [PointedPrestableFamily.pullback_marking_fst]
      have hR : pullback.fst G.of.obj.curve.toBase t (δt k) =
          δ (t k) := by
        dsimp only [δt]
        rw [← Scheme.Hom.comp_apply, Limits.pullback.lift_fst, Scheme.Hom.comp_apply]
      rw [hL, hR] at hfst
      exact Set.disjoint_left.mp (hδ_disj i)
        ⟨t k, hfst.symm⟩ ⟨t k, rfl⟩
  have hFiber : IsForgottenMarkFiberContraction F.of.obj G.of.obj 0 p hbase := by
    rw [isForgottenMarkFiberContraction_iff]
    intro K _ _ t
    dsimp only
    let Ft := F.of.obj.pullback t
    let Gt := G.of.obj.pullback t
    let rt : Ft.curve.total ⟶ Gt.curve.total :=
      pullback.map F.of.obj.curve.toBase t G.of.obj.curve.toBase t p (𝟙 _) (𝟙 _)
        (by simpa using hbase.symm) (by simp)
    have hrt : rt = 𝟙 Ft.curve.total := by
      dsimp only [rt, p]
      exact CategoryTheory.Limits.pullback.map_id
    have hIso : IsIso rt := by
      rw [hrt]
      exact CategoryTheory.IsIso.id _
    have hnoexc : ¬ ∃ (E : Set Ft.curve.total) (hE : Ft.IsContractedComponent E),
        {Ft.curve.marking 0 (IsLocalRing.closedPoint K)} ⊆ E ∧
        specialPointCount Ft.curve hE.mem_irreducibleComponents.1.genericPoint = 3 := by
      rintro ⟨E, hE, hm, hc⟩
      let k : ↥(Spec (.of K)) := IsLocalRing.closedPoint K
      let EG : Set Gt.curve.total := E
      let η := hE.mem_irreducibleComponents.1.genericPoint
      have hEG : Gt.IsContractedComponent EG := by
        refine (PrestableMap.isContractedComponent_iff Gt).2
          ⟨hE.mem_irreducibleComponents, ?_⟩
        have hmap_eq : Gt.map = Ft.map := rfl
        rw [hmap_eq]
        exact hE.subsingleton_image
      have hlow :=
        contractedComponent_fibre_specialPoint_ncard_ge_three G.of.obj hGgenus hGstab K t hEG
      let δt : Spec (.of K) ⟶ Limits.pullback G.of.obj.curve.toBase t :=
        pullback.lift (t ≫ δ) (𝟙 _)
          (by rw [Category.assoc, hδbase, Category.comp_id, Category.id_comp])
      obtain ⟨hδt_smooth, hδt_unmarked⟩ := hfiber_points K t
      have hFt_mark0 : Ft.curve.marking 0 = δt := by
        change (Fcurve.pullback t).marking 0 = δt
        apply pullback.hom_ext
        · change ((Fcurve.pullback t).marking 0 ≫
              pullback.fst G.of.obj.curve.toBase t) =
            δt ≫ pullback.fst G.of.obj.curve.toBase t
          rw [PointedPrestableFamily.pullback_marking_fst]
          dsimp only [δt]
          rw [Limits.pullback.lift_fst]
          have h0 : Fcurve.marking 0 = δ := by
            dsimp only [Fcurve]
            rw [Fin.cons_zero]
          rw [h0]
        · change ((Fcurve.pullback t).marking 0 ≫
              pullback.snd G.of.obj.curve.toBase t) =
            δt ≫ pullback.snd G.of.obj.curve.toBase t
          rw [PointedPrestableFamily.pullback_marking_snd]
          dsimp only [δt]
          rw [Limits.pullback.lift_snd]
      have hFt_marksucc : ∀ i : Fin n,
          Ft.curve.marking i.succ = Gt.curve.marking i := by
        intro i
        change (Fcurve.pullback t).marking i.succ =
          (G.of.obj.curve.pullback t).marking i
        apply pullback.hom_ext
        · change ((Fcurve.pullback t).marking i.succ ≫
              pullback.fst G.of.obj.curve.toBase t) =
            (G.of.obj.curve.pullback t).marking i ≫
              pullback.fst G.of.obj.curve.toBase t
          rw [PointedPrestableFamily.pullback_marking_fst,
            PointedPrestableFamily.pullback_marking_fst]
          have hs : Fcurve.marking i.succ = G.of.obj.curve.marking i := by
            dsimp only [Fcurve]
            rw [Fin.cons_succ]
          rw [hs]
        · change ((Fcurve.pullback t).marking i.succ ≫
              pullback.snd G.of.obj.curve.toBase t) =
            (G.of.obj.curve.pullback t).marking i ≫
              pullback.snd G.of.obj.curve.toBase t
          rw [PointedPrestableFamily.pullback_marking_snd,
            PointedPrestableFamily.pullback_marking_snd]
      have hX : Subsingleton (Scheme.Modules.Cohomology
          (SheafOfModules.unit Gt.curve.total.ringCatSheaf) 1) := hGgenus K t
      have hNoeth : AlgebraicGeometry.IsNoetherian Gt.curve.total :=
        Stacks.AlgebraicGeometry.isNoetherian_of_isProper K Gt.curve.toBase
      have hE_G : EG ∈ irreducibleComponents Gt.curve.total :=
        hEG.mem_irreducibleComponents
      have hcount_eq : specialPointCount Gt.curve η =
          {x : Gt.curve.total | x ∈ EG ∧
            (x ∉ Gt.curve.toBase.smoothLocus ∨
              ∃ i : Fin n, x ∈ Set.range (Gt.curve.marking i))}.ncard := by
        have hNoethFt : AlgebraicGeometry.IsNoetherian Ft.curve.total := hNoeth
        letI : AlgebraicGeometry.IsNoetherian Ft.curve.total := hNoethFt
        have hXFt : Subsingleton (Scheme.Modules.Cohomology
            (SheafOfModules.unit Ft.curve.total.ringCatSheaf) 1) := hX
        obtain ⟨hinj, hrange⟩ :=
          component_fromNormalization_injective_range K Ft.curve.toBase hXFt
            hE.mem_irreducibleComponents
        unfold specialPointCount
        dsimp only
        dsimp only [η, EG]
        have hinjG : Function.Injective
            (Gt.curve.total.fromSpecResidueField
              hE.mem_irreducibleComponents.1.genericPoint).fromNormalization := hinj
        have hrangeG : Set.range
            (Gt.curve.total.fromSpecResidueField
              hE.mem_irreducibleComponents.1.genericPoint).fromNormalization = E := hrange
        have hT : {x : Gt.curve.total | x ∈ E ∧
            (x ∉ Gt.curve.toBase.smoothLocus ∨
              ∃ i : Fin n, x ∈ Set.range (Gt.curve.marking i))} =
            (Gt.curve.total.fromSpecResidueField
                hE.mem_irreducibleComponents.1.genericPoint).fromNormalization ''
              {x : (Gt.curve.total.fromSpecResidueField
                  hE.mem_irreducibleComponents.1.genericPoint).normalization |
                (Gt.curve.total.fromSpecResidueField
                    hE.mem_irreducibleComponents.1.genericPoint).fromNormalization x ∉
                  Gt.curve.toBase.smoothLocus ∨
                ∃ i : Fin n,
                  (Gt.curve.total.fromSpecResidueField
                      hE.mem_irreducibleComponents.1.genericPoint).fromNormalization x ∈
                    Set.range (Gt.curve.marking i)} := by
          ext y
          constructor
          · rintro ⟨hyE, hy⟩
            rw [← hrangeG] at hyE
            obtain ⟨x, rfl⟩ := hyE
            exact ⟨x, hy, rfl⟩
          · rintro ⟨x, hx, rfl⟩
            refine ⟨?_, hx⟩
            exact (le_of_eq hrangeG) ⟨x, rfl⟩
        exact ((congrArg Set.ncard hT).trans
          (Set.ncard_image_of_injective _ hinjG)).symm
      have hlow_gt : 3 ≤ specialPointCount Gt.curve η := by
        rwa [hcount_eq]
      have hinc : specialPointCount Ft.curve η = specialPointCount Gt.curve η + 1 := by
        let f := Gt.curve.total.fromSpecResidueField η
        let ν := f.fromNormalization
        have hX' : Subsingleton (Scheme.Modules.Cohomology
            (SheafOfModules.unit Ft.curve.total.ringCatSheaf) 1) := hX
        have hNoeth' : AlgebraicGeometry.IsNoetherian Ft.curve.total := hNoeth
        obtain ⟨hinj, hrange⟩ :=
          component_fromNormalization_injective_range K Ft.curve.toBase hX'
            hE.mem_irreducibleComponents
        have hδt_mem : δt k ∈ E := by
          rw [← hFt_mark0]
          exact hm rfl
        have hx0ex : ∃ x : f.normalization, ν x = δt k := by
          have hmem : δt k ∈ Set.range ν := by
            rw [show Set.range ν = E from hrange]
            exact hδt_mem
          exact hmem
        obtain ⟨x0, hx0⟩ := hx0ex
        have hx0_not_old : ¬ (ν x0 ∉ Gt.curve.toBase.smoothLocus ∨
            ∃ i : Fin n, ν x0 ∈ Set.range (Gt.curve.marking i)) := by
          rw [hx0]
          intro hbad
          rcases hbad with hns | ⟨i, hi⟩
          · exact hns hδt_smooth
          · obtain ⟨s, hs⟩ := hi
            have hsk : s = k := Subsingleton.elim _ _
            rw [hsk] at hs
            exact hδt_unmarked i hs
        have hset : {x : f.normalization | ν x ∉ Ft.curve.toBase.smoothLocus ∨
              ∃ i : Fin (n + 1), ν x ∈ Set.range (Ft.curve.marking i)} =
            insert x0 {x : f.normalization | ν x ∉ Gt.curve.toBase.smoothLocus ∨
              ∃ i : Fin n, ν x ∈ Set.range (Gt.curve.marking i)} := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
          constructor
          · intro hx
            rcases hx with hbad | ⟨i, hi⟩
            · exact Or.inr (Or.inl hbad)
            · revert hi
              induction i using Fin.cases with
              | zero =>
                intro hi
                rw [hFt_mark0] at hi
                obtain ⟨s, hs⟩ := hi
                have hsk : s = k := Subsingleton.elim _ _
                rw [hsk] at hs
                exact Or.inl (hinj (hs.symm.trans hx0.symm))
              | succ i' =>
                intro hi
                rw [hFt_marksucc i'] at hi
                exact Or.inr (Or.inr ⟨i', hi⟩)
          · intro hx
            rcases hx with rfl | hx
            · right
              refine ⟨0, ?_⟩
              rw [hx0, ← hFt_mark0]
              exact ⟨k, rfl⟩
            · rcases hx with hbad | ⟨i, hi⟩
              · left
                exact hbad
              · right
                refine ⟨i.succ, ?_⟩
                rw [hFt_marksucc i]
                exact hi
        have hFt_new : specialPointCount Ft.curve η =
            {x : f.normalization | ν x ∉ Ft.curve.toBase.smoothLocus ∨
              ∃ i : Fin (n + 1), ν x ∈ Set.range (Ft.curve.marking i)}.ncard := by
          rfl
        have hGt_old : specialPointCount Gt.curve η =
            {x : f.normalization | ν x ∉ Gt.curve.toBase.smoothLocus ∨
              ∃ i : Fin n, ν x ∈ Set.range (Gt.curve.marking i)}.ncard := by
          rfl
        have hfin : {x : f.normalization | ν x ∉ Gt.curve.toBase.smoothLocus ∨
            ∃ i : Fin n, ν x ∈ Set.range (Gt.curve.marking i)}.Finite := by
          apply Set.finite_of_ncard_pos
          rw [← hGt_old]
          exact lt_of_lt_of_le (by norm_num) hlow_gt
        rw [hFt_new, hGt_old, hset]
        exact Set.ncard_insert_of_notMem hx0_not_old hfin
      have hη_def : η = hE.mem_irreducibleComponents.1.genericPoint := rfl
      have hc_eta : specialPointCount Ft.curve η = 3 := by
        rw [hη_def]
        exact hc
      omega
    refine ⟨Or.inl hIso, ?_, ?_⟩
    · constructor
      · intro hExc
        exact absurd hExc hnoexc
      · intro hNotIso
        exact absurd hIso hNotIso
    · intro E hE hm hc
      exact absurd ⟨E, hE, hm, hc⟩ hnoexc
  have hExtra : extraMarkFiberDescription (Nat.succ_pos n) F.of.obj G.of.obj
      (Iso.refl _) p hbase δ hδbase := by
    rw [extraMarkFiberDescription_iff (Nat.succ_pos n) F.of.obj G.of.obj
      (Iso.refl _) p hbase δ hδbase]
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · simpa [p] using hmap
    · have hidx0 : (Fin.cast (by omega) (0 : Fin (n + 1 - 1 + 1)) : Fin (n + 1)) = 0 := by
        apply Fin.ext
        simp
      rw [hidx0]
      exact hsec.symm
    · intro i
      have hi : (Fin.cast (by omega) i.succ : Fin (n + 1)) = i.succ := by
        apply Fin.ext
        simp
      rw [hi]
      exact hmarks i
    · intro K _ _ t
      dsimp only
      let k : ↥(Spec (.of K)) := IsLocalRing.closedPoint K
      let δt : Spec (.of K) ⟶ Limits.pullback G.of.obj.curve.toBase t :=
        pullback.lift (t ≫ δ) (𝟙 _)
          (by rw [Category.assoc, hδbase, Category.comp_id, Category.id_comp])
      obtain ⟨hδt_smooth, hδt_unmarked⟩ := hfiber_points K t
      have hRtIso : IsIso (pullback.map (F.of.obj).curve.toBase t
          G.of.obj.curve.toBase t p (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, hbase]) (by simp)) := by
        have hEq : pullback.map (F.of.obj).curve.toBase t
            G.of.obj.curve.toBase t p (𝟙 _) (𝟙 _)
            (by rw [Category.comp_id, hbase]) (by simp) = 𝟙 _ := by
          dsimp only [p]
          exact CategoryTheory.Limits.pullback.map_id
        rw [hEq]
        exact CategoryTheory.IsIso.id _
      refine { isIso_of_smooth_unmarked := ?_, exceptional := ?_ }
      · refine fun _ => hRtIso
      · refine fun hcase => ?_
        exfalso
        rcases hcase with hbad | ⟨i, hi⟩
        · exact hbad hδt_smooth
        · exact hδt_unmarked i hi
  exact ⟨F, p, hbase, hmap, hmarks, hsec, hFiber, hExtra⟩

end HodgeAtoms.Stack
