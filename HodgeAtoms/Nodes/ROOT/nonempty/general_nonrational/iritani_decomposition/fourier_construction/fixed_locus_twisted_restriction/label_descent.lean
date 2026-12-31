module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_opens
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.punctured_components

public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
open Stacks.AlgebraicGeometry (ConnectedAlongSection)
namespace HodgeAtoms

/-- Coverage of geometric components by points on lifted sections descends to coverage of the residue fibre. -/
theorem bigJFixed_label_descent {K : Type} [Field K] {D S T : Scheme.{0}}
    (f : D ⟶ S) (a : Spec (.of K) ⟶ S) (x : Fin 2 → (Spec (.of K) ⟶ D))
    (hx : ∀ i, x i ≫ f = a)
    (cover : ∀ z : ↥(pullback f a), ∃ i, z ∈ connectedComponent
        ((pullback.lift (x i) (𝟙 _) ((hx i).trans (Category.id_comp a).symm)) (IsLocalRing.closedPoint K)))
    (b : T ⟶ S) (y : Spec (.of K) ⟶ T) (hy : y ≫ b = a)
    (r : Fin 2 → (T ⟶ pullback f b)) (hr : ∀ i, r i ≫ pullback.snd f b = 𝟙 _)
    (e : ∀ i, y ≫ r i ≫ pullback.fst f b = x i) :
    let q := pullback.snd f b
    Function.Surjective (β := _root_.ConnectedComponents (q.fiber (y (IsLocalRing.closedPoint K)))) fun i =>
        ((ConnectedAlongSection.mk _ _ q (r i) (hr i)).sectionPoint (y (IsLocalRing.closedPoint K)) :
          _root_.ConnectedComponents (q.fiber (y (IsLocalRing.closedPoint K)))) := by
  have hmcond : pullback.fst f a ≫ f = (pullback.snd f a ≫ y) ≫ b := by
    rw [Category.assoc, hy]
    exact pullback.condition
  set m := pullback.lift (pullback.fst f a) (pullback.snd f a ≫ y) hmcond with hm_def
  have hm_fst : m ≫ pullback.fst f b = pullback.fst f a := by
    rw [hm_def]
    exact pullback.lift_fst _ _ _
  have hm_snd : m ≫ pullback.snd f b = pullback.snd f a ≫ y := by
    rw [hm_def]
    exact pullback.lift_snd _ _ _
  have houter : IsPullback (m ≫ pullback.fst f b) (pullback.snd f a) f (y ≫ b) := by
    rw [hm_fst, hy]
    exact IsPullback.of_hasPullback f a
  have hm : IsPullback m (pullback.snd f a) (pullback.snd f b) y :=
    IsPullback.of_right houter hm_snd (IsPullback.of_hasPullback f b)
  set pt : T := y (IsLocalRing.closedPoint K) with hpt_def
  intro _ c
  obtain ⟨w, hw⟩ := ConnectedComponents.surjective_coe c
  set wP : ↥(pullback f b) := (pullback.snd f b).fiberι pt w with hwP_def
  have hqw : pullback.snd f b wP = y (IsLocalRing.closedPoint K) := by
    have h1 : wP ∈ Set.range ((pullback.snd f b).fiberι pt) := ⟨w, rfl⟩
    rw [Scheme.Hom.range_fiberι] at h1
    exact h1.trans hpt_def
  obtain ⟨t, ht_fst, -⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := pullback.snd f b) (g := y) wP (IsLocalRing.closedPoint K) hqw
  set z : ↥(pullback f a) := hm.isoPullback.inv t with hz_def
  have hmz : m z = wP := by
    calc m z = (hm.isoPullback.inv ≫ m) t := (Scheme.Hom.comp_apply _ _ _).symm
      _ = pullback.fst (pullback.snd f b) y t := by rw [hm.isoPullback_inv_fst]
      _ = wP := ht_fst
  obtain ⟨i, hzcover⟩ := cover z
  set s' := pullback.lift (x i) (𝟙 _) ((hx i).trans (Category.id_comp a).symm) with hs'_def
  have hs'fac : s' ≫ pullback.snd f a = 𝟙 _ := by
    rw [hs'_def]
    exact pullback.lift_snd _ _ _
  have hs : s' ≫ m = y ≫ r i := by
    apply pullback.hom_ext
    · rw [Category.assoc, hm_fst, hs'_def, pullback.lift_fst, Category.assoc, e i]
    · rw [Category.assoc, hm_snd, ← Category.assoc, hs'_def, pullback.lift_snd,
        Category.id_comp, Category.assoc, hr i, Category.comp_id]
  have hlocus := ConnectedAlongSection.locus_eq_preimage_of_isPullback
    (ConnectedAlongSection.mk _ _ (pullback.snd f b) (r i) (hr i))
    (ConnectedAlongSection.mk _ _ (pullback.snd f a) s' hs'fac) m y hm hs
  have hpre : (pullback.snd f a) ⁻¹' {IsLocalRing.closedPoint K} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro p
    exact Set.mem_singleton_iff.mpr (Subsingleton.elim _ _)
  set e : ↥((pullback.snd f a).fiber (IsLocalRing.closedPoint K)) ≃ₜ ↥(pullback f a) :=
    ((pullback.snd f a).fiberHomeo (IsLocalRing.closedPoint K)).trans
      ((Homeomorph.setCongr hpre).trans (Homeomorph.Set.univ _)) with he_def
  have he_apply : ∀ u, e u = (pullback.snd f a).fiberι (IsLocalRing.closedPoint K) u := by
    intro u
    simp only [he_def, Homeomorph.trans_apply, Homeomorph.Set.univ_apply]
    rw [show ((Homeomorph.setCongr hpre)
        (((pullback.snd f a).fiberHomeo (IsLocalRing.closedPoint K)) u)).val =
        (((pullback.snd f a).fiberHomeo (IsLocalRing.closedPoint K)) u).val from rfl]
    exact Scheme.Hom.fiberHomeo_apply _ _ _
  set zfib := e.symm z with hzfib_def
  have hzfib_comp : zfib ∈ connectedComponent
      ((ConnectedAlongSection.mk _ _ (pullback.snd f a) s' hs'fac).sectionPoint
        (IsLocalRing.closedPoint K)) := by
    have himg := Topology.IsCoinducing.image_connectedComponent (f := e)
      e.isQuotientMap.isCoinducing (fun y => by
        have hfib : e ⁻¹' {y} = {e.symm y} := by
          ext u
          simp only [Set.mem_preimage, Set.mem_singleton_iff]
          exact e.eq_symm_apply.symm
        rw [hfib]
        exact isConnected_singleton)
      ((ConnectedAlongSection.mk _ _ (pullback.snd f a) s' hs'fac).sectionPoint
        (IsLocalRing.closedPoint K))
    have hsec : e ((ConnectedAlongSection.mk _ _ (pullback.snd f a) s' hs'fac).sectionPoint
        (IsLocalRing.closedPoint K)) = s' (IsLocalRing.closedPoint K) := by
      rw [he_apply]
      exact ConnectedAlongSection.fiberι_sectionPoint
        (ConnectedAlongSection.mk _ _ (pullback.snd f a) s' hs'fac)
        (IsLocalRing.closedPoint K)
    rw [hsec] at himg
    have hzmem : z ∈ e '' connectedComponent
        ((ConnectedAlongSection.mk _ _ (pullback.snd f a) s' hs'fac).sectionPoint
          (IsLocalRing.closedPoint K)) := by
      rw [himg]
      exact hzcover
    obtain ⟨u, hu, hzu⟩ := hzmem
    have huz : u = zfib := e.injective (by rw [hzu]; exact (e.apply_symm_apply z).symm)
    rw [huz] at hu
    exact hu
  have hfiberz : (pullback.snd f a).fiberι (IsLocalRing.closedPoint K) zfib = z := by
    rw [← he_apply zfib]
    exact e.apply_symm_apply z
  have hz_locus : z ∈ (ConnectedAlongSection.mk _ _ (pullback.snd f a) s' hs'fac).locus :=
    (ConnectedAlongSection.mem_locus
      (ConnectedAlongSection.mk _ _ (pullback.snd f a) s' hs'fac) z).mpr
      ⟨IsLocalRing.closedPoint K, zfib, hzfib_comp, hfiberz⟩
  have hwm : w ∈ (ConnectedAlongSection.mk _ _ (pullback.snd f b) (r i) (hr i)).fiberComponent pt := by
    have h1 : m z ∈ (ConnectedAlongSection.mk _ _ (pullback.snd f b) (r i) (hr i)).locus := by
      have h2 := hz_locus
      rw [hlocus] at h2
      exact h2
    rw [hmz, hwP_def] at h1
    rw [← ConnectedAlongSection.fiberι_preimage_locus
      (ConnectedAlongSection.mk _ _ (pullback.snd f b) (r i) (hr i)) pt]
    exact h1
  have hwm' : w ∈ connectedComponent
      ((ConnectedAlongSection.mk _ _ (pullback.snd f b) (r i) (hr i)).sectionPoint pt) := hwm
  refine ⟨i, ?_⟩
  rw [← hw]
  apply ConnectedComponents.coe_eq_coe.mpr
  exact connectedComponent_eq hwm'

end HodgeAtoms
