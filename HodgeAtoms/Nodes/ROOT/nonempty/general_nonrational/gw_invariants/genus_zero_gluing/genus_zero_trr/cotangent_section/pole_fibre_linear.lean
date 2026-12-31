module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.normal_pole
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.pole_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.mark_separation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.stack_family.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.pole_restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.pole_reverse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.split_curve.split
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_glue_prestable.pushout_basic
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_puncture
import StacksFrontier.AlgebraicGeometry.Pushout.SquareSections
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Basic

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack IsLocalRing
open CategoryTheory.Limits Opposite
set_option backward.isDefEq.respectTransparency false

/-- At a separating node both opposite pole functions have nonzero images modulo the square of the maximal ideal. -/
theorem crossPole_fibre_linear {s : ℕ} {K : Type} [Field K] [IsAlgClosed K]
    (P : PointedPrestableFamily (Spec (.of K)) (s+3)) (gen : GenusZero P.toBase)
    (one : ∀ x y : P.total, x ∉ P.toBase.smoothLocus → y ∉ P.toBase.smoothLocus → x = y)
    (F : NormalPole P 0 1 ⊤) (G : NormalPole P 1 0 ⊤)
    (h20 : (2 : Fin (s+3)) ≠ 0) (hz : F.at h20 = 0) :
    ∃ (x : P.total) (hx : x ∈ P.toBase ⁻¹ᵁ ⊤ ⊓ offMark P 0)
        (hy : x ∈ P.toBase ⁻¹ᵁ ⊤ ⊓ offMark P 1),
      (P.total.presheaf.germ _ x hx).hom F.h ∉ maximalIdeal (P.total.presheaf.stalk x) ^ 2 ∧
      (P.total.presheaf.germ _ x hy).hom G.h ∉ maximalIdeal (P.total.presheaf.stalk x) ^ 2 := by
  classical
  let S := Spec (.of K)
  let o : S := IsLocalRing.closedPoint K
  have hv : crossVanishing P := (crossVanishing_iff P h20).mpr fun t => ⟨⊤,trivial,F,hz⟩
  have hn : ∃ x, x ∉ P.toBase.smoothLocus := by
    by_contra! h
    obtain ⟨hc,hd⟩ := qrrPuncturedConnected P 0
    have hall := hc.closure
    rw [hd] at hall
    exact (crossVanishing_not_preconnected P gen hv o (E := Set.univ)
      (fun p _ => h p) hall (Set.mem_univ _)).1 (Set.mem_univ _)
  obtain ⟨x,hx⟩ := hn
  have off (i : Fin (s+3)) : x ∈ P.toBase ⁻¹ᵁ ⊤ ⊓ offMark P i :=
    ⟨trivial,(mem_offMark P i _).mpr fun h => hx (P.range_marking_subset_smoothLocus i h)⟩
  have side {C D : Scheme.{0}} (p : C ⟶ S) [PrestableFamily p]
      (w : S ⟶ C) (t : S ⟶ D) (l : C ⟶ P.total) (r : D ⟶ P.total)
      [IsClosedImmersion w] [IsClosedImmersion t] [IsClosedImmersion l] [IsClosedImmersion r]
      (hg : GenusZero p) (hw : w ≫ p = 𝟙 _) (hs : Set.range w ⊆ p.smoothLocus)
      (hl : l ≫ P.toBase = p) (hp : IsPushout w t l r) (he : ∀ z, (w ≫ l) z = x)
      {i j : Fin (s+3)} (H : NormalPole P i j ⊤)
      (a : S ⟶ C) (ha : a ≫ p = 𝟙 _) (hasm : Set.range a ⊆ p.smoothLocus)
      (ha' : a ≫ l = P.marking i) :
      (P.total.presheaf.germ _ x (off i)).hom H.h ∉ maximalIdeal (P.total.presheaf.stalk x) ^ 2 := by
    have ho : ∀ z, z ∉ Set.range w → z ∈ p.smoothLocus := by
      intro z hz
      let U : P.total.Opens := ⟨(Set.range r)ᶜ, (Scheme.Hom.isClosedEmbedding r).isClosed_range.isOpen_compl⟩
      have hu : r ⁻¹ᵁ U = ⊥ := by
        ext y
        exact ⟨fun h => h ⟨y, rfl⟩, fun h => h.elim⟩
      have : IsIso (l ∣_ U) :=
        Stacks.AlgebraicGeometry.isIso_morphismRestrict_of_isPushout_of_preimage_eq_bot hp U hu
      have hzU : l z ∈ U := fun h => hz ((Stack.range_of_isPushout hp z).mp h)
      have hsm : l z ∈ P.toBase.smoothLocus := by
        by_contra h
        exact hz ⟨o,l.isClosedEmbedding.injective ((he o).trans (one _ _ hx h))⟩
      let v : (l ⁻¹ᵁ U).toScheme := ⟨z,hzU⟩
      have eq : (l ⁻¹ᵁ U).ι ≫ p = ((l ∣_ U) ≫ U.ι) ≫ P.toBase := by
        rw [morphismRestrict_ι, Category.assoc, hl]
      change v ∈ (l ⁻¹ᵁ U).ι ⁻¹ᵁ p.smoothLocus
      rw [Scheme.Hom.preimage_smoothLocus_eq]
      simp only [eq, ← Scheme.Hom.preimage_smoothLocus_eq ((l ∣_ U) ≫ U.ι) P.toBase]
      change ((l ∣_ U) ≫ U.ι) v ∈ P.toBase.smoothLocus
      rw [morphismRestrict_ι]
      exact hsm
    have hInt : IsIntegral C := integral_of_single_node_side p w hw hs ho
    have dis : Disjoint (Set.range a) (Set.range w) := by
      rw [Set.disjoint_left]
      rintro _ ⟨z,rfl⟩ ⟨y,hy⟩
      apply hx
      apply P.range_marking_subset_smoothLocus i
      exact ⟨z,by rw [← ha', Scheme.Hom.comp_apply, ← hy]; exact he y⟩
    let Q : PointedPrestableFamily S 2 := ⟨C,p,![a,w],by intro k; fin_cases k; exact ha; exact hw,
      by intro k j h; fin_cases k <;> fin_cases j
         · exact (h rfl).elim
         · exact dis
         · exact dis.symm
         · exact (h rfl).elim,
      by intro k; fin_cases k; exact hasm; exact hs⟩
    have ex : l (w o) = x := he o
    have mem : ⊤ ≤ (Q.marking 1 ≫ l) ⁻¹ᵁ (P.toBase ⁻¹ᵁ ⊤ ⊓ offMark P i) := by
      intro z _
      change (w ≫ l) z ∈ P.toBase ⁻¹ᵁ ⊤ ⊓ offMark P i
      rw [he]
      exact off i
    let c := ((Q.marking 1 ≫ l).appLE _ _ mem).hom H.h
    intro bad
    have hc : c = 0 := by
      by_contra hc
      have unit : IsUnit c := by
        let E := Scheme.ΓSpecIso (.of K)
        have hu : E.hom.hom c ≠ 0 := fun h =>
          hc ((ConcreteCategory.bijective_of_isIso E.hom).1 (h.trans (map_zero _).symm))
        have h := (isUnit_iff_ne_zero.mpr (show (E.hom.hom c : K) ≠ 0 from hu)).map E.inv.hom
        exact (show E.inv.hom (E.hom.hom c) = c from ConcreteCategory.congr_hom E.hom_inv_id c) ▸ h
      have hb : o ∈ S.basicOpen c := by rw [Scheme.basicOpen_of_isUnit _ unit]; trivial
      dsimp only [c] at hb
      rw [Scheme.basicOpen_appLE] at hb
      have hm : x ∈ P.total.basicOpen H.h := ex ▸ (show l (w o) ∈ P.total.basicOpen H.h from hb.2)
      exact (mem_nonunits_iff.mp ((Ideal.pow_le_self (by decide : 2 ≠ 0)) bad))
        ((P.total.mem_basicOpen _ _ (off i)).mp hm)
    obtain ⟨H',le,eq⟩ := H.restrict_component (Q := Q) 0 1 l hl ha' mem hc
    have : IsIntegral Q.total := hInt
    have hgerm := NormalPole.h_germ_notMem_sq (P := Q) hg (by decide : (1 : Fin 2) ≠ 0) H' o
    apply hgerm
    rw [eq]
    let m := l.stalkMap (Q.marking 1 o)
    have hbad : (P.total.presheaf.germ _ (l (Q.marking 1 o))
        (le (le_preimage_offMark Q (by decide : (1 : Fin 2) ≠ 0) ⊤ (show o ∈ (⊤ : S.Opens) from trivial)))).hom H.h ∈
        maximalIdeal (P.total.presheaf.stalk (l (Q.marking 1 o))) ^ 2 := by
      have aux : ∀ y : P.total, y = x → ∀ hy : y ∈ P.toBase ⁻¹ᵁ ⊤ ⊓ offMark P i,
          (P.total.presheaf.germ _ y hy).hom H.h ∈ maximalIdeal (P.total.presheaf.stalk y) ^ 2 := by
        intro y ey hy
        subst y
        exact bad
      exact aux _ ex _
    have hm := Ideal.mem_map_of_mem m.hom hbad
    rw [Ideal.map_pow] at hm
    have hh := ConcreteCategory.congr_hom (l.appLE_germ _ _ le
      (le_preimage_offMark Q (by decide : (1 : Fin 2) ≠ 0) ⊤ (show o ∈ (⊤ : S.Opens) from trivial))) H.h
    exact Eq.mpr (congrArg (fun z => z ∈ maximalIdeal (C.presheaf.stalk (Q.marking 1 o)) ^ 2) hh) ((pow_le_pow_left' (map_maximalIdeal_le m.hom) 2) hm)
  have : PrestableFamily (P.total ↘ Spec (.of K)) := P.prestableFamily
  obtain ⟨C,D,p,q,_,_,w,t,l,r,hC,hD,hw,ht,hs,hs',hl,hr,hp,he,hσ⟩ :=
    Stack.exists_split_of_genusZero P.total gen x hx
  have := w.isClosedImmersion_of_comp_eq_id hw
  have := t.isClosedImmersion_of_comp_eq_id ht
  obtain ⟨_,_,_,_⟩ := Stack.pushoutBasic_A4 (S := S) hp
  have he' : ∀ z, (t ≫ r) z = x := by rw [← hp.w]; exact he
  have key {i j : Fin (s+3)} (H : NormalPole P i j ⊤) :
      (P.total.presheaf.germ _ x (off i)).hom H.h ∉ maximalIdeal (P.total.presheaf.stalk x) ^ 2 := by
    rcases hσ (P.marking i) (P.marking_comp_toBase i) (P.range_marking_subset_smoothLocus i) with
      ⟨a,ha,hsm,heq⟩ | ⟨a,ha,hsm,heq⟩
    · exact side p w t l r hC hw hs hl hp he H a ha hsm heq
    · exact side q t w r l hD ht hs' hr hp.flip he' H a ha hsm heq
  exact ⟨x,off 0,off 1,key F,key G⟩

end HodgeAtoms
