module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Category
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_stable_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_faithful_rigidity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_basic_geometry_reindex
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.reindex_perm

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- Knudsen's stabilization at a section, with the new mark placed last: a stable genus-zero
marked curve with a section is the last-mark contraction of a stable genus-zero curve with one
more mark, whose last mark goes to the section. -/
theorem exists_stableCurve_expansion_lastMark {T : Scheme.{u}} {r : ℕ}
    (G : PointedPrestableFamily T r) (hG : GenusZero G.toBase)
    (hGs : (⟨G, G.toBase, Category.comp_id _⟩ : PrestableMap (𝟙 T) r).IsStableMap)
    (δ : T ⟶ G.total) (hδ : δ ≫ G.toBase = 𝟙 T) :
    ∃ (F : PointedPrestableFamily T (r + 1)) (c : F.total ⟶ G.total)
      (hc : c ≫ G.toBase = F.toBase),
      GenusZero F.toBase ∧
      (⟨F, F.toBase, Category.comp_id _⟩ : PrestableMap (𝟙 T) (r + 1)).IsStableMap ∧
      (∀ i : Fin r, F.marking i.castSucc ≫ c = G.marking i) ∧
      F.marking (Fin.last r) ≫ c = δ ∧
      IsForgottenMarkFiberContraction
        (⟨F, F.toBase, Category.comp_id _⟩ : PrestableMap (𝟙 T) (r + 1))
        (⟨G, G.toBase, Category.comp_id _⟩ : PrestableMap (𝟙 T) r) (Fin.last r) c hc := by
  obtain ⟨⟨D, m, w⟩, p, hp, hD, -, hmarks, h0, hcontr, hextra⟩ :=
    exists_sectionExpansion (𝟙 T) r ⟨G, G.toBase, Category.comp_id _⟩ hG δ hδ
  obtain rfl : m = D.toBase := by simpa using w
  have hDs := isStableMap_of_extraMarkFiberDescription (Nat.succ_pos r)
    (⟨D, D.toBase, w⟩ : PrestableMap (𝟙 T) (r + 1))
    (⟨G, G.toBase, Category.comp_id _⟩ : PrestableMap (𝟙 T) r) hD hG hGs p hp δ hδ hextra
  have hlast : finRotate (r + 1) (Fin.last r) = 0 := finRotate_last
  have hcast (i : Fin r) : finRotate (r + 1) i.castSucc = i.succ := by
    rw [finRotate_apply, Fin.coeSucc_eq_succ]
  refine ⟨D.reindex (finRotate (r + 1)).toEmbedding, p, hp, hD,
    isStableMap_reindex_perm _ (finRotate (r + 1)) hDs, fun i => ?_, ?_, ?_⟩
  · change D.marking (finRotate (r + 1) i.castSucc) ≫ p = G.marking i
    rw [hcast]
    exact hmarks i
  · change D.marking (finRotate (r + 1) (Fin.last r)) ≫ p = δ
    rw [hlast]
    exact h0.symm
  · refine (isForgottenMarkFiberContraction_reindex_perm
      (F := ⟨D, D.toBase, Category.comp_id _⟩) (finRotate (r + 1)) (Fin.last r)).mpr ?_
    rw [hlast]
    exact hcontr hGs

/-- Two stable genus-zero last-mark expansions of the same curve, with the same image of the last
mark, are isomorphic over that curve. -/
theorem exists_iso_of_stableCurve_expansion_lastMark {T : Scheme.{u}} {r : ℕ}
    (F F' : PointedPrestableFamily T (r + 1)) (G : PointedPrestableFamily T r)
    (c : F.total ⟶ G.total) (c' : F'.total ⟶ G.total)
    (hc : c ≫ G.toBase = F.toBase) (hc' : c' ≫ G.toBase = F'.toBase)
    (hF : GenusZero F.toBase) (hF' : GenusZero F'.toBase) (hG : GenusZero G.toBase)
    (hFs : (⟨F, F.toBase, Category.comp_id _⟩ : PrestableMap (𝟙 T) (r + 1)).IsStableMap)
    (hF's : (⟨F', F'.toBase, Category.comp_id _⟩ : PrestableMap (𝟙 T) (r + 1)).IsStableMap)
    (hfib : IsForgottenMarkFiberContraction
      (⟨F, F.toBase, Category.comp_id _⟩ : PrestableMap (𝟙 T) (r + 1))
      (⟨G, G.toBase, Category.comp_id _⟩ : PrestableMap (𝟙 T) r) (Fin.last r) c hc)
    (hfib' : IsForgottenMarkFiberContraction
      (⟨F', F'.toBase, Category.comp_id _⟩ : PrestableMap (𝟙 T) (r + 1))
      (⟨G, G.toBase, Category.comp_id _⟩ : PrestableMap (𝟙 T) r) (Fin.last r) c' hc')
    (hmarks : ∀ i : Fin r, F.marking i.castSucc ≫ c = G.marking i)
    (hmarks' : ∀ i : Fin r, F'.marking i.castSucc ≫ c' = G.marking i)
    (hlast : F.marking (Fin.last r) ≫ c = F'.marking (Fin.last r) ≫ c') :
    ∃ e : F ≅ F', e.hom.hom ≫ c' = c := by
  let σ : Equiv.Perm (Fin (r + 1)) := (finRotate (r + 1)).symm
  have h0 : σ 0 = Fin.last r := by
    rw [Equiv.symm_apply_eq]
    exact finRotate_last.symm
  have hs (i : Fin r) : σ i.succ = i.castSucc := by
    rw [Equiv.symm_apply_eq, finRotate_apply, Fin.coeSucc_eq_succ]
  have hfib₀ : IsForgottenMarkFiberContraction
      (⟨F.reindex σ.toEmbedding, F.toBase, Category.comp_id _⟩ : PrestableMap (𝟙 T) (r + 1))
      (⟨G, G.toBase, Category.comp_id _⟩ : PrestableMap (𝟙 T) r) 0 c hc :=
    (isForgottenMarkFiberContraction_reindex_perm
      (F := ⟨F, F.toBase, Category.comp_id _⟩) σ 0).mpr (by rw [h0]; exact hfib)
  have hfib₀' : IsForgottenMarkFiberContraction
      (⟨F'.reindex σ.toEmbedding, F'.toBase, Category.comp_id _⟩ : PrestableMap (𝟙 T) (r + 1))
      (⟨G, G.toBase, Category.comp_id _⟩ : PrestableMap (𝟙 T) r) 0 c' hc' :=
    (isForgottenMarkFiberContraction_reindex_perm
      (F := ⟨F', F'.toBase, Category.comp_id _⟩) σ 0).mpr (by rw [h0]; exact hfib')
  have hm₀ (i : Fin r) : (F.reindex σ.toEmbedding).marking i.succ ≫ c = G.marking i := by
    change F.marking (σ i.succ) ≫ c = G.marking i
    rw [hs]
    exact hmarks i
  have hm₀' (i : Fin r) : (F'.reindex σ.toEmbedding).marking i.succ ≫ c' = G.marking i := by
    change F'.marking (σ i.succ) ≫ c' = G.marking i
    rw [hs]
    exact hmarks' i
  have hδ : (F.marking (Fin.last r) ≫ c) ≫ G.toBase = 𝟙 T := by
    rw [Category.assoc, hc, F.marking_comp_toBase]
  have h₀ : (F.reindex σ.toEmbedding).marking 0 ≫ c = F.marking (Fin.last r) ≫ c := by
    change F.marking (σ 0) ≫ c = _
    rw [h0]
  have h₀' : (F'.reindex σ.toEmbedding).marking 0 ≫ c' = F.marking (Fin.last r) ≫ c := by
    change F'.marking (σ 0) ≫ c' = _
    rw [h0]
    exact hlast.symm
  obtain ⟨e, hec, heb, hem, -⟩ := qstab2ExpansionUniqueness (q := 𝟙 T) (n := r)
    (F := ⟨F.reindex σ.toEmbedding, F.toBase, Category.comp_id _⟩)
    (F' := ⟨F'.reindex σ.toEmbedding, F'.toBase, Category.comp_id _⟩)
    (G := ⟨G, G.toBase, Category.comp_id _⟩) hfib₀ hfib₀' hc hc' hm₀ hm₀'
    (F.marking (Fin.last r) ≫ c) hδ h₀ h₀' hF hF' hG
    (isStableMap_reindex_perm _ σ hFs) (isStableMap_reindex_perm _ σ hF's)
  let e' : F.total ≅ F'.total := e
  have hec' : e'.hom ≫ c' = c := hec
  have heb' : e'.hom ≫ F'.toBase = F.toBase := heb
  have hem' (j : Fin (r + 1)) : F.marking j ≫ e'.hom = F'.marking j := by
    have h := hem (σ.symm j)
    change F.marking (σ (σ.symm j)) ≫ e'.hom = F'.marking (σ (σ.symm j)) at h
    rwa [Equiv.apply_symm_apply] at h
  refine ⟨PointedPrestableFamily.isoMk e' heb' hem', ?_⟩
  rw [PointedPrestableFamily.isoMk_hom_hom]
  exact hec'

/-- A stable genus-zero curve has no nontrivial automorphism over its last-mark contraction. -/
theorem pointedIso_eq_refl_of_comp_lastMark_contraction {T : Scheme.{u}} {r : ℕ}
    (F : PointedPrestableFamily T (r + 1)) (G : PointedPrestableFamily T r)
    (c : F.total ⟶ G.total) (hc : c ≫ G.toBase = F.toBase)
    (hF : GenusZero F.toBase) (hG : GenusZero G.toBase)
    (hfib : IsForgottenMarkFiberContraction
      (⟨F, F.toBase, Category.comp_id _⟩ : PrestableMap (𝟙 T) (r + 1))
      (⟨G, G.toBase, Category.comp_id _⟩ : PrestableMap (𝟙 T) r) (Fin.last r) c hc)
    (e : F ≅ F) (he : e.hom.hom ≫ c = c) : e = Iso.refl F := by
  let σ : Equiv.Perm (Fin (r + 1)) := (finRotate (r + 1)).symm
  have h0 : σ 0 = Fin.last r := by
    rw [Equiv.symm_apply_eq]
    exact finRotate_last.symm
  have hfib₀ : IsForgottenMarkFiberContraction
      (⟨F.reindex σ.toEmbedding, F.toBase, Category.comp_id _⟩ : PrestableMap (𝟙 T) (r + 1))
      (⟨G, G.toBase, Category.comp_id _⟩ : PrestableMap (𝟙 T) r) 0 c hc :=
    (isForgottenMarkFiberContraction_reindex_perm
      (F := ⟨F, F.toBase, Category.comp_id _⟩) σ 0).mpr (by rw [h0]; exact hfib)
  let e₀ : F.total ≅ F.total :=
    ⟨e.hom.hom, e.inv.hom, congrArg (fun f => f.hom) e.hom_inv_id,
      congrArg (fun f => f.hom) e.inv_hom_id⟩
  have h := hom_eq_id_of_isForgottenMarkFiberContraction
    (F := ⟨F.reindex σ.toEmbedding, F.toBase, Category.comp_id _⟩)
    (G := ⟨G, G.toBase, Category.comp_id _⟩) hfib₀ hF hG e₀ he
    (fun j => e.hom.marking_comp_hom (σ j))
  exact Iso.ext (PointedPrestableFamily.hom_ext h)

end HodgeAtoms.Stack
