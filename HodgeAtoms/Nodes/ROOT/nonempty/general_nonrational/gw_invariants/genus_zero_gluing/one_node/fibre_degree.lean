module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree

import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree_eq_of_source_curve_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_clutch_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_clutch_diagram.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_stable_extension

public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack
local notation "Pt" => Spec (CommRingCat.of ℂ)

/-- The integral class of a complex marked map glued from two pieces along any one marking of
each is the sum of the classes of the pieces. The glued map may be any map whose source is a
pushout of the two sources. -/
theorem oneNode_fibreDegree (Y : Over Pt) {n₁ n₂ k : ℕ}
    (A : MarkedMapObject Y.hom (𝟙 Pt) n₁) (B : MarkedMapObject Y.hom (𝟙 Pt) n₂)
    (G : MarkedMapObject Y.hom (𝟙 Pt) k) (i₁ : Fin n₁) (i₂ : Fin n₂)
    (a : A.of.obj.curve.total ⟶ G.of.obj.curve.total)
    (b : B.of.obj.curve.total ⟶ G.of.obj.curve.total)
    (h : IsPushout (A.of.obj.curve.marking i₁) (B.of.obj.curve.marking i₂) a b)
    (ha : a ≫ G.of.obj.map = A.of.obj.map) (hb : b ≫ G.of.obj.map = B.of.obj.map) :
    markedMapFibreDegree Y.left Y.hom k G =
      markedMapFibreDegree Y.left Y.hom n₁ A + markedMapFibreDegree Y.left Y.hom n₂ B := by
  let e₁ : Fin (0+1) ↪ Fin n₁ := ⟨fun _ => i₁, fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _⟩
  let e₂ : Fin (0+1) ↪ Fin n₂ := ⟨fun _ => i₂, fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _⟩
  let A' : MarkedMapObject Y.hom (𝟙 Pt) (0+1) := ⟨⟨A.of.obj.reindex e₁, A.of.property⟩⟩
  let B' : MarkedMapObject Y.hom (𝟙 Pt) (0+1) := ⟨⟨B.of.obj.reindex e₂, B.of.property⟩⟩
  have he : A'.of.obj.ev (Fin.last 0) = B'.of.obj.ev (Fin.last 0) := by
    have key : A.of.obj.curve.marking i₁ ≫ A.of.obj.map =
        B.of.obj.curve.marking i₂ ≫ B.of.obj.map := by
      rw [← ha, ← hb, ← Category.assoc, ← Category.assoc, h.w]
    exact ((PrestableMap.marking_comp_map A'.of.obj (Fin.last 0)).symm.trans key).trans
      (PrestableMap.marking_comp_map B'.of.obj (Fin.last 0))
  obtain ⟨c, d, hp, _, _, hc, hd⟩ := seidelClutchDiagram A'.of.obj B'.of.obj he
  let E := hp.isoIsPushout _ _ h
  have hcE : c ≫ E.hom = a := hp.inl_isoIsPushout_hom _ _ h
  have hdE : d ≫ E.hom = b := hp.inr_isoIsPushout_hom _ _ h
  have hE : E.hom ≫ G.of.obj.map = (prestableMapGluing A'.of.obj B'.of.obj he).map := by
    apply hp.hom_ext
    · exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ G.of.obj.map) hcE).trans (ha.trans hc.symm))
    · exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ G.of.obj.map) hdE).trans (hb.trans hd.symm))
  have hbase : E.hom ≫ G.of.obj.curve.toBase =
      (prestableMapGluing A'.of.obj B'.of.obj he).curve.toBase := by
    rw [← PrestableMap.w, ← PrestableMap.w, ← Category.assoc, hE]
  refine (markedMapFibreDegree_eq_of_source_curve_iso Y.left Y.hom k (0+0)
    (η := G) (η' := ⟨⟨prestableMapGluing A'.of.obj B'.of.obj he, _⟩⟩)
    (Over.isoMk E hbase).symm ?_).trans
    ((seidelClutchDegree Y A' B' he).trans (congrArg₂ (· + ·)
      (seidelReindexDegree Y A e₁) (seidelReindexDegree Y B e₂)))
  rw [Iso.symm_hom, Iso.inv_comp_eq]
  apply Over.OverMorphism.ext
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.fst _ _) hE)).symm

end HodgeAtoms
