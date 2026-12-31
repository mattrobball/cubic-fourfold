module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_clutch_map.api
public import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_component_split
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_clutch_retraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_clutch_diagram.api

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack
local notation "Pt" => Spec (CommRingCat.of ℂ)

/-- Additivity of the intrinsic integral degree on the binary section pushout. -/
@[blueprint "HodgeAtoms.seidelClutchDegree"]
theorem seidelClutchDegree (Y : Over Pt) {m n : ℕ}
    (F : MarkedMapObject Y.hom (𝟙 Pt) (m+1))
    (G : MarkedMapObject Y.hom (𝟙 Pt) (n+1))
    (h : F.of.obj.ev (Fin.last m) = G.of.obj.ev (Fin.last n)) :
    markedMapFibreDegree Y.left Y.hom (m+n)
      ⟨⟨prestableMapGluing F.of.obj G.of.obj h,
        (seidelClutchMap _ _ F.of.property G.of.property h).1⟩⟩ =
      markedMapFibreDegree Y.left Y.hom (m+1) F +
      markedMapFibreDegree Y.left Y.hom (n+1) G := by
  let H := prestableMapGluing F.of.obj G.of.obj h
  let hz : GenusZero H.curve.toBase :=
    (seidelClutchMap _ _ F.of.property G.of.property h).1
  obtain ⟨a, b, hp, ha, hb, ham, hbm⟩ := seidelClutchDiagram F.of.obj G.of.obj h
  obtain ⟨hia, hib, _, hc⟩ := pushoutBasic_A4 (S := Pt) hp
  obtain ⟨u, hu, hau, hbu, hdu⟩ :=
    seidelClutchRetractedDegree Y F G.of.obj.curve H.curve hz a b ha hb hp
  obtain ⟨v, hv, hbv, hav, hdv⟩ :=
    seidelClutchRetractedDegree Y G F.of.obj.curve H.curve hz b a hb ha hp.flip
  let π := Limits.pullback.fst Y.hom (𝟙 Pt)
  refine (seidelComponentSplit Y H.curve hz a b hc H.map u v H.w hu hv
    (F.of.obj.ev (Fin.last m) ≫ π) ?_ ?_ ?_ ?_).trans (congrArg₂ (· + ·) hdu hdv)
  · exact (Category.assoc a H.map π).symm.trans
      ((congrArg (· ≫ π) (ham.trans hau.symm)).trans (Category.assoc a u π))
  · exact (Category.assoc b H.map π).symm.trans
      ((congrArg (· ≫ π) (hbm.trans hbv.symm)).trans (Category.assoc b v π))
  · rw [← Category.assoc, hbu, hb, Category.assoc]
  · rw [← Category.assoc, hav, ha, Category.assoc, h]

end HodgeAtoms
