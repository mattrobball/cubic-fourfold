module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.master_center_weight_family
import all HodgeAtoms.Nodes.«def».equivariant_normal_bundle.master_center_weight_family
import all HodgeAtoms.Nodes.«def».equivariant_normal_bundle.master_center_weights
import all HodgeAtoms.Nodes.change.e7b8d065cb8302c70ee6a828
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
import all HodgeAtoms.Nodes.«def».iritani.master_equivariant_target
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_weight_decomposition

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonObj
namespace HodgeAtoms

local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

variable
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧ ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

local notation "Z" => PSigma.fst (masterCenterNormalData X I r hr hcodim)
local notation "N" => PSigma.fst (PSigma.snd (PSigma.snd (PSigma.snd (PSigma.snd (PSigma.snd (PSigma.snd (masterCenterNormalData X I r hr hcodim)))))))
local notation "V" => masterCenterNormalWeightFamily X I r hr hcodim gKir

/-- Identify the actual center weight family with the two normal factors
from fixed-locus restriction. The chosen center comparison is the identity. -/
theorem masterCenterNormalWeightFamily_iso_normal_and_trivial :
    Nonempty ((V ⟨-1,by decide⟩).obj ≅ (N).obj.obj) ∧
    Nonempty ((V ⟨1,by decide⟩).obj ≅ (FiniteLocallyFreeSheaf.free (Z).scheme PUnit).obj) := by
  let W := masterEquivariantTarget X I
  let _ : ModObj (Grp.X Ttor) W.over := gKir.action
  let VZ (a : ({-1,1} : Finset ℤ)) : FiniteLocallyFreeSheaf (Z).scheme :=
    if a.1 = -1 then (N).obj else FiniteLocallyFreeSheaf.free (Z).scheme PUnit
  have h : IsNormalWeightDecomposition W Z (𝟙 (Z).over ≫ gKir.centerComponent)
      {-1,1} VZ :=
    (fixedLocusTwistedRestriction.2 X I r hr hcodim gKir).2.1.2.1
  have hi : (𝟙 (Z).over ≫ gKir.centerComponent : (Z).over ⟶ W.over) =
      gKir.centerComponent := Category.id_comp gKir.centerComponent
  rw [hi] at h
  unfold IsNormalWeightDecomposition at h
  obtain ⟨_,_,_,_,hiso⟩ := h
  have hV (a : ({-1,1} : Finset ℤ)) :
      Nonempty ((V a).obj ≅ (VZ a).obj) := by
    obtain ⟨e⟩ := hiso a
    have e' : (VZ a).obj ≅ (masterCenterNormalWeightBundle X I gKir a).obj := e
    rw [masterCenterNormalWeightFamily, FiniteLocallyFreeSheaf.pullback_obj_obj]
    exact ⟨(Scheme.Modules.pullbackId I.subscheme).app
      (masterCenterNormalWeightBundle X I gKir a).obj ≪≫ e'.symm⟩
  exact ⟨hV ⟨-1,by decide⟩,hV ⟨1,by decide⟩⟩

end HodgeAtoms
