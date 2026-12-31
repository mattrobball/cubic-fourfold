module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.family_degree
import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree_eq_of_iso
import HodgeAtoms.Nodes.«def».stable_map_marking_relabeling.degree_invariant
public section
open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)

/-- Equality of integral degrees of the central projections follows from
one common geometric fibre, even when its markings must be permuted. -/
theorem bigJFixed_projected_degree (F : SmoothProjectiveComplexVariety)
    {U V : Over S} {n : ℕ} (A : MarkedMapObject F.over.hom U.hom n)
    (B : MarkedMapObject F.over.hom V.hom n)
    {α β : IntegralSingularHomology 2 (ComplexPoint F.over)}
    (ha : markedMapDescendedDegreeOpen F.structureMap n U A α = ⊤)
    (hb : markedMapDescendedDegreeOpen F.structureMap n V B β = ⊤)
    (v : Over.mk (𝟙 S) ⟶ U) (w : Over.mk (𝟙 S) ⟶ V)
    (ρ : Equiv.Perm (Fin n)) :
    let B' : MarkedMapObject F.over.hom V.hom n :=
      ⟨⟨B.of.obj.reindex ρ.toEmbedding,B.of.property⟩⟩
    Nonempty ((markedMapPull F.over.hom n v).obj A ⟶ (markedMapPull F.over.hom n w).obj B') →
    α = β := by
  intro B' h
  obtain ⟨p⟩ := h
  have he := markedMapFibreDegree_eq_of_iso F.scheme F.structureMap n (asIso p)
  have hb' := markedMapDescendedDegreeOpen_reindex_perm_eq_top F.structureMap n V B ρ β hb
  exact (oneNode_fibreDegree_of_descendedDegreeOpen_top F A α ha v).symm.trans
    (he.trans (oneNode_fibreDegree_of_descendedDegreeOpen_top F B' β hb' w))
end HodgeAtoms
