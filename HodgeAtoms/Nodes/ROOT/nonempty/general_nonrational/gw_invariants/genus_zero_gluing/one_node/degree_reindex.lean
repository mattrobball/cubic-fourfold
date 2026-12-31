module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.descended_degree_open
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.homdeg_base_loci_partition
import HodgeAtoms.Nodes.«def».stable_map_marking_relabeling.finite_type_degree_locus_reindex_fiber_degree
import HodgeAtoms.Nodes.«def».stable_map_marking_relabeling.finite_type_degree_locus_reindex_fiber_to_open

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack

/-- Forgetting markings can only enlarge a degree locus. -/
theorem oneNode_degree_reindex_le {Y : Scheme.{0}} (sY : Y ⟶ Spec (.of ℂ)) {m n : ℕ}
    (S : Over (Spec (.of ℂ)))
    (ξ : (markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op S)))
    (e : Fin m ↪ Fin n)
    (γ : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (Over.mk sY))) :
    markedMapDescendedDegreeOpen sY n S ξ γ ≤
      markedMapDescendedDegreeOpen sY m S ⟨⟨ξ.of.obj.reindex e, ξ.of.property⟩⟩ γ := by
  let reindexObj : ∀ {T : Over (Spec (.of ℂ))},
      MarkedMapObject sY T.hom n → MarkedMapObject sY T.hom m :=
    fun η => ⟨⟨η.of.obj.reindex e, η.of.property⟩⟩
  let reindexIso : ∀ {T : Over (Spec (.of ℂ))} {η₁ η₂ : MarkedMapObject sY T.hom n},
      (η₁ ≅ η₂) → (reindexObj η₁ ≅ reindexObj η₂) :=
    fun t => Core.isoMk (ObjectProperty.isoMk _
      ((PrestableMap.reindexFunctor e).mapIso ((ObjectProperty.ι _).mapIso t.hom.iso)))
  refine iSup₂_le fun U hU => iSup_le fun a => ?_
  let U₀ := Over.mk (U.ι ≫ S.hom)
  let i : U₀ ⟶ S := Over.homMk U.ι rfl
  let a' : FiniteTypeModelData sY m U₀
      (((markedMapSlicePseudofunctor sY m).map i.op.toLoc).toFunctor.obj (reindexObj ξ)) :=
    { T := a.T
      finiteType := a.finiteType
      eta := reindexObj a.eta
      phi := a.phi
      theta := reindexIso a.theta }
  have hopen :
      letI := a.finiteType.1
      finiteTypeHomologicalDegreeOpen Y sY m a.T (reindexObj a.eta) γ =
        finiteTypeHomologicalDegreeOpen Y sY n a.T a.eta γ := by
    let := a.finiteType.1
    exact finiteTypeHomologicalDegreeOpen_eq_of_fiberDegree_eq sY m a.T (reindexObj a.eta) a.eta
      (fun s => markedMapFibreDegree_reindex_fiber sY n a.T a.eta e s) γ
  refine le_trans ?_ (le_iSup₂_of_le U hU (le_iSup_of_le a' le_rfl))
  simp only [a', hopen]
  exact le_rfl

/-- The degree loci of a family of genus-zero maps do not depend on its markings. -/
theorem oneNode_degree_reindex (Y : SmoothProjectiveComplexVariety) {m n : ℕ}
    (S : Over (Spec (.of ℂ)))
    (ξ : (markedMapSlicePseudofunctor Y.structureMap n).obj (LocallyDiscrete.mk (op S)))
    (e : Fin m ↪ Fin n)
    (γ : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    markedMapDescendedDegreeOpen Y.structureMap m S ⟨⟨ξ.of.obj.reindex e, ξ.of.property⟩⟩ γ =
      markedMapDescendedDegreeOpen Y.structureMap n S ξ γ := by
  refine le_antisymm (fun x hx => ?_) (oneNode_degree_reindex_le Y.structureMap S ξ e γ)
  have cover := (homdeg_base_loci_partition Y n S ξ).2.2
  have disj := (homdeg_base_loci_partition Y m S ⟨⟨ξ.of.obj.reindex e, ξ.of.property⟩⟩).2.1
  obtain ⟨δ, hδ⟩ := Set.mem_iUnion.mp (cover.symm ▸ Set.mem_univ x)
  by_cases h : δ = γ
  · exact h ▸ hδ
  · exact absurd hx (Set.disjoint_left.mp (disj h)
      (oneNode_degree_reindex_le Y.structureMap S ξ e δ hδ))

end HodgeAtoms
