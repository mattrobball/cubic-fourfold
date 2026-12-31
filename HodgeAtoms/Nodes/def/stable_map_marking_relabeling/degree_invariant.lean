module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.descended_degree_open
import HodgeAtoms.Nodes.«def».stable_map_marking_relabeling.finite_type_degree_locus_reindex

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite
open HodgeAtoms.Stack

namespace HodgeAtoms

/-- Reindexing the markings of a genus-zero `n`-marked map by a permutation preserves the
condition that its descended degree-`γ` open is the whole base. -/
@[blueprint "def.stable_map_marking_relabeling.degree_invariant"]
theorem markedMapDescendedDegreeOpen_reindex_perm_eq_top
    {Y : Scheme.{0}} (sY : Y ⟶ Spec (.of ℂ)) (n : ℕ)
    (S : Over (Spec (.of ℂ)))
    (ξ : (markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op S)))
    (σ : Equiv.Perm (Fin n))
    (γ : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (Over.mk sY)))
    (hξ : markedMapDescendedDegreeOpen sY n S ξ γ = ⊤) :
    markedMapDescendedDegreeOpen sY n S
      ⟨⟨ξ.of.obj.reindex σ.toEmbedding, ξ.of.property⟩⟩ γ = ⊤ := by
  let reindexObj : ∀ {T : Over (Spec (.of ℂ))},
      MarkedMapObject sY T.hom n → MarkedMapObject sY T.hom n :=
    fun η => ⟨⟨η.of.obj.reindex σ.toEmbedding, η.of.property⟩⟩
  let reindexIso : ∀ {T : Over (Spec (.of ℂ))} {η₁ η₂ : MarkedMapObject sY T.hom n},
      (η₁ ≅ η₂) → (reindexObj η₁ ≅ reindexObj η₂) :=
    fun e =>
      Core.isoMk (ObjectProperty.isoMk _
        ((TauCeti.AlgebraicGeometry.PrestableMap.reindexFunctor σ.toEmbedding).mapIso
          ((ObjectProperty.ι _).mapIso e.hom.iso)))
  rw [eq_top_iff, ← hξ]
  refine iSup₂_le fun U hU => iSup_le fun m => ?_
  let U₀ := Over.mk (U.ι ≫ S.hom)
  let i : U₀ ⟶ S := Over.homMk U.ι rfl
  let m' : FiniteTypeModelData sY n U₀
      (((markedMapSlicePseudofunctor sY n).map i.op.toLoc).toFunctor.obj
        (reindexObj ξ)) :=
    { T := m.T
      finiteType := m.finiteType
      eta := reindexObj m.eta
      phi := m.phi
      -- Pullback and reindexing commute definitionally.
      theta := reindexIso m.theta }
  have hopen :
      letI := m.finiteType.1
      finiteTypeHomologicalDegreeOpen Y sY n m.T (reindexObj m.eta) γ =
        finiteTypeHomologicalDegreeOpen Y sY n m.T m.eta γ := by
    exact @finiteTypeHomologicalDegreeOpen_reindex_perm Y sY n m.T m.finiteType.1 m.eta σ γ
  refine le_trans ?_ (le_iSup₂_of_le U hU (le_iSup_of_le m' le_rfl))
  simp only [m', hopen]
  exact le_rfl

end HodgeAtoms
