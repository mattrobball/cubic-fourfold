module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.descended_degree_open
public import Other.AlgebraicGeometry.SmoothProjectiveVariety

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

@[blueprint "homdeg_base_loci_iso"]
theorem homdeg_base_loci_iso
    {Y : Scheme.{0}} (sY : Y ⟶ Spec (.of ℂ)) (n : ℕ) :
    let F := markedMapSlicePseudofunctor sY n
    ∀ (S : Over (Spec (.of ℂ))) (ξ : F.obj (LocallyDiscrete.mk (op S))),
      let U := markedMapDescendedDegreeOpen sY n S ξ
      ∀ (η : F.obj (LocallyDiscrete.mk (op S))), Nonempty (ξ ≅ η) → ∀ γ,
        U γ = markedMapDescendedDegreeOpen sY n S η γ := by
  dsimp only
  intro S ξ η h γ
  obtain ⟨e⟩ := h
  unfold markedMapDescendedDegreeOpen
  apply le_antisymm
  · refine iSup_le fun W => iSup_le fun hW => iSup_le fun m => ?_
    let F := markedMapSlicePseudofunctor sY n
    let U₀ := Over.mk (W.ι ≫ S.hom)
    let i : U₀ ⟶ S := Over.homMk W.ι rfl
    let m' : FiniteTypeModelData sY n U₀ ((F.map i.op.toLoc).toFunctor.obj η) :=
      { T := m.T, finiteType := m.finiteType, eta := m.eta, phi := m.phi,
        theta := m.theta ≪≫ (F.map i.op.toLoc).toFunctor.mapIso e }
    refine le_trans ?_ (le_iSup _ W)
    refine le_trans ?_ (le_iSup _ hW)
    refine le_trans ?_ (le_iSup _ m')
    exact le_rfl
  · refine iSup_le fun W => iSup_le fun hW => iSup_le fun m => ?_
    let F := markedMapSlicePseudofunctor sY n
    let U₀ := Over.mk (W.ι ≫ S.hom)
    let i : U₀ ⟶ S := Over.homMk W.ι rfl
    let m' : FiniteTypeModelData sY n U₀ ((F.map i.op.toLoc).toFunctor.obj ξ) :=
      { T := m.T, finiteType := m.finiteType, eta := m.eta, phi := m.phi,
        theta := m.theta ≪≫ (F.map i.op.toLoc).toFunctor.mapIso e.symm }
    refine le_trans ?_ (le_iSup _ W)
    refine le_trans ?_ (le_iSup _ hW)
    refine le_trans ?_ (le_iSup _ m')
    exact le_rfl

end HodgeAtoms.Stack
