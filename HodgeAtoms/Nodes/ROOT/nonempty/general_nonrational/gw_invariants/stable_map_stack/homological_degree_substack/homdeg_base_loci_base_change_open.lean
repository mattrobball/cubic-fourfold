module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.descended_degree_open
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.model_degree_open_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.opens_eq_of_affine_open_pullbacks

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

@[blueprint "homdeg_base_loci_base_change_open"]
theorem homdeg_base_loci_base_change_open
    (Y : AlgebraicGeometry.SmoothProjectiveComplexVariety) (n : ℕ) :
    let F := markedMapSlicePseudofunctor Y.structureMap n
    ∀ (S : Over (Spec (.of ℂ))) (ξ : F.obj (LocallyDiscrete.mk (op S))),
      let U := markedMapDescendedDegreeOpen Y.structureMap n S ξ
      ∀ (S' : Over (Spec (.of ℂ))) (g : S' ⟶ S),
        let ξ' := (F.map g.op.toLoc).toFunctor.obj ξ
        let U' := markedMapDescendedDegreeOpen Y.structureMap n S' ξ'
        ∀ γ, U' γ = g.left ⁻¹ᵁ U γ := by
  intro F S ξ U S' g ξ' U' γ
  have : IsIntegral Y.scheme := Y.isIntegral
  have : Smooth Y.structureMap := Y.smooth
  have : IsGrothendieckProjective Y.structureMap :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective Y
  apply opens_eq_of_affine_open_pullbacks
  intro A a hA _
  let V := Over.mk (a ≫ S'.hom)
  let i : V ⟶ S' := Over.homMk a rfl
  obtain ⟨m⟩ := (arbitraryBaseDescent Y.scheme Y.structureMap n S' ξ' γ V i).1 hA
  let m' : FiniteTypeModelData Y.structureMap n V
      ((F.map (i ≫ g).op.toLoc).toFunctor.obj ξ) :=
    { T := m.T
      finiteType := m.finiteType
      eta := m.eta
      phi := m.phi
      theta := m.theta ≪≫ (Cat.Hom.toNatIso (F.mapComp g.op.toLoc i.op.toLoc).symm).app ξ }
  have h₁ := modelDegreeOpen_pullback Y.scheme Y.structureMap n S' ξ' γ V i m
  have h₂ := modelDegreeOpen_pullback Y.scheme Y.structureMap n S ξ γ V (i ≫ g) m'
  exact congrArg (fun W : V.left.Opens => (W : Set V.left)) (h₁.symm.trans h₂)

end HodgeAtoms.Stack
