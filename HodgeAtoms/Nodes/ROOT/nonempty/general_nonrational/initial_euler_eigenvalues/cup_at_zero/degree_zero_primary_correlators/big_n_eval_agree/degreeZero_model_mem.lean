module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_object_property
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_at_zero.degree_zero_primary_correlators.big_n_eval_agree.model_zero_constant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.descended_degree_open.api
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.is_prestack
public import Other.AlgebraicGeometry.SmoothProjectiveVariety

public section

open CategoryTheory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack

namespace HodgeAtoms

/-- Over an arbitrary base, a degree-zero family is constant on the fibres of its curve. -/
@[blueprint "degreeZero_model_mem"]
theorem degreeZero_model_mem
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (U : Over (Spec (.of ℂ)))
    (ξ : (markedMapSlicePseudofunctor Y.structureMap n).obj (LocallyDiscrete.mk (op U)))
    (hdeg : (markedMapDegreeObjectProperty Y.structureMap n
      (0 : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))).prop
        ⟨op U⟩ ξ)
    (x y : ξ.of.obj.curve.total)
    (hxy : ξ.of.obj.curve.toBase x = ξ.of.obj.curve.toBase y) :
    (ξ.of.obj.map ≫ pullback.fst Y.structureMap U.hom) x =
      (ξ.of.obj.map ≫ pullback.fst Y.structureMap U.hom) y := by
  set π : ξ.of.obj.curve.total ⟶ U.left := ξ.of.obj.curve.toBase with hπdef
  set f : ξ.of.obj.curve.total ⟶ Y.scheme :=
    ξ.of.obj.map ≫ pullback.fst Y.structureMap U.hom with hfdef
  have hopen : markedMapDescendedDegreeOpen Y.structureMap n U ξ
      (0 : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) = ⊤ :=
    hdeg
  have hu : π x ∈ markedMapDescendedDegreeOpen Y.structureMap n U ξ
      (0 : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) := by
    rw [hopen]
    trivial
  rw [markedMapDescendedDegreeOpen_def] at hu
  obtain ⟨W, hW⟩ := TopologicalSpace.Opens.mem_iSup.mp hu
  obtain ⟨hWaff, hW2⟩ := TopologicalSpace.Opens.mem_iSup.mp hW
  obtain ⟨m, hm⟩ := TopologicalSpace.Opens.mem_iSup.mp hW2
  obtain ⟨v, hv, hvu⟩ := hm
  haveI : LocallyOfFiniteType m.T.hom := m.finiteType.1
  haveI : QuasiCompact m.T.hom := m.finiteType.2
  -- Points of the restricted curve over `v`, lying over `x` and `y`.
  obtain ⟨qx, hqx_fst, hqx_snd⟩ := Scheme.Pullback.exists_preimage_pullback x v hvu.symm
  obtain ⟨qy, hqy_fst, hqy_snd⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := π) (g := W.ι) y v (hxy.symm.trans hvu.symm)
  -- Transport along the model isomorphism `θ`.
  set px := m.theta.inv.iso.hom.hom.curve.hom qx with hpxdef
  set py := m.theta.inv.iso.hom.hom.curve.hom qy with hpydef
  have hsnd_px : pullback.snd m.eta.of.obj.curve.toBase m.phi.left px = v := by
    have h2 := congr($(m.theta.inv.iso.hom.hom.curve.hom_comp_toBase) qx)
    simp only [Scheme.Hom.comp_apply] at h2
    exact h2.trans hqx_snd
  have hsnd_py : pullback.snd m.eta.of.obj.curve.toBase m.phi.left py = v := by
    have h2 := congr($(m.theta.inv.iso.hom.hom.curve.hom_comp_toBase) qy)
    simp only [Scheme.Hom.comp_apply] at h2
    exact h2.trans hqy_snd
  have hπx : m.eta.of.obj.curve.toBase (pullback.fst m.eta.of.obj.curve.toBase m.phi.left px) =
      m.phi.left v := by
    have h2 := congr($(pullback.condition (f := m.eta.of.obj.curve.toBase)
      (g := m.phi.left)) px)
    exact h2.trans (congrArg (⇑m.phi.left) hsnd_px)
  have hπy : m.eta.of.obj.curve.toBase (pullback.fst m.eta.of.obj.curve.toBase m.phi.left py) =
      m.phi.left v := by
    have h2 := congr($(pullback.condition (f := m.eta.of.obj.curve.toBase)
      (g := m.phi.left)) py)
    exact h2.trans (congrArg (⇑m.phi.left) hsnd_py)
  have hmodel := model_zero_constant Y n m.T m.eta
    (pullback.fst m.eta.of.obj.curve.toBase m.phi.left px)
    (pullback.fst m.eta.of.obj.curve.toBase m.phi.left py)
    (by rw [hπx]; exact hv) (by rw [hπx, hπy])
  -- The forward curve map of `θ` undoes the backward one on points.
  have hcc : m.theta.inv.iso.hom.hom.curve.hom ≫ m.theta.hom.iso.hom.hom.curve.hom =
      𝟙 _ := by
    have h2 := congrArg (fun φ => φ.iso.hom.hom.curve.hom) (Iso.inv_hom_id m.theta)
    exact h2
  have hcpx : m.theta.hom.iso.hom.hom.curve.hom px = qx := by
    have h2 := congr($(hcc) qx)
    simp only [Scheme.Hom.comp_apply] at h2
    exact h2
  have hcpy : m.theta.hom.iso.hom.hom.curve.hom py = qy := by
    have h2 := congr($(hcc) qy)
    simp only [Scheme.Hom.comp_apply] at h2
    exact h2
  -- Transport the values in `Y` back to `f x` and `f y`.
  have hfx : (m.eta.of.obj.map ≫ pullback.fst Y.structureMap m.T.hom)
      (pullback.fst m.eta.of.obj.curve.toBase m.phi.left px) = f x := by
    have h1 := congr($(MarkedMapPrestack.pull_map_fst m.phi m.eta) px)
    simp only [Scheme.Hom.comp_apply] at h1
    have h2 := congr($(m.theta.hom.iso.hom.hom.hom_comp_map) px)
    simp only [Scheme.Hom.comp_apply] at h2
    rw [hcpx] at h2
    have h3 := congr($(MarkedMapPrestack.pull_map_fst
      (Over.homMk W.ι rfl : Over.mk (W.ι ≫ U.hom) ⟶ U) ξ) qx)
    exact h1.symm.trans ((congrArg
      (⇑(pullback.fst Y.structureMap (W.ι ≫ U.hom))) h2.symm).trans
      (h3.trans (congrArg (⇑f) hqx_fst)))
  have hfy : (m.eta.of.obj.map ≫ pullback.fst Y.structureMap m.T.hom)
      (pullback.fst m.eta.of.obj.curve.toBase m.phi.left py) = f y := by
    have h1 := congr($(MarkedMapPrestack.pull_map_fst m.phi m.eta) py)
    simp only [Scheme.Hom.comp_apply] at h1
    have h2 := congr($(m.theta.hom.iso.hom.hom.hom_comp_map) py)
    simp only [Scheme.Hom.comp_apply] at h2
    rw [hcpy] at h2
    have h3 := congr($(MarkedMapPrestack.pull_map_fst
      (Over.homMk W.ι rfl : Over.mk (W.ι ≫ U.hom) ⟶ U) ξ) qy)
    exact h1.symm.trans ((congrArg
      (⇑(pullback.fst Y.structureMap (W.ι ≫ U.hom))) h2.symm).trans
      (h3.trans (congrArg (⇑f) hqy_fst)))
  exact hfx.symm.trans (hmodel.trans hfy)

end HodgeAtoms
