module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_ambient_chart_ker
public import TauCeti.AlgebraicGeometry.Curves.Node.Relative

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
local notation "Ground" => Spec (CommRingCat.of ℂ)

/-- The node projection of the smoothing ambient is unramified on each
affine open of its base chart, with its given scheme structure. -/
theorem bigJFixed_smoothing_unramified {C M : StackOver Ground} {π : StackOver.Hom C M}
    (A : GWSmoothingAmbient π) (W : A.chart.base.affineOpens) :
    let V := A.chart.family ⁻¹ᵁ W.val
    let p := (A.chart.family ∣_ W.val) ≫ W.property.isoSpec.hom
    Unramified ((A.inclusion ∣_ V) ≫ p) := by
  intro V p
  let i := A.inclusion ∣_ V
  have : AlgebraicGeometry.IsClosedImmersion A.inclusion := A.closed
  have : AlgebraicGeometry.IsClosedImmersion i := by unfold i; infer_instance
  have : PrestableFamily A.chart.family := A.chart.prestable
  have h : AffineAtWorstNodalOfRelativeDimensionOne p :=
    (atWorstNodalOfRelativeDimensionOne_iff_of_iso_spec _ W.property.isoSpec).mp
      (PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := A.chart.family ∣_ W.val))
  have hu : Unramified (i.ker.subschemeι ≫ p) := by
    rw [show i.ker = _ from gwSmoothingAmbient_chart_inclusion_ker_eq_singularLocus A W]
    exact h.unramified_singularLocus
  have hk : i.ker.subschemeι.ker = i.ker := i.ker.ker_subschemeι
  let j := AlgebraicGeometry.IsClosedImmersion.lift i.ker.subschemeι i hk.le
  have : IsIso j := AlgebraicGeometry.IsClosedImmersion.isIso_lift _ _ hk
  have hj : j ≫ i.ker.subschemeι = i :=
    AlgebraicGeometry.IsClosedImmersion.lift_fac i.ker.subschemeι i hk.le
  change Unramified (i ≫ p)
  exact (show j ≫ i.ker.subschemeι ≫ p = i ≫ p by rw [← Category.assoc, hj]) ▸
    (inferInstance : Unramified (j ≫ i.ker.subschemeι ≫ p))

end HodgeAtoms.Stack
