module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.ringed_extension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.solution_sign
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change
public section

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits Opposite Simplicial
open TauCeti.SheafOfModules (ringCatSheaf)
open Stacks.CategoryTheory.Sheaf

namespace HodgeAtoms.Stack

open Stacks.AlgebraicGeometry (RingedSite RingedToposHom)
open Stacks.Deformation.ToposThickening.RingedToposExtensionProblem
open Stacks.Sheaves.ToposPushforward (inverseImageCommRingFunctor)
universe w

open Stacks.Deformation

/-- Sectionwise ideal square zero implies the kernel-section formulation
used in the conormal truncation. -/
theorem traceKernel_extension_squareZero
    {C : Type (w+1)} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w+1})]
    {A B : Sheaf J CommRingCat.{w+1}} (r : A ⟶ B)
    (h : ∀ U : Cᵒᵖ, (RingHom.ker (r.hom.app U).hom) ^ 2 = ⊥) :
    cotangentStructureKernelSquareZero r := by
  intro V s t
  let I := RingHom.ker (r.hom.app (op V)).hom
  have hm (x : (cotangentKernelInSourceRing r).val.obj (op V)) :
      cotangentKernelSectionValue r x ∈ I :=
    RingHom.mem_ker.mpr (map_cotangentKernelSectionValue r x)
  have hx := Ideal.mul_mem_mul (hm s) (hm t)
  have hi : I * I = ⊥ := (pow_two I).symm.trans (h (op V))
  rw [hi] at hx
  exact Ideal.mem_bot.mp hx

end HodgeAtoms.Stack
