module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
import HodgeAtoms.Nodes.«def».chow.deformation_space.zero_section
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.centre_lift
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.mono_lift
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.over_base
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.zero_part
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.scheme_stack_hom_representation

/-! # Existence of the deformation to the normal cone of a closed immersion of stacks -/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A closed immersion of stacks over a scheme with Deligne–Mumford target has a deformation to the
normal cone. -/
@[blueprint "stack_deformation_space_exists"]
theorem stackDeformationSpace_nonempty {B : Scheme.{u}} {W Z : StackOver B}
    (w : StackOver.Hom W Z) (hw : IsClosedImmersion w.left) (hZ : IsDeligneMumford Z.X) :
    Nonempty (StackDeformationSpace w) := by
  obtain ⟨D, π, p, hp, hchart⟩ := exists_deformation_over_base w hw hZ
  obtain ⟨T, t, htE, htS⟩ := hZ.exists_etale_atlas
  obtain ⟨b, hb, -⟩ := schemeStackHom_representation (t.vcomp Z.toBase)
  obtain ⟨U, i, j, hi, sq⟩ := exists_scheme_closed_chart w.left hw t
  let t' : StackOver.Hom (schemeOverStack (Over.mk b)) Z := Over.homMk t hb
  obtain ⟨a, ha, hap⟩ := hchart (Over.mk b) t' htE U i j sq
  have haE := isRepresentableWith_fst_of_isTwoCartesian ha htE
  have haS := isRepresentableWith_fst_of_isTwoCartesian ha htS
  obtain ⟨c⟩ := ha.twoCell
  have := isClosedImmersion_affineLine_zeroSection B
  obtain ⟨G, hG, hx⟩ := exists_zero_substack (𝔸(PUnit.{u + 1}; B) ↘ B)
    (AffineSpace.homOfVector (𝟙 B) fun _ => 0) (AffineSpace.homOfVector_over _ _) D p hp
  have hφ : ((G.inclusionOver D).left.vcomp π.left).vcomp Z.toBase = (G.toStackOver D).toBase :=
    (hom_schemeStack_eq_of_iso (Pseudofunctor.StrongTrans.associator
      (G.inclusionOver D).left π.left Z.toBase)).trans
      ((congrArg (fun m : StackInGroupoids.Hom D.X (schemeStack B) =>
        (G.inclusionOver D).left.vcomp m) (Over.w π)).trans (Over.w (G.inclusionOver D)))
  let φ : StackOver.Hom (G.toStackOver D) Z := Over.homMk ((G.inclusionOver D).left.vcomp π.left) hφ
  obtain ⟨ψ, hψ⟩ := exists_factor_closedImmersion w hw φ fun S x => by
    refine exists_centre_lift hw sq D a haE haS π.left _ c
      (((G.inclusionOver D).left.app ⟨op S⟩).toFunctor.obj x) fun {E} e s ⟨ε⟩ => ?_
    obtain ⟨g, hg⟩ := hx S x
    refine exists_factor_centre_of_zero i b s (e ≫ g) ?_
    rw [Category.assoc, hg]
    exact comp_eq_of_atlas_lift a p _ hap _ e s ε
  exact ⟨{
    centreClosed := hw
    total := D
    projection := π
    parameter := p
    parameter_over := hp
    zero := G
    zero_isFibre := hG
    zeroProjection := ψ
    zeroProjection_comm := hψ
    chart := hchart }⟩

end HodgeAtoms.Stack
