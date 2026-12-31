module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_gluing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.scalar_action.total_iso

public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_vertical
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_family
import HodgeAtoms.Nodes.«def».stack_layer.total_cartesian_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_diagonal_model_transport
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.shear_api.general.api
public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry

open scoped Bicategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "dimY(" Y ")" => TopologicalSpace.dim (SmoothProjectiveComplexVariety.over Y).left
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "fam(" f "," Y "," n "," β ")" =>
  Pseudofunctor.CoGrothendieck.map (Over.Hom.left f) ⋙ stableMapFamily Y n β
/-- An isomorphism of the families of stable maps over the identity of the base lifts to a two-isomorphism of maps of stacks. -/
theorem qrrFamilyIsoLift {Y : SmoothProjectiveComplexVariety} {β : H₂(Y)} {k : ℕ}
    {Q : StackOver (Spec (.of ℂ))} {g g' : StackOver.Hom Q M(Y,k,β)}
    (η : fam(g,Y,k,β) ≅ fam(g',Y,k,β)) (hη : ∀ z, ∃ h, (η.hom.app z).base.left = eqToHom h) :
    Nonempty (Cell(Q.X,M(Y,k,β).X;g.left,g'.left)) := by
  obtain ⟨hf,hh⟩ := qrrStableMapFamilyFullyFaithful Y k β
  let F := stableMapFamily Y k β
  let a := Pseudofunctor.CoGrothendieck.map g.left
  let b := Pseudofunctor.CoGrothendieck.map g'.left
  let e : a ≅ b := NatIso.ofComponents (fun z => F.preimageIso (η.app z)) (by
    intro z w f
    apply F.map_injective
    simp only [Functor.map_comp, Functor.preimageIso_hom, Functor.map_preimage]
    exact η.hom.naturality f)
  have he : ∀ z, (e.hom.app z).base = 𝟙 z.base := by
    intro z
    obtain ⟨h,hz⟩ := hη z
    apply stableMapFamily_map_base_eq_id_of_base_left_eqToHom Y k β z.base
      (x := (a.obj z).fiber) (y := (b.obj z).fiber) (e.hom.app z) (e := h)
    exact (F.map_preimage (η.hom.app z) |> congrArg (fun f => f.base.left)).trans hz
  obtain ⟨i,_⟩ := exists_strongTransIso_of_total g.left g'.left e he
  exact ⟨i⟩

end HodgeAtoms
