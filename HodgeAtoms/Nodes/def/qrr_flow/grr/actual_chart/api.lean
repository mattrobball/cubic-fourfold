module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.ambient_node_open
import HodgeAtoms.Nodes.«def».qrr_flow.grr.smoothing_ambient
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.weights.bc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_bundle_equiv_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.scheme_open_from_projection.open_immersion_postcompose_equiv
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack QRR
open scoped Classical
set_option backward.isDefEq.respectTransparency false

local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
set_option quotPrecheck false
/-- Two maps of stacks are isomorphic. -/
local notation "Cell(" A "," B ";" f "," g ")" => Nonempty (@Iso
  (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
  Pseudofunctor.StrongTrans.homCategory f g)
/-- The functor of a map of stacks on the objects over a scheme. -/
local notation "at(" f "," T ")" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op T⟩)

/-- The actual forgetful morphism is flat of relative dimension one and admits a nodal chart over a surjective étale base. -/
theorem qrrActualChart (Y : SmoothProjectiveComplexVariety) (k : ℕ)
    (β : H₂(Y)) (s : β ≠ 0 ∨ 3 ≤ k) :
    let π := (actualStabilizationStableRange Y k β s).2.val.2.1
    IsFlatMorphismDMStacks π.left ∧ IsPureRelativeDimensionDMStacks π.left 1 ∧
      ∃ a : NodalSchemeChart π.left, IsRepresentableWith (HoldsViaSome @Etale) a.toBase ∧
        IsRepresentableWith (HoldsViaSome @Surjective) a.toBase := by
  intro π
  let M := M(Y,k,β)
  have hM := stableMapDMRealization_dm Y k β
  let W := chosenStableMapMarkedCotangentPresentation Y k β hM.1
  let C : StackOver S₀ := ⟨W.U,W.π.vcomp M.toBase⟩
  let ρ : StackOver.Hom C M := Over.homMk W.π rfl
  obtain ⟨a,et,sur⟩ := qrrMarkedChart W
  have hC := qrrMarkedDM W ρ rfl a et sur
  obtain ⟨e,he,⟨c⟩,_⟩ := qrrMarkedPointEquiv Y k β s W
  obtain ⟨i,hi,⟨a₁⟩,_⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv e he
  let v := Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) i.left c.symm ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{0}) i.left e.left W.π).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) a₁ W.π ≪≫
    Bicategory.leftUnitor (B := SchPseudofunctor.{0}) W.π ≪≫
    (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) W.π).symm
  obtain ⟨f,z⟩ := qrrMarkedFlat W
  have p := (flat_pure_of_equiv π ρ i.left hi (𝟙 M.toOver)
    (StackInGroupoids.Hom.isFiberwiseEquiv_id M.X) v.hom.as (fun U => by
      simpa only [Pseudofunctor.StrongTrans.isoApp_hom] using
        (Pseudofunctor.StrongTrans.isoApp v U).isIso_hom) hC hM).2.2 1 f z
  exact ⟨p.1,p.2,Stack.NodalSchemeChart.of_equiv e.left he c a,et,sur⟩

/-- An open lift to the base change of a centre along the identity yields an open lift to the centre itself. -/
theorem qrrRemoveIdentity {X Y N : StackOver S₀}
    (i : StackOver.Hom N Y) (j : StackOver.Hom X Y) :
    let a : StackOver.Hom Y Y := 𝟙 Y.toOver
    let Z := StackOver.twoFibreProduct a i
    ∀ (u : StackOver.Hom X Z),
      Cell(X.X,Y.X;u.left.vcomp (StackOver.twoFibreProductFst a i).left,j.left) →
      representableOpenImmersion Z.X.toSchPseudofunctor X.X.toSchPseudofunctor u.left →
      ∃ v : StackOver.Hom X N, Cell(X.X,Y.X;v.left.vcomp i.left,j.left) ∧
        representableOpenImmersion N.X.toSchPseudofunctor X.X.toSchPseudofunctor v.left := by
  intro a Z u c h
  let f := StackOver.twoFibreProductFst a i
  let g := StackOver.twoFibreProductSnd a i
  have sq := isTwoCartesian_swap (twoFibreProduct_cartesian a i)
  have eq := isFiberwiseEquiv_of_isTwoCartesian_bottom sq
    (StackInGroupoids.Hom.isFiberwiseEquiv_id Y.X)
  let v := show X.toOver ⟶ N.toOver from u ≫ g
  refine ⟨v,?_,representableOpenImmersion_vcomp_of_isFiberwiseEquiv_right u.left h g.left eq⟩
  obtain ⟨w⟩ := sq.twoCell
  exact ⟨Bicategory.associator (B := SchPseudofunctor.{0}) u.left g.left i.left ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) u.left (w ≪≫
      Bicategory.rightUnitor (B := SchPseudofunctor.{0}) f.left) ≪≫ c.some⟩

end HodgeAtoms
