module

public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.two_cartesian_cancel_full
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.zero_fibre
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_effectivity_morphism_identifies.exists_iso_lift_of_fibrewiseFF

/-!
# The zero fibre of a deformation space over the centre, and its base change

A map of deformation spaces which is Cartesian over the ambient stacks is Cartesian on the zero
fibres over the centres. In particular, deformation spaces of two 2-isomorphic closed immersions
have the same zero fibre over the centre.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- The maps of the zero fibres and of the centres commute, when the maps of the deformation spaces
commute with the maps to the ambient stacks. -/
theorem StackDeformationSpace.nonempty_iso_zeroProjection {B : Scheme.{u}}
    {W Z W₁ Z₁ : StackOver B} {w : StackOver.Hom W Z} {w₁ : StackOver.Hom W₁ Z₁}
    (D : StackDeformationSpace w) (D₁ : StackDeformationSpace w₁)
    {p : StackOver.Hom Z₁ Z} {q : StackOver.Hom W₁ W}
    (sq : Nonempty (@Iso (W₁.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (q.left.vcomp w.left) (w₁.left.vcomp p.left)))
    {m : StackOver.Hom D₁.total D.total}
    (hm : Nonempty (@Iso (D₁.total.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (m.left.vcomp D.projection.left)
      (D₁.projection.left.vcomp p.left)))
    {c : StackOver.Hom (D₁.zero.toStackOver D₁.total) (D.zero.toStackOver D.total)}
    (hc : Nonempty (@Iso ((D₁.zero.toStackOver D₁.total).X.toSchPseudofunctor ⟶
        D.total.X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      (c.left.vcomp (D.zero.inclusionOver D.total).left)
      ((D₁.zero.inclusionOver D₁.total).left.vcomp m.left))) :
    Nonempty (@Iso ((D₁.zero.toStackOver D₁.total).X.toSchPseudofunctor ⟶ W.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (c.left.vcomp D.zeroProjection.left)
      (D₁.zeroProjection.left.vcomp q.left)) := by
  let C := (D.zero.toStackOver D.total).X.toSchPseudofunctor
  let C₁ := (D₁.zero.toStackOver D₁.total).X.toSchPseudofunctor
  let cL : C₁ ⟶ C := c.left
  let r : C ⟶ W.X.toSchPseudofunctor := D.zeroProjection.left
  let r₁ : C₁ ⟶ W₁.X.toSchPseudofunctor := D₁.zeroProjection.left
  let ι : C ⟶ D.total.X.toSchPseudofunctor := (D.zero.inclusionOver D.total).left
  let ι₁ : C₁ ⟶ D₁.total.X.toSchPseudofunctor := (D₁.zero.inclusionOver D₁.total).left
  let mL : D₁.total.X.toSchPseudofunctor ⟶ D.total.X.toSchPseudofunctor := m.left
  let P : D.total.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor := D.projection.left
  let P₁ : D₁.total.X.toSchPseudofunctor ⟶ Z₁.X.toSchPseudofunctor := D₁.projection.left
  let pL : Z₁.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor := p.left
  let qL : W₁.X.toSchPseudofunctor ⟶ W.X.toSchPseudofunctor := q.left
  let wL : W.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor := w.left
  let w₁L : W₁.X.toSchPseudofunctor ⟶ Z₁.X.toSchPseudofunctor := w₁.left
  obtain ⟨k⟩ : Nonempty (r ≫ wL ≅ ι ≫ P) := D.zeroProjection_comm
  obtain ⟨k₁⟩ : Nonempty (r₁ ≫ w₁L ≅ ι₁ ≫ P₁) := D₁.zeroProjection_comm
  obtain ⟨s⟩ : Nonempty (qL ≫ wL ≅ w₁L ≫ pL) := sq
  obtain ⟨μ⟩ : Nonempty (mL ≫ P ≅ P₁ ≫ pL) := hm
  obtain ⟨χ⟩ : Nonempty (cL ≫ ι ≅ ι₁ ≫ mL) := hc
  obtain ⟨e, -⟩ := IntrinsicConeDescent.exists_iso_lift_of_fibrewiseFF wL
    (fun S => (isClosedImmersion_fibrewise_fullyFaithful w.left D.centreClosed S.as.unop).symm)
    (α_ cL r wL ≪≫ Bicategory.whiskerLeftIso cL k ≪≫ (α_ cL ι P).symm ≪≫
      Bicategory.whiskerRightIso χ P ≪≫ α_ ι₁ mL P ≪≫ Bicategory.whiskerLeftIso ι₁ μ ≪≫
      (α_ ι₁ P₁ pL).symm ≪≫ Bicategory.whiskerRightIso k₁.symm pL ≪≫ α_ r₁ w₁L pL ≪≫
      Bicategory.whiskerLeftIso r₁ s.symm ≪≫ (α_ r₁ qL wL).symm :
      (cL ≫ r) ≫ wL ≅ (r₁ ≫ qL) ≫ wL)
  exact ⟨e⟩

/-- The square of the zero fibres over the centres is Cartesian. -/
theorem StackDeformationSpace.isTwoCartesian_zeroProjection {B : Scheme.{u}}
    {W Z W₁ Z₁ : StackOver B} {w : StackOver.Hom W Z} {w₁ : StackOver.Hom W₁ Z₁}
    (D : StackDeformationSpace w) (D₁ : StackDeformationSpace w₁)
    {p : StackOver.Hom Z₁ Z} {q : StackOver.Hom W₁ W}
    (sq : IsTwoCartesian q.left w₁.left w.left p.left)
    {m : StackOver.Hom D₁.total D.total}
    (hm : IsTwoCartesian m.left D₁.projection.left D.projection.left p.left)
    {c : StackOver.Hom (D₁.zero.toStackOver D₁.total) (D.zero.toStackOver D.total)}
    (hc : IsTwoCartesian c.left (D₁.zero.inclusionOver D₁.total).left
      (D.zero.inclusionOver D.total).left m.left) :
    IsTwoCartesian c.left D₁.zeroProjection.left D.zeroProjection.left q.left := by
  have h₁ := isTwoCartesian_paste_left (isTwoCartesian_swap hm) (isTwoCartesian_swap hc) rfl rfl
  obtain ⟨k⟩ := D.zeroProjection_comm
  obtain ⟨k₁⟩ := D₁.zeroProjection_comm
  have h₂ : IsTwoCartesian (D₁.zeroProjection.left.vcomp w₁.left) c.left p.left
      (D.zeroProjection.left.vcomp w.left) := isTwoCartesian_of_iso_top_bot k₁.symm k.symm h₁
  obtain ⟨eR⟩ := sq.twoCell
  exact isTwoCartesian_swap (isTwoCartesian_cancel_full
    (fun S => (isClosedImmersion_fibrewise_fullyFaithful w₁.left D₁.centreClosed S.as.unop).symm)
    (fun S => (isClosedImmersion_fibrewise_fullyFaithful w.left D.centreClosed S.as.unop).symm)
    eR.symm h₂)

/-- The square with identity sides of two 2-isomorphic maps of stacks is Cartesian. -/
private theorem isTwoCartesian_identity {B : Scheme.{u}} {W Z : StackOver B}
    {w w₁ : StackOver.Hom W Z}
    (hw : Nonempty (@Iso (W.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory w₁.left w.left)) :
    IsTwoCartesian (𝟙 W.toOver : StackOver.Hom W W).left w₁.left w.left
      (𝟙 Z.toOver : StackOver.Hom Z Z).left := by
  obtain ⟨k⟩ := hw
  let P : W.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor := w.left
  let P₁ : W.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor := w₁.left
  let k' : P₁ ≅ P := k
  let e : 𝟙 W.X.toSchPseudofunctor ≫ P ≅ P₁ ≫ 𝟙 Z.X.toSchPseudofunctor :=
    λ_ P ≪≫ k'.symm ≪≫ (ρ_ P₁).symm
  exact isTwoCartesian_of_isFiberwiseEquiv (StackInGroupoids.Hom.isFiberwiseEquiv_id W.X)
    (StackInGroupoids.Hom.isFiberwiseEquiv_id Z.X) e.hom.as
    (fun U => ⟨e.inv.as.app U, congrArg (fun x => x.as.app U) e.hom_inv_id,
      congrArg (fun x => x.as.app U) e.inv_hom_id⟩)

/-- Two deformation spaces of 2-isomorphic closed immersions: a map of the total spaces over the affine
line and over the ambient stack, and the map of the zero fibres over the centre. -/
theorem StackDeformationSpace.exists_comparison {K : Type u} [Field K]
    {W Z : StackOver (Spec (CommRingCat.of K))} {w w₁ : StackOver.Hom W Z}
    (D : StackDeformationSpace w) (D₁ : StackDeformationSpace w₁)
    (hw : Nonempty (@Iso (W.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory w₁.left w.left))
    (hZ : IsSeparatedDMFiniteType Z) :
    ∃ (φ : StackOver.Hom D₁.total D.total)
      (φ₀ : StackOver.Hom (D₁.zero.toStackOver D₁.total) (D.zero.toStackOver D.total)),
      φ.left.vcomp D.parameter = D₁.parameter ∧
      Nonempty (@Iso (D₁.total.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory (φ.left.vcomp D.projection.left)
        D₁.projection.left) ∧
      IsTwoCartesian φ₀.left (D₁.zero.inclusionOver D₁.total).left
        (D.zero.inclusionOver D.total).left φ.left ∧
      IsTwoCartesian φ₀.left D₁.zeroProjection.left D.zeroProjection.left
        (Pseudofunctor.StrongTrans.id W.X.toSchPseudofunctor) := by
  obtain ⟨φ, hpar, ⟨hproj⟩, -, hflat⟩ := stackDeformation_baseChange_square
    (𝟙 Z.toOver : StackOver.Hom Z Z) (𝟙 W.toOver : StackOver.Hom W W)
    (isTwoCartesian_identity hw) D D₁ hZ hZ
  have hid := (equiv_isProper_flat_pureDimensionZero hZ hZ (𝟙 Z.toOver)
    (StackInGroupoids.Hom.isFiberwiseEquiv_id Z.X)).2.1
  obtain ⟨φ₀, hφ₀⟩ := exists_zero_fibre_map D D₁ φ hpar
  let P : D₁.total.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor := D₁.projection.left
  exact ⟨φ, φ₀, hpar, ⟨hproj ≪≫ (ρ_ P : P ≫ 𝟙 Z.X.toSchPseudofunctor ≅ P)⟩, hφ₀,
    D.isTwoCartesian_zeroProjection D₁ (isTwoCartesian_identity hw) (hflat hid) hφ₀⟩

end HodgeAtoms.Stack
