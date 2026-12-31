module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.two_fibre_product_dm_finite_type
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.is_fundamental_rational_class
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Correspondences.Composition
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.vcomp_assoc

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Stacks.WeilCohomology
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "C₀" => Stacks.Chow.fieldChowSituation ℂ
local notation "G₀" => fieldGysinSystem ℂ
/-- The composite of two maps of stacks over the base. -/
local notation "cmp(" f "," g ";" X "," Z ")" =>
  ((show StackOver.toOver X ⟶ StackOver.toOver Z from f ≫ g) : StackOver.Hom X Z)
/-- Modules on a stack. -/
local notation "Mod(" X ")" =>
  SheafOfModules.{1} (structureSheaf (StackInGroupoids.toSchPseudofunctor (StackOver.X X)))
local notation "Inv(" X "," L ")" => TauCeti.SheafOfModules.IsInvertible
  (R := structureSheaf (StackInGroupoids.toSchPseudofunctor (StackOver.X X))) L
/-- Two maps of stacks are isomorphic. -/
local notation "Cell(" X "," Z ";" f "," g ")" => Nonempty (@Iso
  (StackInGroupoids.toSchPseudofunctor (StackOver.X X) ⟶ StackInGroupoids.toSchPseudofunctor (StackOver.X Z))
  Pseudofunctor.StrongTrans.homCategory f g)

/-- Two ways around the normal cone of a closed substack: over the ambient stack and through the bundle. -/
theorem nonempty_iso_cone {𝒞 : Type*} [Bicategory 𝒞] {C D Z F N P : 𝒞} (i : C ⟶ D) (q : D ⟶ Z) (a : Z ⟶ P)
    (e : C ⟶ N) (π : N ⟶ F) (w : F ⟶ Z) (o : C ⟶ F) (h₁ : Nonempty (e ≫ π ≅ o)) (h₂ : Nonempty (o ≫ w ≅ i ≫ q)) :
    Nonempty ((i ≫ q) ≫ a ≅ e ≫ (π ≫ (w ≫ a))) := by
  obtain ⟨h₁⟩ := h₁
  obtain ⟨h₂⟩ := h₂
  exact ⟨Bicategory.whiskerRightIso (h₂.symm ≪≫ Bicategory.whiskerRightIso h₁.symm w) a ≪≫
    α_ (e ≫ π) w a ≪≫ α_ e π (w ≫ a)⟩

/-- A map through a fibre product composes with the first projection as the given map. -/
theorem nonempty_iso_first {𝒞 : Type*} [Bicategory 𝒞] {A B C P : 𝒞} (i : A ⟶ B) (f : B ⟶ C) (a : C ⟶ P)
    (o : A ⟶ C) (h : Nonempty (i ≫ f ≅ o)) : Nonempty (i ≫ (f ≫ a) ≅ o ≫ a) := by
  obtain ⟨h⟩ := h
  exact ⟨(α_ i f a).symm ≪≫ Bicategory.whiskerRightIso h a⟩

/-- Cartesian squares paste vertically. -/
theorem isTwoCartesian_paste_top {A B C D E G : StackInGroupoids.{0}} {q : StackInGroupoids.Hom A B}
    {w₁ : StackInGroupoids.Hom A C} {w : StackInGroupoids.Hom B D} {r : StackInGroupoids.Hom C D}
    {b : StackInGroupoids.Hom C E} {a : StackInGroupoids.Hom D G} {g : StackInGroupoids.Hom E G}
    (h : IsTwoCartesian q w₁ w r) (h' : IsTwoCartesian r b a g) :
    IsTwoCartesian q (w₁.vcomp b) (w.vcomp a) g :=
  isTwoCartesian_swap (isTwoCartesian_paste_left (isTwoCartesian_swap h') (isTwoCartesian_swap h) rfl rfl)

/-- Two maps that agree over the base of a fibre product of stacks define a map to the fibre product. -/
theorem exists_twoFibreProduct_lift {A X Y U : StackOver S₀} (f : StackOver.Hom X Y) (g : StackOver.Hom U Y)
    (x : StackOver.Hom A X) (y : StackOver.Hom A U) (h : Cell(A,Y;x.left.vcomp f.left,y.left.vcomp g.left)) :
    ∃ i : StackOver.Hom A (StackOver.twoFibreProduct f g),
      Cell(A,X;i.left.vcomp (StackOver.twoFibreProductFst f g).left,x.left) ∧
      Cell(A,U;i.left.vcomp (StackOver.twoFibreProductSnd f g).left,y.left) := by
  obtain ⟨θ⟩ := h
  let l : StackInGroupoids.Hom A.X (StackOver.twoFibreProduct f g).X :=
    twoFibreProductLift.{0, 1} (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from f.left)
      (show U.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from g.left) x.left y.left θ
  have e₁ : Cell(A,X;l.vcomp (StackOver.twoFibreProductFst f g).left,x.left) :=
    ⟨twoFibreProductLift_fstIso.{0, 1} (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from f.left)
      (show U.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from g.left) x.left y.left θ⟩
  have e₂ : Cell(A,U;l.vcomp (StackOver.twoFibreProductSnd f g).left,y.left) :=
    ⟨twoFibreProductLift_sndIso.{0, 1} (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from f.left)
      (show U.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from g.left) x.left y.left θ⟩
  have hl : l.vcomp (StackOver.twoFibreProduct f g).toBase = A.toBase := by
    obtain ⟨e⟩ := e₁
    have h₁ : (l.vcomp (StackOver.twoFibreProductFst f g).left).vcomp X.toBase = x.left.vcomp X.toBase :=
      hom_schemeStack_eq_of_iso (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) e X.toBase)
    exact (congrArg (fun k => l.vcomp k) (Over.w (StackOver.twoFibreProductFst f g)).symm).trans
      ((vcomp_assoc_schemeStack l (StackOver.twoFibreProductFst f g).left X.toBase).trans
        (h₁.trans (Over.w x)))
  exact ⟨Over.homMk l hl, e₁, e₂⟩

/-- The square of a map of stacks with identity maps is 2-Cartesian. -/
theorem isTwoCartesian_identities {A B : StackOver S₀} (f : StackOver.Hom A B) :
    IsTwoCartesian f.left (Over.Hom.left (𝟙 A.toOver)) (Over.Hom.left (𝟙 B.toOver)) f.left := by
  let P : A.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor := f.left
  let e : 𝟙 A.X.toSchPseudofunctor ≫ P ≅ P ≫ 𝟙 B.X.toSchPseudofunctor := λ_ P ≪≫ (ρ_ P).symm
  exact isTwoCartesian_swap (isTwoCartesian_of_isFiberwiseEquiv (StackInGroupoids.Hom.isFiberwiseEquiv_id A.X)
    (StackInGroupoids.Hom.isFiberwiseEquiv_id B.X) e.hom.as
    (fun U => ⟨e.inv.as.app U, congrArg (fun x => x.as.app U) e.hom_inv_id,
      congrArg (fun x => x.as.app U) e.inv_hom_id⟩))

end HodgeAtoms.Stack
