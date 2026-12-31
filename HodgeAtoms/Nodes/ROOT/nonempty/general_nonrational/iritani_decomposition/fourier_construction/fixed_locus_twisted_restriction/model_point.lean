module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.model_mark
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_point_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_total_map_helpers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.maps_restrict_aux
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.point_cell
public import HodgeAtoms.Nodes.def.stack_layer.representable_morphism_faithful
public section

set_option autoImplicit false
open CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))

open Opposite MarkedCurveSections
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "base" => Spec (CommRingCat.of ℂ)

set_option cleanup.letToHave false
open Spaces

theorem bigJFixed_mark_plain {n : ℕ} {T : Scheme.{0}} {X Y : Family n T}
    (f : X ⟶ Y) (p : AlgSpace.ofScheme.obj T ⟶ (familyOf X).space.left) (j : Fin n) :
    p ≫ (familyHom f).left = (familyOf Y).marking j ↔ p = (familyOf X).marking j := by
  let L : Family n T ⥤ AlgSpace.{0} := {
    obj := fun z => (familyOf z).space.left
    map := fun l => (familyHom l).left
    map_id := fun z => by rw [familyHom_id]; rfl
    map_comp := fun f g => by rw [familyHom_comp, Over.comp_left] }
  have h : (familyOf X).marking j ≫ L.map f = (familyOf Y).marking j :=
    (((ShrinkHoms.inverse _).map f).hom.iso.hom).2 j
  rw [← h]
  let e := (((ShrinkHoms.inverse _).map f).hom.iso)
  have he : L.map f ≫ e.inv.1.left = 𝟙 _ :=
    congrArg (fun a => a.1.left) e.hom_inv_id
  refine ⟨fun h' => ?_, fun h' => by rw [h']⟩
  have hh := congrArg (· ≫ e.inv.1.left) h'
  change (p ≫ L.map f) ≫ _ = _ at hh
  rwa [Category.assoc, Category.assoc, he, Category.comp_id, Category.comp_id] at hh

theorem bigJFixed_model_point {n : ℕ} {B C D : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom C B} {s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ)))}
    (m : CurveStackModel n q s) (a : StackInGroupoids.Hom D B) (T : Scheme.{0})
    (x y : (twoFibreProductStack a q).toSchPseudofunctor.obj ⟨op T⟩)
    (g : fib[pulledCurves a q,⟨op T⟩].obj x ⟶ fib[pulledCurves a q,⟨op T⟩].obj y)
    (j : Fin n)
    (hx : m.point a T x = (m.family (fib[a,⟨op T⟩].obj (fib[pulledCurves a q,⟨op T⟩].obj x))).marking j)
    (hy : m.point a T y = (m.family (fib[a,⟨op T⟩].obj (fib[pulledCurves a q,⟨op T⟩].obj y))).marking j) :
    ∃ f : x ⟶ y, fib[pulledCurves a q,⟨op T⟩].map f = g := by
  apply ExistsUnique.exists
  apply nodePointLift m a T x y g
  rw [hy]
  exact (bigJFixed_mark_plain _ _ j).mpr hx

end HodgeAtoms.Stack
