module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_lift_laws.api
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_lift_laws.api
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_pair_basis
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_affine_sections.api
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_pair_independence
import Mathlib.Tactic.Choose

public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_pull_coordinates.api
import all HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_coordinates

public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_test_algebra.api
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_test_algebra.api
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_tensor_pullback_formula.api
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_tensor_coproduct
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.proper_direct_image_upper_bound.etale_object_quasi_compact_of_compact_points

public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_tensor_coordinates.api
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_cell_change.api
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_transport_sections.api
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_transport_sections.api
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_pull_sections.api
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_coordinate_iteration.api
import all HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public noncomputable section
open CategoryTheory CategoryTheory.Sheaf Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory CategoryTheory.Pseudofunctor.StrongTrans

namespace HodgeAtoms

open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open MonoidalCategory CartesianMonoidalCategory

open scoped MonObj

attribute [local instance] FrameTestSystem.act

open scoped TensorProduct
local notation "SpecC" => Spec (CommRingCat.of ℂ)

variable {X : StackInGroupoids.{0}} {B : SchPseudofunctor.{0}}
    {z : X.toSchPseudofunctor ⟶ B} {e : (schemeStack SpecC).toSchPseudofunctor ⟶ B}
    {H : Grp (Over SpecC)} {Y : StackInGroupoids.{0}}
    (F : FrameTestSystem z e H (FrameAffineTest.U (X := X)) FrameAffineTest.v)

local notation "base(" V ")" =>
  (@FrameAffineTest.mk _ (FrameSchemeChart.U V) (FrameSchemeChart.v V) (FrameSchemeChart.aff V))
local notation "along(" W "," g ")" =>
  (@FrameAffineTest.mk _ (FrameSchemeChart.U W) (Pseudofunctor.StrongTrans.vcomp (FrameSchemeChart.v W) g) (FrameSchemeChart.aff W))


attribute [local instance] FrameSchemeChart.aff


set_option allowUnsafeReducibility true in
attribute [local reducible] HodgeAtoms.dmModulePullback

variable {F} {M : DifferentialStackModules X} {A : FrameTestAlgebra F}
    {C : FrameAtlasCoordinates F M} {hX : IsDeligneMumford X}
    {N : ModuleCat.{0} ℂ ⥤ DifferentialStackModules X}
    {δ : N ⟶ tensorRight (ModuleCat.of ℂ A.K) ⋙ N}
    (D : FrameTensorCoordinates A C hX N δ)

set_option backward.isDefEq.respectTransparency false in
/-- The section map for a successive pullback commutes with every morphism of the original modules. -/
theorem frameSectionIteratedNatural
    {T : StackInGroupoids.{0}} (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (i : StackInGroupoids.Hom Y X) (k : StackInGroupoids.Hom T Y)
    {G : DifferentialStackModules X} (f : M ⟶ G)
    (V : FrameSchemeChart Y) (W : FrameSchemeChart T)
    (s : (sectionPairPresheaf k V.obj hY hT).obj (op W.obj))
    (x : ((dmModulePullback i hX hY).obj M).val.obj (op V.obj)) :
    frameSectionIterated hX hY hT i k G V W s (((dmModulePullback i hX hY).map f).val.app (op V.obj) x) =
    ((dmModulePullback (k.vcomp i) hX hT).map f).val.app (op W.obj)
      (frameSectionIterated hX hY hT i k M V W s x) := by
  unfold frameSectionIterated
  rw [etaleSectionPullbackPub_naturality_pub]
  exact ConcreteCategory.congr_hom (congrArg (fun g => (SheafOfModules.Hom.val g).app
    (op W.obj)) ((dmModulePullbackComp k i hT hY hX).hom.naturality f))
    (etaleSectionPullbackPub k hY hT _ V.obj W.obj s x)

set_option backward.isDefEq.respectTransparency false in
/-- In tensor coordinates chart restriction acts on the function factor by the corresponding lift. -/
theorem frameTensorCoordinatesRestrict :
    ∀ {Y : StackInGroupoids.{0}} (hY : IsDeligneMumford Y) (i : StackInGroupoids.Hom Y X)
    (V W : FrameSchemeChart Y) (hv : frameHasSectionPair hX hY i V)
    (hw : frameHasSectionPair hX hY i W) (f : W.obj ⟶ V.obj)
    (u : F.W along(W,i) ⟶ F.W along(V,i)) (hm : IsModHom H.X u),
    FrameChartLift F i W V f u →
    letI := A.alg along(V,i)
    letI := A.alg along(W,i)
    ∀ Z x, D.E hY i W hw Z (((dmModulePullback i hX hY).obj (N.obj Z)).val.map f.op x) =
      (A.map u hm).toLinearMap.lTensor Z (D.E hY i V hv Z x) := by
  intro Y hY i V W hv hw f u hm hu
  let := A.alg along(V,i)
  let := A.alg along(W,i)
  intro Z
  refine frameTensorBasisExt (D.b Z) ((D.P hY i).E V hv) (D.E hY i V hv Z)
    _ (D.basis hY i V hv Z) _ ?_ ?_ ?_
  · rw [map_zero,map_zero,map_zero,map_zero]
  · intro x y hx hy
    rw [map_add,map_add,hx,hy,map_add,map_add]
  · intro j x
    rw [← PresheafOfModules.naturality_apply,D.basis,D.basis,
      (D.P hY i).restrict V hv W hw f u hu,LinearMap.lTensor_tmul]
    exact congrArg (fun a => D.b Z j ⊗ₜ[ℂ] a) (A.app u hm _).symm

set_option backward.isDefEq.respectTransparency false in
/-- In tensor coordinates successive pullback along a section pair acts on the function factor by the corresponding lift. -/
theorem frameTensorCoordinatesIterated (hM : M.IsQuasicoherent) :
    ∀ {Y T : StackInGroupoids.{0}} (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (i : StackInGroupoids.Hom Y X) (k : StackInGroupoids.Hom T Y)
    (V : FrameSchemeChart Y) (W : FrameSchemeChart T) (hv : frameHasSectionPair hX hY i V)
    (hw : frameHasSectionPair hX hT (k.vcomp i) W)
    (s : (sectionPairPresheaf k V.obj hY hT).obj (op W.obj))
    (u : F.W along(W,k.vcomp i) ⟶ F.W along(V,i)) (hm : IsModHom H.X u),
    FrameCompositeLift F hY hT k i V W s u →
    u.left ≫ (F.π along(V,i)).left = (F.π along(W,k.vcomp i)).left ≫ framePairMap hY hT k V W s →
    letI := A.alg along(V,i)
    letI := A.alg along(W,k.vcomp i)
    ∀ Z x, D.E hT (k.vcomp i) W hw Z (frameSectionIterated hX hY hT i k (N.obj Z) V W s x) =
      (A.map u hm).toLinearMap.lTensor Z (D.E hY i V hv Z x) := by
  intro Y T hY hT i k V W hv hw s u hm hu ho
  let := A.alg along(V,i)
  let := A.alg along(W,k.vcomp i)
  intro Z
  let v := AddMonoidHom.mk' (frameSectionIterated hX hY hT i k (N.obj Z) V W s)
    (frameSectionIteratedAdd hX hY hT i k (N.obj Z) V W s)
  change ∀ x, D.E hT (k.vcomp i) W hw Z (v x) = _
  refine frameTensorBasisExt (D.b Z) ((D.P hY i).E V hv) (D.E hY i V hv Z)
    _ (D.basis hY i V hv Z) _ ?_ ?_ ?_
  · rw [map_zero,map_zero,map_zero,map_zero]
  · intro x y hx hy
    rw [map_add,map_add,hx,hy,map_add,map_add]
  · intro j x
    change D.E hT (k.vcomp i) W hw Z (frameSectionIterated hX hY hT i k (N.obj Z) V W s
      (((dmModulePullback i hX hY).map (Sigma.ι (fun _ : D.I Z => M) j ≫ (D.l Z).hom)).val.app
        (op V.obj) x)) = _
    rw [frameSectionIteratedNatural,D.basis,D.basis,
      framePullCoordinatesIterated hX hY hT i k hM (D.P hY i) (D.P hT (k.vcomp i))
        V W hv hw s u hu ho,LinearMap.lTensor_tmul]
    exact congrArg (fun a => D.b Z j ⊗ₜ[ℂ] a) (A.app u hm _).symm

end HodgeAtoms
