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
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.affine_pullback_sections.chart_sections_of_basis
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


variable {F} {M : DifferentialStackModules X} {A : FrameTestAlgebra F}
    {C : FrameAtlasCoordinates F M} {hX : IsDeligneMumford X}
    {N : ModuleCat.{0} ℂ ⥤ DifferentialStackModules X}
    {δ : N ⟶ tensorRight (ModuleCat.of ℂ A.K) ⋙ N}
    (D : FrameTensorCoordinates A C hX N δ)

set_option backward.isDefEq.respectTransparency false in
/-- A commutative square of equivariant test maps induces a commutative square on tensors of functions. -/
theorem frameTensorCellSquare (A : FrameTestAlgebra F)
    {i j k l : FrameAffineTest X}
    (u : F.W i ⟶ F.W j) (v : F.W j ⟶ F.W l) (w : F.W i ⟶ F.W k) (r : F.W k ⟶ F.W l)
    (hu : IsModHom H.X u) (hv : IsModHom H.X v) (hw : IsModHom H.X w) (hr : IsModHom H.X r)
    (h : u ≫ v = w ≫ r) (Z : ModuleCat.{0} ℂ) :
    letI := A.alg i
    letI := A.alg j
    letI := A.alg k
    letI := A.alg l
    ∀ x, (A.map u hu).toLinearMap.lTensor Z ((A.map v hv).toLinearMap.lTensor Z x) =
      (A.map w hw).toLinearMap.lTensor Z ((A.map r hr).toLinearMap.lTensor Z x) := by
  let _ := A.alg i
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul z a =>
    simp only [LinearMap.lTensor_tmul,AlgHom.toLinearMap_apply,A.app]
    have e := congrArg (fun f : F.W i ⟶ F.W l => f.left.appTop) h
    simp only [Over.comp_left,Scheme.Hom.comp_appTop] at e
    exact congrArg (fun b => z ⊗ₜ[ℂ] b) (ConcreteCategory.congr_hom e a)

set_option backward.isDefEq.respectTransparency false in
/-- Tensor coordinates compatible with restriction and iteration turn the equivariant cell changes into transport on sections, natural in the tensor factor and preserving the coaction. -/
theorem frameTensorTransportExists (c : FrameCellChange F)
    (hr : ∀ {Y : StackInGroupoids.{0}} (hY : IsDeligneMumford Y) (i : StackInGroupoids.Hom Y X)
    (V W : FrameSchemeChart Y) (hv : frameHasSectionPair hX hY i V)
    (hw : frameHasSectionPair hX hY i W) (f : W.obj ⟶ V.obj)
    (u : F.W along(W,i) ⟶ F.W along(V,i)) (hm : IsModHom H.X u),
    FrameChartLift F i W V f u →
    letI := A.alg along(V,i)
    letI := A.alg along(W,i)
    ∀ Z x, D.E hY i W hw Z (((dmModulePullback i hX hY).obj (N.obj Z)).val.map f.op x) =
      (A.map u hm).toLinearMap.lTensor Z (D.E hY i V hv Z x))
    (ht : ∀ {Y T : StackInGroupoids.{0}} (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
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
      (A.map u hm).toLinearMap.lTensor Z (D.E hY i V hv Z x)) :
    ∃ b : ∀ Z, FrameSectionTransport hX z (N.obj Z),
      (∀ {Z Z'} (g : Z ⟶ Z'), FrameSectionTransportMorphism (b Z) (b Z') (N.map g)) ∧
      ∀ Z, FrameSectionTransportMorphism (b Z) (b ((tensorRight (ModuleCat.of ℂ A.K)).obj Z)) (δ.app Z) := by
  let _ := A.alg
  let m (Z : ModuleCat.{0} ℂ) {Y : StackInGroupoids.{0}} (hY : IsDeligneMumford Y)
      (i j : StackInGroupoids.Hom Y X)
      (α : Quiver.Hom (V := Y.toSchPseudofunctor ⟶ B) (i.vcomp z) (j.vcomp z))
      (V : FrameSchemeChart Y) (hi : frameHasSectionPair hX hY i V)
      (hj : frameHasSectionPair hX hY j V) :=
    (D.E hY i V hi Z).symm.toAddMonoidHom.comp
      (((A.map (c.map i j α V) (c.equivariant i j α V)).toLinearMap.lTensor Z).toAddMonoidHom.comp
        (D.E hY j V hj Z).toAddMonoidHom)
  have hm (Z : ModuleCat.{0} ℂ) {Y : StackInGroupoids.{0}} (hY : IsDeligneMumford Y)
      (i j : StackInGroupoids.Hom Y X)
      (α : Quiver.Hom (V := Y.toSchPseudofunctor ⟶ B) (i.vcomp z) (j.vcomp z))
      (V : FrameSchemeChart Y) (hi : frameHasSectionPair hX hY i V)
      (hj : frameHasSectionPair hX hY j V) (x) :
      D.E hY i V hi Z (m Z hY i j α V hi hj x) =
        (A.map (c.map i j α V) (c.equivariant i j α V)).toLinearMap.lTensor Z
          (D.E hY j V hj Z x) :=
    (D.E hY i V hi Z).apply_symm_apply _
  have ex (Z : ModuleCat.{0} ℂ) : ∃ b : FrameSectionTransport hX z (N.obj Z),
      ∀ {Y : StackInGroupoids.{0}} (hY : IsDeligneMumford Y)
        (i j : StackInGroupoids.Hom Y X)
        (α : Quiver.Hom (V := Y.toSchPseudofunctor ⟶ B) (i.vcomp z) (j.vcomp z))
        (V : FrameSchemeChart Y) (hi : frameHasSectionPair hX hY i V)
        (hj : frameHasSectionPair hX hY j V), b.map hY i j α V hi hj = m Z hY i j α V hi hj := by
    refine ⟨⟨@m Z,?_,?_,?_,?_,?_⟩,fun _ _ _ _ _ _ _ => rfl⟩
    · intro Y hY i j α V hi hj W hi' hj' f x
      obtain ⟨u,_,hu,hui⟩ := frameChartLiftExists F i W V f
      obtain ⟨v,_,hv,hvj⟩ := frameChartLiftExists F j W V f
      apply (D.E hY i W hi' Z).injective
      rw [hm,hr hY j V W hj hj' f v hv hvj,hr hY i V W hi hi' f u hu hui,hm]
      exact frameTensorCellSquare A _ v u _ (c.equivariant i j α W) hv hu
        (c.equivariant i j α V) (c.restrict i j α V W f u v hui hvj) Z _
    · intro Y hY i j α V hi hj r x
      obtain ⟨a,rfl⟩ := (chartRingSection_bijective Y V.obj).surjective r
      apply (D.E hY i V hi Z).injective
      rw [hm,D.smul,D.smul,hm]
      induction D.E hY j V hj Z x using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add,hx,hy]
      | tmul z b =>
        simp only [LinearMap.lTensor_tmul,LinearMap.mulLeft_apply,AlgHom.toLinearMap_apply,map_mul,A.app]
        have h := congrArg Scheme.Hom.appTop (c.over i j α V)
        rw [Scheme.Hom.comp_appTop] at h
        exact congrArg (fun a' => z ⊗ₜ[ℂ] (a' * (c.map i j α V).left.appTop.hom b))
          (ConcreteCategory.congr_hom h (frameChartEvaluation V a))
    · intro Y hY i V hi x
      apply (D.E hY i V hi Z).injective
      rw [hm]
      induction D.E hY i V hi Z x using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add,hx,hy]
      | tmul z b =>
        simp only [LinearMap.lTensor_tmul,AlgHom.toLinearMap_apply,A.app,c.id,Over.id_left,
          Scheme.Hom.id_appTop]
        rfl
    · intro Y hY i j k α β V hi hj hk x
      apply (D.E hY i V hi Z).injective
      rw [hm,hm,hm]
      induction D.E hY k V hk Z x using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add,hx,hy]
      | tmul z b =>
        simp only [LinearMap.lTensor_tmul,AlgHom.toLinearMap_apply,A.app,c.comp,Over.comp_left,
          Scheme.Hom.comp_appTop]
        rfl
    · intro Y T hY hT s i j α V hi hj W hi' hj' t x
      obtain ⟨u,pu,hu,hui⟩ := frameCompositeLiftExists F hY hT s i V W t
      obtain ⟨v,pv,hv,hvj⟩ := frameCompositeLiftExists F hY hT s j V W t
      apply (D.E hT (s.vcomp i) W hi' Z).injective
      rw [hm,ht hY hT i s V W hi hi' t u hu hui pu.w,hm,ht hY hT j s V W hj hj' t v hv hvj pv.w]
      exact (frameTensorCellSquare A _ v u _ (c.equivariant _ _ _ W) hv hu
        (c.equivariant i j α V) (c.pull hY hT s i j α V W t u v hui hvj) Z _).symm
  choose b hb using ex
  refine ⟨b,?_,?_⟩
  · intro Z Z' g Y hY i j α V hi hj x
    apply (D.E hY i V hi Z').injective
    rw [hb,hb,hm,D.map,D.map,hm]
    induction D.E hY j V hj Z x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul z a => simp
  · intro Z Y hY i j α V hi hj x
    apply (D.E hY i V hi ((tensorRight (ModuleCat.of ℂ A.K)).obj Z)).injective
    rw [hb,hb,hm]
    erw [D.delta hY j V hj Z x,D.delta hY i V hi Z (m Z hY i j α V hi hj x),hm]
    exact frameTensorCoactChange _ _ _ (A.natural (c.map i j α V) (c.equivariant i j α V)) _

end HodgeAtoms
