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

variable {F} {M : DifferentialStackModules X} (A : FrameTestAlgebra F)
    (C : FrameAtlasCoordinates F M) (hX : IsDeligneMumford X)

set_option backward.isDefEq.respectTransparency false in
/-- Coordinates for tensor copies of the atlas module pulled to a test chart. They use one global basis per vector space and intertwine scalars, linear maps and the coaction. -/
structure FrameTensorCoordinates
    (N : ModuleCat.{0} ℂ ⥤ DifferentialStackModules X)
    (δ : N ⟶ tensorRight (ModuleCat.of ℂ A.K) ⋙ N) where
  I : ModuleCat.{0} ℂ → Type
  b : ∀ Z, Module.Basis (I Z) ℂ Z
  l : ∀ Z, (∐ fun _ : I Z => M) ≅ N.obj Z
  P : ∀ {Y : StackInGroupoids.{0}} (hY : IsDeligneMumford Y) (i : StackInGroupoids.Hom Y X),
    FramePullCoordinates C hX hY i
  E : ∀ {Y : StackInGroupoids.{0}} (hY : IsDeligneMumford Y) (i : StackInGroupoids.Hom Y X)
    (W : FrameSchemeChart Y), frameHasSectionPair hX hY i W → ∀ Z : ModuleCat.{0} ℂ,
    letI := A.alg along(W,i)
    ((dmModulePullback i hX hY).obj (N.obj Z)).val.obj (op W.obj) ≃+
      (Z ⊗[ℂ] Γ((F.W along(W,i)).left, ⊤))
  basis : ∀ {Y : StackInGroupoids.{0}} (hY : IsDeligneMumford Y) (i : StackInGroupoids.Hom Y X)
    (W : FrameSchemeChart Y) (h : frameHasSectionPair hX hY i W),
    letI := A.alg along(W,i)
    let L := dmModulePullback i hX hY
    ∀ Z k x, E hY i W h Z ((L.map (Sigma.ι (fun _ : I Z => M) k ≫ (l Z).hom)).val.app
      (op W.obj) x) = b Z k ⊗ₜ[ℂ] (P hY i).E W h x
  smul : ∀ {Y : StackInGroupoids.{0}} (hY : IsDeligneMumford Y) (i : StackInGroupoids.Hom Y X)
    (W : FrameSchemeChart Y) (h : frameHasSectionPair hX hY i W),
    letI := A.alg along(W,i)
    ∀ Z c x, E hY i W h Z (chartRingSection Y W.obj c • x) =
      (LinearMap.mulLeft ℂ ((F.π along(W,i)).left.appTop.hom (frameChartEvaluation W c))).lTensor Z
        (E hY i W h Z x)
  map : ∀ {Y : StackInGroupoids.{0}} (hY : IsDeligneMumford Y) (i : StackInGroupoids.Hom Y X)
    (W : FrameSchemeChart Y) (h : frameHasSectionPair hX hY i W),
    letI := A.alg along(W,i)
    let L := dmModulePullback i hX hY
    ∀ Z Z' (f : Z ⟶ Z') x, E hY i W h Z' ((L.map (N.map f)).val.app (op W.obj) x) =
      f.hom.rTensor _ (E hY i W h Z x)
  delta : ∀ {Y : StackInGroupoids.{0}} (hY : IsDeligneMumford Y) (i : StackInGroupoids.Hom Y X)
    (W : FrameSchemeChart Y) (h : frameHasSectionPair hX hY i W),
    letI := A.alg along(W,i)
    let L := dmModulePullback i hX hY
    ∀ Z x, E hY i W h ((tensorRight (ModuleCat.of ℂ A.K)).obj Z)
      ((L.map (δ.app Z)).val.app (op W.obj) x) =
      (TensorProduct.assoc ℂ Z A.K _).symm ((A.θ along(W,i)).toLinearMap.lTensor Z
        (E hY i W h Z x))

set_option backward.isDefEq.respectTransparency false in
/-- Pullback of the chart tensor family has simultaneous coordinates by extension from a section pair and the equivariance of its lift. -/
theorem frameTensorCoordinatesExist
    (q : StackInGroupoids.Hom X (schemeStack SpecC)) (hM : M.IsQuasicoherent)
    (n : FrameChartTensorData (frameChartAlgebraOfTests A C)) :
    ∃ δ : n.N ⟶ tensorRight (ModuleCat.of ℂ A.K) ⋙ n.N, HEq δ n.δ ∧
      Nonempty (FrameTensorCoordinates A C hX n.N δ) := by
  refine ⟨n.δ,HEq.rfl,?_⟩
  classical
  have := frameSchemeChartsDense X
  have hu (V : FrameSchemeChart X) := etaleObject_isQuasiCompactObject_of_compactScheme
    X hX V.obj V.U inferInstance (Iso.refl _)
  choose I l b hl using frameTensorCoproductIso hu (frameChartAlgebraOfTests A C) n
  let P := fun (Y : StackInGroupoids.{0}) (hY : IsDeligneMumford Y) (i : StackInGroupoids.Hom Y X) =>
    Classical.choice (framePullCoordinatesExist C hX hY i q hM)
  have aux (Y : StackInGroupoids.{0}) (hY : IsDeligneMumford Y) (i : StackInGroupoids.Hom Y X)
      (W : FrameSchemeChart Y) (h : frameHasSectionPair hX hY i W) :
    letI := A.alg along(W,i)
    let L := dmModulePullback i hX hY
    let R := Γ((F.W along(W,i)).left, ⊤)
    ∃ e : ∀ Z, (L.obj (n.N.obj Z)).val.obj (op W.obj) ≃+ (Z ⊗[ℂ] R),
      (∀ Z k x, e Z ((L.map (Sigma.ι (fun _ : I Z => M) k ≫ (l Z).hom)).val.app
        (op W.obj) x) = b Z k ⊗ₜ[ℂ] (P Y hY i).E W h x) ∧
      (∀ Z c x, e Z (chartRingSection Y W.obj c • x) =
        (LinearMap.mulLeft ℂ ((F.π along(W,i)).left.appTop.hom (frameChartEvaluation W c))).lTensor Z (e Z x)) ∧
      (∀ Z Z' (f : Z ⟶ Z') x, e Z' ((L.map (n.N.map f)).val.app (op W.obj) x) =
        f.hom.rTensor R (e Z x)) ∧
      ∀ Z x, e ((tensorRight (ModuleCat.of ℂ A.K)).obj Z)
        ((L.map (n.δ.app Z)).val.app (op W.obj) x) =
        (TensorProduct.assoc ℂ Z A.K R).symm ((A.θ along(W,i)).toLinearMap.lTensor Z (e Z x)) := by
    obtain ⟨V,⟨s⟩⟩ := (show ∃ V : FrameSchemeChart X,
      Nonempty ((sectionPairPresheaf i V.obj hX hY).obj (op W.obj)) from h)
    obtain ⟨f,_,hm,hf⟩ := framePairLiftExists F hX hY i V W s
    have hw := etaleObject_isQuasiCompactObject_of_compactScheme Y hY W.obj W.U inferInstance (Iso.refl _)
    let := A.alg along(W,i)
    exact frameTensorPullbackFormula hX hY i hM (frameChartAlgebraOfTests A C) n I b l hl W hw V s
      ((P Y hY i).E W h) ((F.π along(W,i)).left.appTop.hom.comp (frameChartEvaluation W).toRingHom)
      ((P Y hY i).smul W h) (A.θ along(W,i)) (fun c => A.invariant along(W,i) (frameChartEvaluation W c))
      (A.map f hm) (fun x => ((P Y hY i).gen W h V s f hf x).trans (A.app f hm _).symm)
      (A.natural f hm)
  choose E hb hs hn hd using aux
  exact ⟨I,b,l,fun {Y} => P Y,fun {Y} => E Y,fun {Y} => hb Y,fun {Y} => hs Y,
    fun {Y} => hn Y,fun {Y} => hd Y⟩

end HodgeAtoms
