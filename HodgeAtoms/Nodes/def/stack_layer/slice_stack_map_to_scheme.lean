module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre

public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_to_of_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullObj_g
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.g_eq_of_hom
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {S : Scheme.{u}} {X : FppfSliceStack S} {V : Over S}
  (e : X.val ⟶ Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V))

set_option quotPrecheck false in
local notation "Base" => StackOver.ofSlice X.val X.property.1 X.property.2
set_option quotPrecheck false in
local notation "Target" => StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj V)

/-- Let `S : Scheme.{u}`, `X : FppfSliceStack S` (a stack in groupoids on the fppf
site `Sch/S = Over S`, fibre objects in universe `u + 1`, fibre morphisms in universe
`u`), `V : Over S`, and `e : X.val ⟶ Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V)`
(the discrete represented stack `h_V` on `Sch/S`). There is a unique morphism of
stacks over `S` from the slice extension `StackOver.ofSlice X.val X.property.1
X.property.2` to `StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj V)`, the
stack over `S` represented by `V`, whose value on every slice object `(U.hom, x)`
over `U.left`, for `U : Over S` and `x : X.val.obj ⟨op U⟩`, is HEq-equal in
`ULift.{u + 1} (Discrete (U.left ⟶ V.left))` to the underlying scheme morphism
`U.left ⟶ V.left` of `e_U(x)`, i.e. `(((e.app ⟨op U⟩).toFunctor.obj x).down.as :
U ⟶ V).left`. -/
theorem sliceStackMapToScheme_existsUnique :
    ∃! f : StackOver.Hom Base Target,
      ∀ (U : Over S) (x : X.val.obj ⟨op U⟩),
        HEq ((f.left.app ⟨op U.left⟩).toFunctor.obj ((inclFibre (F := X.val) U.left U.hom).obj x))
          (ULift.up (Discrete.mk (((e.app ⟨op U⟩).toFunctor.obj x).down.as : U ⟶ V).left) :
            ULift.{u + 1} (Discrete (U.left ⟶ V.left))) := by
  let gfun : ∀ a : LocallyDiscrete Scheme.{u}ᵒᵖ, (sliceExtension X.val).obj a →
      (yoneda.obj V.left).obj a.as :=
    fun a x =>
      let y : (totalProj X.val).Fiber a.as.unop := x
      let ga := SliceExtension.g y
      let xf : X.val.obj ⟨op (Over.mk ga)⟩ := (SliceExtension.base_eq y).symm ▸ y.1.fiber
      (((e.app ⟨op (Over.mk ga)⟩).toFunctor.obj xf).down.as : Over.mk ga ⟶ V).left
  have hmap_mk : ∀ {T : Scheme.{u}} {g : T ⟶ S} (u u' : X.val.obj ⟨op (Over.mk g)⟩),
      ((inclFibre (F := X.val) T g).obj u ⟶ (inclFibre (F := X.val) T g).obj u') →
      (((e.app ⟨op (Over.mk g)⟩).toFunctor.obj u).down.as : Over.mk g ⟶ V).left =
        (((e.app ⟨op (Over.mk g)⟩).toFunctor.obj u').down.as : Over.mk g ⟶ V).left := by
    intro T g u u' ψ
    obtain ⟨ψ0, _hψ0⟩ := (inclFibre (F := X.val) T g).map_surjective ψ
    exact congrArg (fun t : Over.mk g ⟶ V => t.left) (((e.app ⟨op (Over.mk g)⟩).toFunctor.map ψ0).1)
  have cast_left : ∀ {T : Scheme.{u}} {g₁ g₂ : T ⟶ S} (h : g₁ = g₂)
      (u : X.val.obj ⟨op (Over.mk g₁)⟩),
      (((e.app ⟨op (Over.mk g₂)⟩).toFunctor.obj (h ▸ u)).down.as : Over.mk g₂ ⟶ V).left =
        (((e.app ⟨op (Over.mk g₁)⟩).toFunctor.obj u).down.as : Over.mk g₁ ⟶ V).left := by
    intro T g₁ g₂ h u
    subst h
    rfl
  have hmap : ∀ (a : LocallyDiscrete Scheme.{u}ᵒᵖ) (x x' : (sliceExtension X.val).obj a),
      (x ⟶ x') → gfun a x = gfun a x' := by
    intro a x x' φ
    let y : (totalProj X.val).Fiber a.as.unop := x
    let y' : (totalProj X.val).Fiber a.as.unop := x'
    let ga := SliceExtension.g y
    let gb := SliceExtension.g y'
    let xf : X.val.obj ⟨op (Over.mk ga)⟩ := (SliceExtension.base_eq y).symm ▸ y.1.fiber
    let xf' : X.val.obj ⟨op (Over.mk gb)⟩ := (SliceExtension.base_eq y').symm ▸ y'.1.fiber
    have hgg : ga = gb := SliceExtension.g_eq_of_hom φ
    have hy : (inclFibre (F := X.val) a.as.unop ga).obj xf = y :=
      SliceExtension.mk_eta y
    have hy' : (inclFibre (F := X.val) a.as.unop ga).obj (hgg.symm ▸ xf') = y' :=
      SliceExtension.mk_eta' y' hgg.symm
    have φ' : (inclFibre (F := X.val) a.as.unop ga).obj xf ⟶
        (inclFibre (F := X.val) a.as.unop ga).obj (hgg.symm ▸ xf') := by
      rw [hy, hy']
      exact φ
    exact (hmap_mk xf (hgg.symm ▸ xf') φ').trans (cast_left hgg.symm xf')
  have hnat_mk : ∀ {T T' : Scheme.{u}} (h : T' ⟶ T) {g : T ⟶ S}
      (u : X.val.obj ⟨op (Over.mk g)⟩),
      ((((e.app ⟨op (Over.mk (h ≫ g))⟩).toFunctor.obj
          ((X.val.map (Over.homMk h rfl : Over.mk (h ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.obj
            u)).down.as : Over.mk (h ≫ g) ⟶ V).left) =
        h ≫ (((e.app ⟨op (Over.mk g)⟩).toFunctor.obj u).down.as : Over.mk g ⟶ V).left := by
    intro T T' h g u
    exact congrArg (fun t : Over.mk (h ≫ g) ⟶ V => t.left)
      (((e.naturality (Over.homMk h rfl : Over.mk (h ≫ g) ⟶ Over.mk g).op.toLoc).hom.toNatTrans.app
        u).1)
  have hnat : ∀ {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : a ⟶ b)
      (x : (sliceExtension X.val).obj a),
      gfun b (((sliceExtension X.val).map f).toFunctor.obj x) =
        (yoneda.obj V.left).map f.as (gfun a x) := by
    intro a b f x
    let y : (totalProj X.val).Fiber a.as.unop := x
    let ga := SliceExtension.g y
    let xf : X.val.obj ⟨op (Over.mk ga)⟩ := (SliceExtension.base_eq y).symm ▸ y.1.fiber
    let h : b.as.unop ⟶ a.as.unop := f.as.unop
    have hmapobj : ((sliceExtension X.val).map f).toFunctor.obj x =
        (SliceExtension.pull h).obj y :=
      sliceExtension_map_obj h y
    have hg1 : gfun b (((sliceExtension X.val).map f).toFunctor.obj x) =
        ((((e.app ⟨op (Over.mk (h ≫ ga))⟩).toFunctor.obj
            ((X.val.map (Over.homMk h rfl : Over.mk (h ≫ ga) ⟶ Over.mk ga).op.toLoc).toFunctor.obj
              xf)).down.as : Over.mk (h ≫ ga) ⟶ V).left) := by
      rw [hmapobj, ← SliceExtension.mk_eta y]
      rfl
    have hg2 : (yoneda.obj V.left).map f.as (gfun a x) =
        h ≫ (((e.app ⟨op (Over.mk ga)⟩).toFunctor.obj xf).down.as :
          Over.mk ga ⟶ V).left :=
      rfl
    rw [hg1, hg2]
    exact hnat_mk h xf
  let η : (sliceExtension X.val).StrongTrans
      (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V.left)) :=
    strongTransToOfPresheaf gfun hmap hnat
  have hηapp : ∀ (a : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : (sliceExtension X.val).obj a),
      (((η.app a).toFunctor.obj x).down.as) = gfun a x :=
    fun a x => strongTransToOfPresheaf_obj gfun hmap hnat a x
  let cand : StackOver.Hom Base Target := StackOver.Hom.mk' η (by
    intro T x
    show (((η.app (.mk (op T))).toFunctor.obj x).down.as) ≫ V.hom =
      SliceExtension.g (show (totalProj X.val).Fiber T from x)
    exact (congrArg (· ≫ V.hom) (hηapp (.mk (op T)) x)).trans (Over.w _))
  refine ⟨cand, ?_, ?_⟩
  · intro U u
    show HEq ((η.app ⟨op U.left⟩).toFunctor.obj ((inclFibre (F := X.val) U.left U.hom).obj u))
      (ULift.up (Discrete.mk (((e.app ⟨op U⟩).toFunctor.obj u).down.as : U ⟶ V).left) :
        ULift.{u + 1} (Discrete (U.left ⟶ V.left)))
    have hobj : (η.app ⟨op U.left⟩).toFunctor.obj ((inclFibre (F := X.val) U.left U.hom).obj u) =
        (ULift.up (Discrete.mk (((e.app ⟨op U⟩).toFunctor.obj u).down.as : U ⟶ V).left) :
          ULift.{u + 1} (Discrete (U.left ⟶ V.left))) := by
      apply ULift.ext
      apply Discrete.ext
      exact hηapp _ _
    rw [hobj]
    exact HEq.refl _
  · intro f hf
    apply CategoryTheory.Over.OverMorphism.ext
    show f.left = η
    apply strongTrans_ofPresheaf_ext
    intro a x
    show (((f.left.app a).toFunctor.obj x).down.as) =
      (((η.app a).toFunctor.obj x).down.as)
    let y : (totalProj X.val).Fiber a.as.unop := x
    let ga := SliceExtension.g y
    let xf : X.val.obj ⟨op (Over.mk ga)⟩ := (SliceExtension.base_eq y).symm ▸ y.1.fiber
    have hy : (inclFibre (F := X.val) a.as.unop ga).obj xf = x :=
      SliceExtension.mk_eta y
    have hz : ((f.left.app a).toFunctor.obj x).down.as = gfun a x := by
      rw [← hy]
      exact congrArg (fun z : ULift.{u + 1} (Discrete (a.as.unop ⟶ V.left)) => z.down.as)
        (eq_of_heq (hf (Over.mk ga) xf))
    exact hz.trans (hηapp a x).symm

/-- Realize the slice evaluation map as a morphism to the represented
algebraic space over the base. -/
@[blueprint "slice_stack_map_to_scheme"]
def sliceStackMapToScheme :
    {f : StackOver.Hom Base Target //
      ∀ (U : Over S) (x : X.val.obj ⟨op U⟩),
        HEq ((f.left.app ⟨op U.left⟩).toFunctor.obj ((inclFibre (F := X.val) U.left U.hom).obj x))
          (ULift.up (Discrete.mk (((e.app ⟨op U⟩).toFunctor.obj x).down.as : U ⟶ V).left) :
            ULift.{u + 1} (Discrete (U.left ⟶ V.left)))} :=
  let h := (sliceStackMapToScheme_existsUnique e).exists
  ⟨h.choose, h.choose_spec⟩

end HodgeAtoms.Stack
