module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.quotient_stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.isom_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.isom_representable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.points_fibre_product

/-!
# A point of the classifying stack of a flat group scheme is flat

Let `G` be a flat affine group scheme over `S`, acting on `P` with `P ⟶ S` an isomorphism. Every
`S`-morphism `S ⟶ [P/G]` is representable by flat morphisms: its fibre product with a map from a
scheme `T` is the scheme of isomorphisms between the two torsor objects.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- A map from a scheme `U` to `[P/G]`, for `G` flat and affine over `S` and `P ⟶ S` an
isomorphism, is representable with flat projections when its structure map `U ⟶ S` is flat. -/
private theorem quotientStackOver_point_isRepresentableFlat {S U : Scheme.{u}}
    (G P : Over S) [GrpObj G] [ModObj G P] [IsAffineHom G.hom] [Flat G.hom] [IsIso P.hom]
    (x : (schemeStack U).toSchPseudofunctor ⟶ (quotientStackOver G P).X.toSchPseudofunctor)
    (hx : Flat (SliceExtension.g (F := quotientSlice G P) ((x.app ⟨op U⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)))) :
    IsRepresentableWith (HoldsViaSome @Flat) x := by
  refine ⟨(schemeStack U).isGroupoid, (quotientStackOver G P).X.isGroupoid, fun T t => ?_⟩
  let xU := (x.app ⟨op U⟩).toFunctor.obj
    (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)
  let sU : U ⟶ S := SliceExtension.g (F := quotientSlice G P) xU
  let x0 : QuotientStackObj G P (Over.mk sU) :=
    (SliceExtension.base_eq (F := quotientSlice G P) xU).symm ▸ xU.1.fiber
  let yV := (t.app ⟨op T⟩).toFunctor.obj
    (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)
  let sV : T ⟶ S := SliceExtension.g (F := quotientSlice G P) yV
  let y0 : QuotientStackObj G P (Over.mk sV) :=
    (SliceExtension.base_eq (F := quotientSlice G P) yV).symm ▸ yV.1.fiber
  have hE : IsPullback (pullback.fst sU sV) (pullback.snd sU sV) sU sV :=
    IsPullback.of_hasPullback _ _
  have hsnd : Flat (pullback.snd sU sV) :=
    MorphismProperty.of_isPullback (P := (@Flat : MorphismProperty Scheme.{u})) hE hx
  obtain ⟨W, -, ⟨i⟩⟩ := quotientSlice_isom_isAffineRepresentable G P
    (Over.mk (pullback.fst sU sV ≫ sU))
    (QuotientStack.pullbackObj
      (Over.homMk (U := Over.mk (pullback.fst sU sV ≫ sU)) (V := Over.mk sU)
        (pullback.fst sU sV) rfl) x0)
    (QuotientStack.pullbackObj
      (Over.homMk (U := Over.mk (pullback.fst sU sV ≫ sU)) (V := Over.mk sV)
        (pullback.snd sU sV) hE.w.symm) y0)
  obtain ⟨R, e, -, h₂⟩ := quotientSlice_points_fibreProduct G P x t _ _ hE W i
  have hW : Flat W.hom := quotientSlice_isom_isFlat G P _ _ _ W i
  refine ⟨R, ⟨W.left, e.inv, (EtaleAtlas.of_isIso (𝟙 _)).comp_iso e.symm⟩, ?_⟩
  have h₃ : yoneda.preimage (e.inv ≫ R.toBase) = W.hom ≫ pullback.snd sU sV :=
    yoneda.map_injective ((yoneda.map_preimage _).trans h₂)
  change Flat (yoneda.preimage (e.inv ≫ R.toBase))
  rw [h₃]
  infer_instance

/-- For a flat affine group scheme `G` over `S` and `P ⟶ S` an isomorphism, every `S`-morphism
from the stack of `P` to `[P/G]` is representable by algebraic spaces with flat projections. -/
@[blueprint "quotient_stack_base_point_flat_representable"]
theorem quotientStackOver_basePoint_isRepresentableFlat {S : Scheme.{u}} (G P : Over S)
    [GrpObj G] [ModObj G P] [IsAffineHom G.hom] [Flat G.hom] [IsIso P.hom]
    (e : StackOver.Hom (schemeOverStack P) (quotientStackOver G P)) :
    IsRepresentableWith (HoldsViaSome @Flat) e.left := by
  refine quotientStackOver_point_isRepresentableFlat G P e.left ?_
  let pt : (schemeStack P.left).toSchPseudofunctor.obj ⟨op P.left⟩ :=
    (show ULift.{u + 1} (Discrete (P.left ⟶ P.left)) from ⟨⟨𝟙 P.left⟩⟩)
  have h := congrArg (fun t => (t.app ⟨op P.left⟩).toFunctor.obj pt) (Over.w e)
  have hg : SliceExtension.g (F := quotientSlice G P)
      ((e.left.app ⟨op P.left⟩).toFunctor.obj pt) = 𝟙 P.left ≫ P.hom :=
    congrArg (fun z : ULift.{u + 1} (Discrete (P.left ⟶ S)) => z.down.as) h
  change Flat (SliceExtension.g (F := quotientSlice G P)
      ((e.left.app ⟨op P.left⟩).toFunctor.obj pt))
  rw [hg]
  infer_instance

end HodgeAtoms.Stack
