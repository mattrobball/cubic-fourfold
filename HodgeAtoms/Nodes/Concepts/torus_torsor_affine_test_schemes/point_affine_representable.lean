module

public meta import HodgeAtoms.Blueprint.Attr
import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.quotient_stack_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.isom_representable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.points_fibre_product

/-!
# A point of a quotient stack is representable by affine schemes

Let `G` be an affine group scheme over an affine scheme `S`, acting on a separated scheme `P`.
Every map from an affine scheme to `[P/G]` is representable by affine morphisms: its fibre product
with a map from a scheme `T` is the scheme of isomorphisms between the two torsor objects.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

universe u

/-- A map from an affine scheme to the quotient `[P/G]` over an affine base, with `G` affine and `P`
separated, is representable by affine morphisms. -/
@[blueprint "quotient_stack_affine_point_affine_representable"]
theorem quotientStackOver_affinePoint_isRepresentable {S U : Scheme.{u}} [IsAffine S] [IsAffine U]
    (G P : Over S) [GrpObj G] [ModObj G P] [IsAffineHom G.hom] [IsSeparated P.hom]
    (x : (schemeStack U).toSchPseudofunctor ⟶ (quotientStackOver G P).X.toSchPseudofunctor) :
    IsRepresentableWith (fun {F _} v =>
      ∃ (V : Scheme.{u}) (i : yoneda.obj V ≅ F), IsAffineHom (yoneda.preimage (i.hom ≫ v))) x := by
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
  have hsnd : IsAffineHom (pullback.snd sU sV) :=
    MorphismProperty.of_isPullback (P := (@IsAffineHom : MorphismProperty Scheme.{u}))
      hE (isAffineHom_of_isAffine sU)
  obtain ⟨W, hW, ⟨i⟩⟩ := quotientSlice_isom_isAffineRepresentable G P
    (Over.mk (pullback.fst sU sV ≫ sU))
    (QuotientStack.pullbackObj
      (Over.homMk (U := Over.mk (pullback.fst sU sV ≫ sU)) (V := Over.mk sU)
        (pullback.fst sU sV) rfl) x0)
    (QuotientStack.pullbackObj
      (Over.homMk (U := Over.mk (pullback.fst sU sV ≫ sU)) (V := Over.mk sV)
        (pullback.snd sU sV) hE.w.symm) y0)
  obtain ⟨R, e, -, h₂⟩ := quotientSlice_points_fibreProduct G P x t _ _ hE W i
  refine ⟨R, W.left, e.symm, ?_⟩
  have h₃ : yoneda.preimage (e.symm.hom ≫ R.toBase) = W.hom ≫ pullback.snd sU sV :=
    yoneda.map_injective ((yoneda.map_preimage _).trans h₂)
  have hW' : IsAffineHom W.hom := hW
  have key : IsAffineHom (W.hom ≫ pullback.snd sU sV) := inferInstance
  exact (congrArg (fun g => IsAffineHom g) h₃).mpr key

end HodgeAtoms.Stack
