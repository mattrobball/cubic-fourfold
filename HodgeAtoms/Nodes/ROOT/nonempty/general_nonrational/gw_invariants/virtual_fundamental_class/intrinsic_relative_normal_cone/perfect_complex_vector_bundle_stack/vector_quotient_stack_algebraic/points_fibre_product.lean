module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_is_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.points_of_presheaf_hom
import HodgeAtoms.Nodes.Concepts.torus_torsor_affine_test_schemes.space_rep_of_point_data

/-!
# The 2-fibre product of two points of a quotient stack from the isomorphism sheaf

For two maps from schemes into a quotient stack, a representation of the isomorphism sheaf of
the pulled-back torsor objects by a scheme over the fibre product of the bases gives a space
representation of the 2-fibre product of the two maps.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v w

attribute [local instance] CategoryTheory.uliftCategory

private lemma quotient_slice_u_isIso {S : Scheme.{u}}
    (G P : Over S) [GrpObj G] [ModObj G P] {U : Over S}
    {Q₁ Q₂ : QuotientStackObj G P U} (u : Q₁ ⟶ Q₂) : IsIso u := by
  have : IsIso u.u := u.isIso
  refine ⟨⟨{
    u := inv u.u
    overT := by rw [IsIso.inv_comp_eq, u.overT]
    isIso := inferInstance
    equivariant := by
      let _ := Q₁.act
      let _ := Q₂.act
      refine ⟨?_⟩
      rw [IsIso.comp_inv_eq]
      change γ[G, _] = (((G ◁ inv u.u) : G ⊗ Q₂.E ⟶ G ⊗ Q₁.E) ≫ γ[G, _]) ≫ u.u
      rw [Category.assoc (G ◁ inv u.u), u.equivariant.smul_hom]
      erw [← whiskerLeft_comp_assoc, IsIso.inv_hom_id, whiskerLeft_id, Category.id_comp]
    commutes := by rw [IsIso.inv_comp_eq, u.commutes] },
    QuotientStackHom.ext (IsIso.hom_inv_id u.u),
    QuotientStackHom.ext (IsIso.inv_hom_id u.u)⟩⟩

/-- The point-data construction for two points of a quotient stack, with the four point-data
properties as assumptions. -/
private theorem quotientSlice_points_fibreProduct_apply {S : Scheme.{u}} (G P : Over S) [GrpObj G]
    [ModObj G P] {U V : Scheme.{u}} (sU : U ⟶ S) (sV : V ⟶ S)
    (x0 : QuotientStackObj G P (Over.mk sU)) (y0 : QuotientStackObj G P (Over.mk sV))
    (x : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).StrongTrans
      (sliceExtension (quotientSlice G P)))
    (hmka₁ : SliceExtension.mk (F := quotientSlice G P) sU x0 =
      (x.app ⟨op U⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))
    (y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V)).StrongTrans
      (sliceExtension (quotientSlice G P)))
    (hmka₂ : SliceExtension.mk (F := quotientSlice G P) sV y0 =
      (y.app ⟨op V⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (V ⟶ V)) from ⟨⟨𝟙 V⟩⟩))
    {E₀ : Scheme.{u}} (r₁ : E₀ ⟶ U) (r₂ : E₀ ⟶ V) (Z : Over E₀)
    (lamIsoOf : ∀ {W : Scheme.{u}} (eW : W ⟶ Z.left),
      ((sliceExtension (quotientSlice G P)).map
          (eW ≫ (Z.hom ≫ r₁)).op.toLoc).toFunctor.obj
          (SliceExtension.mk (F := quotientSlice G P) sU x0) ≅
        ((sliceExtension (quotientSlice G P)).map
          (eW ≫ (Z.hom ≫ r₂)).op.toLoc).toFunctor.obj
          (SliceExtension.mk (F := quotientSlice G P) sV y0))
  (hFull : ∀ {W : Scheme.{u}} (e₁ e₂ : W ⟶ Z.left),
      e₁ ≫ (Z.hom ≫ r₁) = e₂ ≫ (Z.hom ≫ r₁) →
      e₁ ≫ (Z.hom ≫ r₂) = e₂ ≫ (Z.hom ≫ r₂) →
      HEq (lamIsoOf e₁).hom (lamIsoOf e₂).hom → e₁ = e₂)
  (hSurj : ∀ {W : Scheme.{u}} (p : W ⟶ U) (w : W ⟶ V)
      (φ : ((sliceExtension (quotientSlice G P)).map p.op.toLoc).toFunctor.obj
            (SliceExtension.mk (F := quotientSlice G P) sU x0) ⟶
          ((sliceExtension (quotientSlice G P)).map w.op.toLoc).toFunctor.obj
            (SliceExtension.mk (F := quotientSlice G P) sV y0)),
      ∃ (eW : W ⟶ Z.left) (_ : eW ≫ (Z.hom ≫ r₁) = p)
        (_ : eW ≫ (Z.hom ≫ r₂) = w),
        HEq (lamIsoOf eW).hom φ)
  (hPull : ∀ {W₁ W₂ : Scheme.{u}} (s : W₂ ⟶ W₁) (eW : W₁ ⟶ Z.left),
      Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := sliceExtension (quotientSlice G P))
        (lamIsoOf eW).hom s
        ((s ≫ eW) ≫ (Z.hom ≫ r₁)) ((s ≫ eW) ≫ (Z.hom ≫ r₂))
        (Category.assoc s eW (Z.hom ≫ r₁)).symm
        (Category.assoc s eW (Z.hom ≫ r₂)).symm =
      (lamIsoOf (s ≫ eW)).hom) :
    ∃ R : SpaceRep x y, ∃ e : R.space ≅ yoneda.obj Z.left,
      e.inv ≫ R.toSource = yoneda.map (Z.hom ≫ r₁) ∧
      e.inv ≫ R.toBase = yoneda.map (Z.hom ≫ r₂) :=
  by
  refine spaceRep_of_point_data' (Z.hom ≫ r₁) (Z.hom ≫ r₂)
    (SliceExtension.mk (F := quotientSlice G P) sU x0) x hmka₁ y
    (SliceExtension.mk (F := quotientSlice G P) sV y0) hmka₂ lamIsoOf hFull ?_ ?_
  · intro W p w φ
    exact hSurj p w φ
  · intro W₁ W₂ s eW
    exact hPull s eW

/-- Let `x` and `y` be maps from schemes `U` and `V` to a quotient stack over `S`, let `E` be the
fibre product of `U` and `V` over `S`, and let `Z → E` represent the sheaf of isomorphisms between
the pullbacks to `E` of the two torsor objects. Then `Z` represents the 2-fibre product of `x` and
`y`, with the composites to `U` and `V` as projections. -/
@[blueprint "quotient_slice_points_fibre_product"]
theorem quotientSlice_points_fibreProduct {S : Scheme.{u}} (G P : Over S) [GrpObj G] [ModObj G P]
    {U V : Scheme.{u}}
    (x : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).StrongTrans
      (sliceExtension (quotientSlice G P)))
    (y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V)).StrongTrans
      (sliceExtension (quotientSlice G P))) :
    let xU := (x.app ⟨op U⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)
    let sU := SliceExtension.g xU
    let x0 : QuotientStackObj G P (Over.mk sU) := (SliceExtension.base_eq xU).symm ▸ xU.1.fiber
    let yV := (y.app ⟨op V⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (V ⟶ V)) from ⟨⟨𝟙 V⟩⟩)
    let sV := SliceExtension.g yV
    let y0 : QuotientStackObj G P (Over.mk sV) := (SliceExtension.base_eq yV).symm ▸ yV.1.fiber
    ∀ {E : Scheme.{u}} (r₁ : E ⟶ U) (r₂ : E ⟶ V) (hE : IsPullback r₁ r₂ sU sV) (Z : Over E)
      (_ : yoneda.obj Z ≅ (Over.iteratedSliceBackward (Over.mk (r₁ ≫ sU))).op ⋙
        (quotientSlice G P).presheafHom
          (QuotientStack.pullbackObj
            (Over.homMk (U := Over.mk (r₁ ≫ sU)) (V := Over.mk sU) r₁ rfl) x0)
          (QuotientStack.pullbackObj
            (Over.homMk (U := Over.mk (r₁ ≫ sU)) (V := Over.mk sV) r₂ hE.w.symm) y0)),
      ∃ R : SpaceRep x y, ∃ e : R.space ≅ yoneda.obj Z.left,
        e.inv ≫ R.toSource = yoneda.map (Z.hom ≫ r₁) ∧
        e.inv ≫ R.toBase = yoneda.map (Z.hom ≫ r₂) := by
  intro xU sU x0 yV sV y0 E r₁ r₂ hE Z iZ
  obtain ⟨θ, hFull, hSurj, hPull⟩ := exists_pullback_iso_of_presheafHom_representation
    (F := quotientSlice G P) (x₁ := x0) (x₂ := y0) (Z := Z) hE
    (fun Y a b f => quotient_slice_u_isIso G P (U := Y.as.unop) f) iZ
  exact quotientSlice_points_fibreProduct_apply G P sU sV x0 y0 x (SliceExtension.mk_eta xU) y
    (SliceExtension.mk_eta yV) r₁ r₂ Z θ hFull hSurj hPull

end HodgeAtoms.Stack
