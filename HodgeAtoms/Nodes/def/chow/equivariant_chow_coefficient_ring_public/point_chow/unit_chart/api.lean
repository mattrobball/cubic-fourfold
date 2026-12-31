module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.unit_squares.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.chart_property
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_labelled_charts
import HodgeAtoms.Nodes.Concepts.coherent_equivariant_map_fibre_groupoid
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
import all HodgeAtoms.Nodes.«def».stack_layer.action_section_functor
import all HodgeAtoms.Nodes.«def».stack_layer.grothendieck_section_functor

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}} (G : Grp (Over S))

private theorem actionSectionFunctor_obj
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (D : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (T : Over S) (x : F.obj ⟨op T⟩) :
    (actionSectionFunctor D hF).obj (op ⟨T, x⟩) =
      ⟨(yonedaGrp.obj G).singleObjSection.toFunctor.obj (op T),
        cast (congrArg (fun H : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ)
          Cat.{u, u + 1} => ↥(H.obj ⟨op T⟩)) D.restrict.symm) x⟩ := by
  obtain ⟨D, rfl⟩ := D
  rfl

private theorem unitLabelChart_iso (Y : FppfSliceStack S)
    (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    {x y : StackActionQuotientTotal G D} (b : x ⟶ y)
    (h : IsIso b.base.base) : IsIso b := by
  let F := quotientSlice G.X (Over.mk (𝟙 S))
  have : ∀ c, IsGroupoid (F.obj c) := fun c =>
    inferInstanceAs (IsGroupoid (QuotientStackObj G.X (Over.mk (𝟙 S)) c.as.unop))
  have : IsIso ((Pseudofunctor.CoGrothendieck.forget F).map b.base) := h
  have hb : IsIso b.base := Functor.IsStronglyCartesian.isIso_of_base_isIso
    (Pseudofunctor.CoGrothendieck.forget F)
    ((Pseudofunctor.CoGrothendieck.forget F).map b.base) b.base
  let K := ((torsorTotalSpace G).op ⋙ coherentEquivariantMapsFunctor G D).toPseudofunctor.comp
    (𝟭 Cat.{u + 1, u + 1}).toPseudofunctor'
  have : ∀ c, IsGroupoid (K.obj c) := fun c =>
    coherentEquivariantMapFibreGroupoid G D Y.property.1 _
  have : IsIso ((Pseudofunctor.CoGrothendieck.forget K).map b) := hb
  exact Functor.IsStronglyCartesian.isIso_of_base_isIso
    (Pseudofunctor.CoGrothendieck.forget K)
    ((Pseudofunctor.CoGrothendieck.forget K).map b) b

private theorem closedSubstack_prop_iff_of_totalIso {A : StackInGroupoids.{u}}
    (Z : ClosedSubstack A) {u v : A.toSchPseudofunctor.CoGrothendieck} (α : u ≅ v) :
    Z.objects.prop ⟨op u.base⟩ u.fiber ↔ Z.objects.prop ⟨op v.base⟩ v.fiber := by
  have hdir : ∀ {a b : A.toSchPseudofunctor.CoGrothendieck} (φ : a ⟶ b),
      Z.objects.prop ⟨op b.base⟩ b.fiber → Z.objects.prop ⟨op a.base⟩ a.fiber := by
    intro a b φ hb
    have hmap : Z.objects.prop ⟨op a.base⟩
        ((A.toSchPseudofunctor.map φ.base.op.toLoc).toFunctor.obj b.fiber) :=
      Z.isClosedUnderMapObj.map_obj hb φ.base.op.toLoc
    have : IsIso φ.fiber := @IsGroupoid.all_isIso _ _ (A.isGroupoid a.base) _ _ φ.fiber
    exact (Z.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨op a.base⟩).of_iso
      (asIso φ.fiber).symm hmap
  exact ⟨hdir α.inv, hdir α.hom⟩

/-- A marked target functor identifies the unit part of a stable labelled
property with the inverse image under every corresponding unit map. -/
theorem exists_unitLabelChart
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (Y : FppfSliceStack S)
    (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (J : ClosedSubstack (stackActionQuotient G Y D).X)
    (Φ : Y.val.CoGrothendieck ⥤ StackActionQuotientTotal G D)
    (mark : ∀ z : Y.val.CoGrothendieck,
        ∃ k : SchemeActionLabels G ((torsorTotalSpace G).obj (Φ.obj z).base),
          Nonempty ((Φ.obj z).fiber.val.obj k ≅ (actionSectionFunctor D Y.property.1).obj (op z)) ∧
          IsIso (k.fiber.down.as ≫ (Φ.obj z).base.fiber.π)) :
    ∃ P : D.action.ObjectProperty, P.IsClosedUnderMapObj ∧ P.IsClosedUnderIsomorphisms ∧
      ∀ (t : StackInGroupoids.Hom (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X
        (stackActionQuotient G Y D).X),
      Nonempty (Pseudofunctor.CoGrothendieck.map t ⋙
        (sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G Y D).1 ⋙
          (stackActionQuotientSlicePresentation G Y D).2.val.functor) ≅
        sliceExtensionTotalComparison Y.val ⋙ Φ) →
      ∀ z : (sliceExtension Y.val).CoGrothendieck,
        let x := (sliceExtensionTotalComparison Y.val).obj z
        P.prop ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.obj ⟨op x.base⟩)
          (cast (congrArg (fun H : Pseudofunctor (LocallyDiscrete
            (Over S)ᵒᵖ) Cat.{u, u + 1} => ↥(H.obj ⟨op x.base⟩)) D.restrict.symm) x.fiber) ↔
        (J.inverseImage t).objects.prop ⟨op z.base⟩ z.fiber := by
  obtain ⟨Ψ, _, _, hΨ, b, hbase, _, _, _, _, _, hb, _⟩ :=
    exists_markedChart_witnesses G D Y.property.1
  have := sliceExtensionTotalComparison_isEquivalence (stackActionQuotientSlicePresentation G Y D).1
  let c := sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G Y D).1 ⋙
    (stackActionQuotientSlicePresentation G Y D).2.val.functor
  obtain ⟨P, hm, hi, hp⟩ := closedSubstack_property_of_total_chart J (Ψ ⋙ c.inv)
  refine ⟨P, hm, hi, ?_⟩
  rintro t ⟨et⟩ z x
  let w := (actionSectionFunctor D Y.property.1).obj (op x)
  have hw := hp w.base w.fiber
  change P.prop ⟨w.base⟩ w.fiber ↔ _ at hw
  have he : w = _ := actionSectionFunctor_obj G D Y.property.1 x.base x.fiber
  rw [he] at hw
  refine hw.trans (Iff.trans ?_ (J.mem_inverseImage_iff t _ _).symm)
  rw [← he]
  obtain ⟨k, ⟨i⟩, hk⟩ := mark x
  let y := Φ.obj x
  have hd : (Ψ.obj (op (y.fiber.val.obj k))).base.base = k.base.base.unop :=
    (Functor.congr_obj hbase (op (y.fiber.val.obj k))).trans
      (congrArg (fun l : Grothendieck (deloopedPresheaf (yonedaGrp.obj G)) =>
        l.base.unop) (Functor.congr_obj y.fiber.property k))
  have aux : ∀ {A B C : Over S} {f : A ⟶ C} {g : B ⟶ C},
      A = B → HEq f g → IsIso g → IsIso f := by
    intro A B C f g e h hg
    subst B
    exact (eq_of_heq h).symm ▸ hg
  have := unitLabelChart_iso G Y D (b y k) (aux hd (hb y k) hk)
  let e : Ψ.obj (op w) ≅ y := Ψ.mapIso i.op ≪≫ asIso (b y k)
  exact closedSubstack_prop_iff_of_totalIso J
    (c.inv.mapIso (e ≪≫ (et.app z).symm) ≪≫
      (c.asEquivalence.unitIso.app ((Pseudofunctor.CoGrothendieck.map t).obj z)).symm)

end HodgeAtoms.Stack
