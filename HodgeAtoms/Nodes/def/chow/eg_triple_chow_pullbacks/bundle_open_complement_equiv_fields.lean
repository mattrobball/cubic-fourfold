module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.bundle_space_rep_bridge
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
public import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle
public import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.scheme_quotient_open
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_projection
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_properties
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_vector_bundle
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_lift_equiv
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_map_public.totalStackPresheafLift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.bundle_geometry_total_space_exists
import HodgeAtoms.Nodes.Concepts.cartesian_bundle_section_stack.api
import HodgeAtoms.Nodes.«def».bundle_geometry_total_stack_geography.api
import HodgeAtoms.Nodes.«def».section_elements_precomp.api
import HodgeAtoms.Nodes.«def».stack_layer.edidin_graham_relative_mixed_spaces.induced_diagram
import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_cell
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMap.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientToBase.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_scheme
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_lift_equiv
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.total_stack_presheaf_base_change_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_effectivity_saturated_image_closed_substack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.ResidueField
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

lemma strongTrans_equiv_inv_isEquiv {C : Type*} [Bicategory C]
    {F G : C ⥤ᵖ Cat.{u, u + 1}} (E : F ≌ G) (b : C) :
    (E.inv.app b).toFunctor.IsEquivalence :=
  (CategoryTheory.Equivalence.mk (E.hom.app b).toFunctor (E.inv.app b).toFunctor
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp E.unit b))
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp E.counit b))).isEquivalence_inverse

abbrev fullsubcategoryLift {C : Type*} [Bicategory C]
    {F G : C ⥤ᵖ Cat.{u, u + 1}} (P : G.ObjectProperty) [P.IsClosedUnderMapObj]
    (t : F ⟶ G) (ht : ∀ b x, P.prop b ((t.app b).toFunctor.obj x)) :
    F ⟶ P.fullsubcategory :=
  { app := fun b => Cat.Hom.ofFunctor ((P.prop b).lift (t.app b).toFunctor (ht b))
    naturality := fun {a b} f => Cat.Hom.isoMk
      ((((P.prop b).fullyFaithfulι).whiskeringRight _).preimageIso (Cat.Hom.toNatIso (t.naturality f)))
    naturality_naturality := fun {_ _ _ _} α => by
      apply Cat.Hom₂.ext; ext x
      apply (P.prop _).fullyFaithfulι.map_injective
      exact congrArg (fun τ => τ.toNatTrans.app x) (t.naturality_naturality α)
    naturality_id := fun a => by
      apply Cat.Hom₂.ext; ext x
      apply (P.prop _).fullyFaithfulι.map_injective
      exact congrArg (fun τ => τ.toNatTrans.app x) (t.naturality_id a)
    naturality_comp := fun f g => by
      apply Cat.Hom₂.ext; ext x
      apply (P.prop _).fullyFaithfulι.map_injective
      exact congrArg (fun τ => τ.toNatTrans.app x) (t.naturality_comp f g) }

def fullsubcategoryLift_comp_ι_iso {C : Type*} [Bicategory C]
    {F G : C ⥤ᵖ Cat.{u, u + 1}} (P : G.ObjectProperty) [P.IsClosedUnderMapObj]
    (t : F ⟶ G) (ht : ∀ b x, P.prop b ((t.app b).toFunctor.obj x)) :
    fullsubcategoryLift P t ht ≫ P.ι ≅ t :=
  Pseudofunctor.StrongTrans.isoMk
    (fun _ => Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)))
    (fun {a b} f => by
      apply Cat.Hom₂.ext; ext x
      have hpre : (P.prop b).ι.map
          (((fullsubcategoryLift P t ht).naturality f).hom.toNatTrans.app x) =
          (t.naturality f).hom.toNatTrans.app x :=
        congrArg (fun τ => τ.app x)
          (((P.prop b).fullyFaithfulι.whiskeringRight ↑(F.obj a)).map_preimage
            (X := (F.map f).toFunctor ⋙ ((fullsubcategoryLift P t ht).app b).toFunctor)
            (Y := ((fullsubcategoryLift P t ht).app a).toFunctor ⋙ (P.fullsubcategory.map f).toFunctor)
            (Cat.Hom.toNatIso (t.naturality f)).hom)
      change 𝟙 _ ≫ (t.naturality f).hom.toNatTrans.app x =
        ((𝟙 _ ≫ (P.prop b).ι.map
          (((fullsubcategoryLift P t ht).naturality f).hom.toNatTrans.app x) ≫
          𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫ (G.map f).toFunctor.map (𝟙 _))
      rw [hpre, CategoryTheory.Functor.map_id]
      simp only [Category.id_comp]
      exact ((Category.comp_id ((t.naturality f).hom.toNatTrans.app x ≫ 𝟙 _)).trans
        (Category.comp_id ((t.naturality f).hom.toNatTrans.app x))).symm)

section VectorBundleFieldsBridge

/-- Extracting `BundleTotalGeographyFields` data from `IsStackVectorBundleProjection`. -/
theorem exists_fields_of_vectorBundleProjection
    {V Y : StackInGroupoids.{u}} (f : StackInGroupoids.Hom V Y) (r : ℕ)
    (hf : IsStackVectorBundleProjection f r) :
    ∃ (E : StackFiniteLocallyFreeModule Y),
      (∀ x : Y.toSchPseudofunctor.CoGrothendieck, ∀ t : x.base, (E.pullback x).rank t = r) ∧
      ∃ (univ : ((Pseudofunctor.CoGrothendieck.map f).op ⋙
          (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat)).sections),
        let P := E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat
        let projection := (Pseudofunctor.CoGrothendieck.map f).op
        let comparison : V.toSchPseudofunctor.CoGrothendieckᵒᵖ ⥤ P.Elements :=
          { obj := fun y => ⟨univ.1 y⟩
            map := fun g => ⟨projection.map g, univ.2 g⟩ }
        comparison.IsEquivalence := by
  rw [IsStackVectorBundleProjection.iff] at hf
  obtain ⟨E, hrank, e, he⟩ := hf
  let P := E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat
  let proj := (Pseudofunctor.CoGrothendieck.map f).op
  have hy : ∀ y : V.toSchPseudofunctor.CoGrothendieckᵒᵖ, (e.functor.obj y).1 = proj.obj y :=
    fun y => Functor.congr_obj he y
  let s : ∀ y : V.toSchPseudofunctor.CoGrothendieckᵒᵖ, P.obj (proj.obj y) :=
    fun y => P.map (eqToHom (hy y)) (e.functor.obj y).2
  have hs : ∀ {y₁ y₂ : V.toSchPseudofunctor.CoGrothendieckᵒᵖ} (g : y₁ ⟶ y₂),
      P.map (proj.map g) (s y₁) = s y₂ := by
    intro y₁ y₂ g
    have hg1 : (e.functor.map g).1 =
        eqToHom (hy y₁) ≫ proj.map g ≫ eqToHom (hy y₂).symm := Functor.congr_hom he g
    have hg2 : P.map (e.functor.map g).1 (e.functor.obj y₁).2 = (e.functor.obj y₂).2 :=
      (e.functor.map g).2
    have hcomp : eqToHom (hy y₁) ≫ proj.map g = (e.functor.map g).1 ≫ eqToHom (hy y₂) := by
      rw [hg1, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    change P.map (proj.map g) (P.map (eqToHom (hy y₁)) (e.functor.obj y₁).2) =
      P.map (eqToHom (hy y₂)) (e.functor.obj y₂).2
    rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, hcomp,
      CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply, hg2]
  let univ : (proj ⋙ P).sections := ⟨s, hs⟩
  let comparison : V.toSchPseudofunctor.CoGrothendieckᵒᵖ ⥤ P.Elements :=
    { obj := fun y => ⟨univ.1 y⟩
      map := fun g => ⟨proj.map g, univ.2 g⟩ }
  let compIso : comparison ≅ e.functor :=
    NatIso.ofComponents
      (fun y =>
        { hom := ⟨eqToHom (hy y).symm, by
            change P.map (eqToHom (hy y).symm) (P.map (eqToHom (hy y)) (e.functor.obj y).2) =
              (e.functor.obj y).2
            rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, eqToHom_trans,
              eqToHom_refl, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]⟩
          inv := ⟨eqToHom (hy y), rfl⟩
          hom_inv_id := Functor.Elements.Hom.ext (by simp)
          inv_hom_id := Functor.Elements.Hom.ext (by simp) })
      (fun {y₁ y₂} g => by
        refine Functor.Elements.Hom.ext ?_
        have hg1 : (e.functor.map g).1 =
            eqToHom (hy y₁) ≫ proj.map g ≫ eqToHom (hy y₂).symm := Functor.congr_hom he g
        change proj.map g ≫ eqToHom (hy y₂).symm = eqToHom (hy y₁).symm ≫ (e.functor.map g).1
        rw [hg1, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp])
  exact ⟨E, hrank, univ, @Functor.isEquivalence_of_iso _ _ _ _ _ _ compIso.symm e.isEquivalence_functor⟩

/-- For any `BundleTotalGeographyFields X E`, the canonical `totalStackPresheafLift` into
`totalStack (ofPresheaf Γₛ[E])` strictly commutes with the projection to `X` and is a fibrewise
equivalence. -/
theorem fields_lift_isFiberwiseEquiv {X : StackInGroupoids.{u}}
    {E : StackFiniteLocallyFreeModule X}
    (fields : BundleTotalGeographyFields X E) :
    let F := E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat
    let L : fields.total.toSchPseudofunctor ⟶ totalStack (Pseudofunctor.ofPresheaf.{u + 1} F) :=
      totalStackPresheafLift fields.proj F
        (fun y => fields.universal.1 (op y))
        (fun g => (fields.universal.2 g.op).symm)
    L ≫ totalStackProj (Pseudofunctor.ofPresheaf.{u + 1} F) = fields.proj ∧
      ∀ U : Scheme.{u}, (L.app ⟨op U⟩).toFunctor.IsEquivalence := by
  intro F L
  have hproj : L ≫ totalStackProj (Pseudofunctor.ofPresheaf.{u + 1} F) = fields.proj :=
    totalStackPresheafLift_proj fields.proj F
      (fun y => fields.universal.1 (op y)) (fun g => (fields.universal.2 g.op).symm)
  refine ⟨hproj, fun U => ?_⟩
  have hu : (sectionElementsPrecomp (Pseudofunctor.CoGrothendieck.map fields.proj).op F
      fields.universal).IsEquivalence :=
    Eq.mp (congrArg CategoryTheory.Functor.IsEquivalence
      (sectionElementsPrecomp_def (Pseudofunctor.CoGrothendieck.map fields.proj).op F
        fields.universal).symm) fields.represents
  refine totalStackPresheafLift_fiber_isEquivalence fields.proj F F fields.universal hu
    (fun y => fields.universal.1 (op y))
    (fun g => (fields.universal.2 g.op).symm)
    (fun _ h => h)
    (fun x t => ?_) U
  let comp : fields.total.toSchPseudofunctor.CoGrothendieckᵒᵖ ⥤ F.Elements :=
    { obj := fun y => ⟨fields.universal.1 y⟩
      map := fun g => ⟨(Pseudofunctor.CoGrothendieck.map fields.proj).op.map g,
        fields.universal.2 g⟩ }
  have : comp.IsEquivalence := fields.represents
  let el : F.Elements := ⟨t⟩
  let yOp := comp.objPreimage el
  let e : comp.obj yOp ≅ el := comp.objObjPreimageIso el
  refine ⟨yOp.unop, e.inv.hom.unop, ?_, ?_⟩
  · exact ⟨e.hom.hom.unop,
      Quiver.Hom.op_inj (congrArg Functor.Elements.Hom.hom e.hom_inv_id),
      Quiver.Hom.op_inj (congrArg Functor.Elements.Hom.hom e.inv_hom_id)⟩
  · exact e.inv.map_val.symm

/-- Replacing the first leg of a `CategoricalPullback` by an equivalent functor induces an
equivalence on categorical pullbacks. -/
lemma catPullback_mapFst_isEquiv
    {C₁ C₂ D E : Type*} [Category C₁] [Category C₂] [Category D] [Category E]
    (f₁ : C₁ ⥤ E) (f₂ : C₂ ⥤ E) (g : D ⥤ E)
    (K : C₁ ⥤ C₂) [K.IsEquivalence] (α : K ⋙ f₂ ≅ f₁) :
    let F : Limits.CategoricalPullback f₁ g ⥤ Limits.CategoricalPullback f₂ g :=
      { obj := fun x => ⟨K.obj x.fst, x.snd, (α.app x.fst) ≪≫ x.iso⟩
        map := fun {x y} φ => ⟨K.map φ.fst, φ.snd, by
          change f₂.map (K.map φ.fst) ≫ (α.hom.app y.fst ≫ y.iso.hom) =
            (α.hom.app x.fst ≫ x.iso.hom) ≫ g.map φ.snd
          rw [← Category.assoc]
          erw [α.hom.naturality φ.fst]
          rw [Category.assoc, φ.w, ← Category.assoc]⟩
        map_id := fun x => Limits.CategoricalPullback.hom_ext (K.map_id x.fst) rfl
        map_comp := fun φ ψ => Limits.CategoricalPullback.hom_ext (K.map_comp φ.fst ψ.fst) rfl }
    F.IsEquivalence := by
  intro F
  let eK := K.asEquivalence
  let G : Limits.CategoricalPullback f₂ g ⥤ Limits.CategoricalPullback f₁ g :=
    { obj := fun y =>
        ⟨eK.inverse.obj y.fst, y.snd,
         (α.symm.app (eK.inverse.obj y.fst)) ≪≫ f₂.mapIso (eK.counitIso.app y.fst) ≪≫ y.iso⟩
      map := fun {y₁ y₂} ψ =>
        ⟨eK.inverse.map ψ.fst, ψ.snd, by
          change f₁.map (eK.inverse.map ψ.fst) ≫
              (α.inv.app (eK.inverse.obj y₂.fst) ≫ f₂.map (eK.counitIso.hom.app y₂.fst) ≫ y₂.iso.hom) =
            (α.inv.app (eK.inverse.obj y₁.fst) ≫ f₂.map (eK.counitIso.hom.app y₁.fst) ≫ y₁.iso.hom) ≫
              g.map ψ.snd
          rw [← Category.assoc, α.inv.naturality (eK.inverse.map ψ.fst), Category.assoc]
          simp only [Functor.comp_map]
          rw [← Category.assoc (f₂.map _), ← f₂.map_comp]
          erw [eK.counitIso.hom.naturality ψ.fst]
          rw [Functor.id_map, f₂.map_comp, Category.assoc, Category.assoc, ψ.w]
          simp only [Category.assoc]⟩
      map_id := fun y => Limits.CategoricalPullback.hom_ext (eK.inverse.map_id y.fst) rfl
      map_comp := fun ψ₁ ψ₂ =>
        Limits.CategoricalPullback.hom_ext (eK.inverse.map_comp ψ₁.fst ψ₂.fst) rfl }
  let unitIso : 𝟭 (Limits.CategoricalPullback f₁ g) ≅ F ⋙ G :=
    NatIso.ofComponents
      (fun x =>
        Limits.CategoricalPullback.mkIso (eK.unitIso.app x.fst) (Iso.refl x.snd) (by
          change f₁.map (eK.unitIso.hom.app x.fst) ≫
              (α.inv.app (eK.inverse.obj (K.obj x.fst)) ≫
                f₂.map (eK.counitIso.hom.app (K.obj x.fst)) ≫ α.hom.app x.fst ≫ x.iso.hom) =
            x.iso.hom ≫ g.map (𝟙 x.snd)
          rw [g.map_id, Category.comp_id, ← Category.assoc]
          erw [α.inv.naturality (eK.unitIso.hom.app x.fst)]
          simp only [Functor.comp_map]
          rw [Category.assoc, ← Category.assoc (f₂.map _), ← f₂.map_comp]
          have htri : K.map (eK.unitIso.hom.app x.fst) ≫ eK.counitIso.hom.app (K.obj x.fst) = 𝟙 _ :=
            eK.functor_unitIso_comp x.fst
          erw [htri, f₂.map_id, Category.id_comp, ← Category.assoc, Iso.inv_hom_id_app,
            Category.id_comp]))
      (fun {x₁ x₂} φ =>
        Limits.CategoricalPullback.hom_ext (eK.unitIso.hom.naturality φ.fst)
          ((Category.comp_id φ.snd).trans (Category.id_comp φ.snd).symm))
  let counitIso : G ⋙ F ≅ 𝟭 (Limits.CategoricalPullback f₂ g) :=
    NatIso.ofComponents
      (fun y =>
        Limits.CategoricalPullback.mkIso (eK.counitIso.app y.fst) (Iso.refl y.snd) (by
          change f₂.map (eK.counitIso.hom.app y.fst) ≫ y.iso.hom =
            (α.hom.app (eK.inverse.obj y.fst) ≫ α.inv.app (eK.inverse.obj y.fst) ≫
              f₂.map (eK.counitIso.hom.app y.fst) ≫ y.iso.hom) ≫ g.map (𝟙 y.snd)
          rw [g.map_id, Category.comp_id, ← Category.assoc (α.hom.app _), Iso.hom_inv_id_app,
            Category.id_comp]))
      (fun {y₁ y₂} ψ =>
        Limits.CategoricalPullback.hom_ext (eK.counitIso.hom.naturality ψ.fst)
          ((Category.comp_id ψ.snd).trans (Category.id_comp ψ.snd).symm))
  exact (CategoryTheory.Equivalence.mk F G unitIso counitIso).isEquivalence_functor

/-- Base change of `BundleTotalGeographyFields` along a morphism `p : Y ⟶ X` of stacks:
the total stack of `p^* E` maps to the total stack of `E` forming a 2-cartesian square. -/
theorem fields_baseChange_twoCartesian {Y X : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom Y X)
    {E : StackFiniteLocallyFreeModule X}
    (fieldsX : BundleTotalGeographyFields X E)
    (fieldsY : BundleTotalGeographyFields Y (stackFiniteLocallyFree_pullback p E)) :
    ∃ (φ : StackInGroupoids.Hom fieldsY.total fieldsX.total)
      (θ : @Iso (fieldsY.total.toSchPseudofunctor ⟶ X.toSchPseudofunctor) _
        (φ.vcomp fieldsX.proj) (fieldsY.proj.vcomp p)),
      ∀ U : Scheme.{u},
        ((twoFibreProductLift.{u, u + 1} fieldsX.proj p φ fieldsY.proj θ).app ⟨op U⟩).toFunctor.IsEquivalence := by
  let FX := E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat
  let FY := (stackFiniteLocallyFree_pullback p E).carrier.val.presheaf ⋙
    CategoryTheory.forget AddCommGrpCat
  let LX : fieldsX.total.toSchPseudofunctor ⟶ totalStack (Pseudofunctor.ofPresheaf.{u + 1} FX) :=
    totalStackPresheafLift fieldsX.proj FX
      (fun y => fieldsX.universal.1 (op y)) (fun g => (fieldsX.universal.2 g.op).symm)
  let LY : fieldsY.total.toSchPseudofunctor ⟶ totalStack (Pseudofunctor.ofPresheaf.{u + 1} FY) :=
    totalStackPresheafLift fieldsY.proj FY
      (fun y => fieldsY.universal.1 (op y)) (fun g => (fieldsY.universal.2 g.op).symm)
  obtain ⟨hLX_proj, hLX_eq⟩ := fields_lift_isFiberwiseEquiv fieldsX
  obtain ⟨hLY_proj, hLY_eq⟩ := fields_lift_isFiberwiseEquiv fieldsY
  have hLX_inst : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ, (LX.app b).toFunctor.IsEquivalence :=
    fun ⟨⟨U⟩⟩ => hLX_eq U
  let EX := @Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence _ _ _ _ LX hLX_inst
  let projX := totalStackProj (Pseudofunctor.ofPresheaf.{u + 1} FX)
  let projY := totalStackProj (Pseudofunctor.ofPresheaf.{u + 1} FY)
  obtain ⟨L_bc, hL_proj, hL_eq, sq, hsq_apex, hsq_fst, hsq_snd⟩ :=
    totalStackPresheafBaseChangeSquare_eqMap p Y.isGroupoid X.isGroupoid FY FX (Iso.refl FY)
  rcases sq with ⟨_, _, _, apex, fst, snd, comm, isEq⟩
  dsimp only at hsq_apex hsq_fst hsq_snd
  subst hsq_apex
  have hfst_eq : fst = L_bc := eq_of_heq hsq_fst
  have hsnd_eq : snd = projY := eq_of_heq hsq_snd
  subst hfst_eq hsnd_eq
  let φ : fieldsY.total.toSchPseudofunctor ⟶ fieldsX.total.toSchPseudofunctor :=
    LY ≫ fst ≫ EX.inv
  let hLX_inv_proj : EX.inv ≫ fieldsX.proj ≅ projX :=
    Bicategory.whiskerLeftIso EX.inv (eqToIso hLX_proj.symm) ≪≫
      (α_ EX.inv LX projX).symm ≪≫
      Bicategory.whiskerRightIso EX.counit projX ≪≫ Bicategory.leftUnitor projX
  let θ : φ ≫ fieldsX.proj ≅ fieldsY.proj ≫ p :=
    (α_ LY (fst ≫ EX.inv) fieldsX.proj) ≪≫
      Bicategory.whiskerLeftIso LY ((α_ fst EX.inv fieldsX.proj) ≪≫
        Bicategory.whiskerLeftIso fst hLX_inv_proj ≪≫ comm) ≪≫
      (α_ LY projY p).symm ≪≫
      Bicategory.whiskerRightIso (eqToIso hLY_proj) p
  refine ⟨φ, θ, ?_⟩
  intro U
  let bU : LocallyDiscrete Scheme.{u}ᵒᵖ := ⟨op U⟩
  let LYF := (LY.app bU).toFunctor
  let EXinvF := (EX.inv.app bU).toFunctor
  let projXF := (projX.app bU).toFunctor
  let pF := (p.app bU).toFunctor
  have hEXinv_eq : EXinvF.IsEquivalence := strongTrans_equiv_inv_isEquiv EX bU
  let J_sq : (totalStack (Pseudofunctor.ofPresheaf.{u + 1} FY)).obj bU ⥤
      Limits.CategoricalPullback projXF pF :=
    (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback projXF pF
      ((totalStack (Pseudofunctor.ofPresheaf.{u + 1} FY)).obj bU)).obj
      ⟨(fst.app bU).toFunctor, (projY.app bU).toFunctor,
        Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm bU)⟩
  have hJ_equiv : J_sq.IsEquivalence := isEq (op U)
  let αU : EXinvF ⋙ (fieldsX.proj.app bU).toFunctor ≅ projXF :=
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hLX_inv_proj bU)
  let K_inv : Limits.CategoricalPullback projXF pF ⥤
      Limits.CategoricalPullback (fieldsX.proj.app bU).toFunctor pF :=
    { obj := fun x => ⟨EXinvF.obj x.fst, x.snd, (αU.app x.fst) ≪≫ x.iso⟩
      map := fun {x y} ψ => ⟨EXinvF.map ψ.fst, ψ.snd, by
        change (fieldsX.proj.app bU).toFunctor.map (EXinvF.map ψ.fst) ≫
            (αU.hom.app y.fst ≫ y.iso.hom) =
          (αU.hom.app x.fst ≫ x.iso.hom) ≫ pF.map ψ.snd
        rw [← Category.assoc]
        erw [αU.hom.naturality ψ.fst]
        rw [Category.assoc, ψ.w, ← Category.assoc]⟩
      map_id := fun x => Limits.CategoricalPullback.hom_ext (EXinvF.map_id x.fst) rfl
      map_comp := fun ψ₁ ψ₂ =>
        Limits.CategoricalPullback.hom_ext (EXinvF.map_comp ψ₁.fst ψ₂.fst) rfl }
  have hK_equiv : K_inv.IsEquivalence :=
    @catPullback_mapFst_isEquiv _ _ _ _ _ _ _ _ projXF (fieldsX.proj.app bU).toFunctor pF EXinvF hEXinv_eq αU
  have hComp_equiv : (LYF ⋙ J_sq ⋙ K_inv).IsEquivalence :=
    @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ (hLY_eq U)
      (@Functor.isEquivalence_trans _ _ _ _ _ _ _ _ hJ_equiv hK_equiv)
  -- `LYF ⋙ J_sq ⋙ K_inv` is naturally isomorphic to `(twoFibreProductLift ...).app bU`!
  let natIso : LYF ⋙ J_sq ⋙ K_inv ≅
      ((twoFibreProductLift.{u, u + 1} fieldsX.proj p φ fieldsY.proj θ).app bU).toFunctor :=
    NatIso.ofComponents
      (fun y =>
        Limits.CategoricalPullback.mkIso (Iso.refl _)
          (eqToIso (congrArg (fun f => (f.app bU).toFunctor.obj y) hLY_proj)) (by
          have hid : (fieldsX.proj.app bU).toFunctor.map
              (Iso.refl ((LYF ⋙ J_sq ⋙ K_inv).obj y).fst).hom = 𝟙 _ :=
            (fieldsX.proj.app bU).toFunctor.map_id _
          have hlift' : (((twoFibreProductLift.{u, u + 1} fieldsX.proj p φ fieldsY.proj θ).app bU).toFunctor.obj y).iso.hom =
              (θ.hom.as.app bU).toNatTrans.app y := by
            rw [twoFibreProductLift_app_obj_iso_hom]
            have e1 : congrArg (fieldsX.proj.app bU).toFunctor.obj
                (twoFibreProductLift_app_obj_fst.{u, u + 1} fieldsX.proj p φ fieldsY.proj θ bU y) = rfl := rfl
            have e2 : (congrArg (p.app bU).toFunctor.obj
                (twoFibreProductLift_app_obj_snd.{u, u + 1} fieldsX.proj p φ fieldsY.proj θ bU y)).symm = rfl := rfl
            rw [e1, e2]
            show eqToHom rfl ≫ (θ.hom.as.app bU).toNatTrans.app y ≫ eqToHom rfl =
              (θ.hom.as.app bU).toNatTrans.app y
            simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
          have heq_app : ∀ {A B : SchPseudofunctor.{u}} {f₁ f₂ : A ⟶ B} (hf : f₁ = f₂) (z : A.obj bU),
              ((eqToHom (congrArg (fun f => f.app bU) hf) : f₁.app bU ⟶ f₂.app bU).toNatTrans.app z) =
                eqToHom (congrArg (fun f => (f.app bU).toFunctor.obj z) hf) := by
            rintro _ _ f₁ _ rfl _; rfl
          have hαU : ∀ x, (αU.app x).hom = (hLX_inv_proj.hom.as.app bU).toNatTrans.app x := fun x =>
            congrArg (fun τ => τ.app x)
              (congrArg Cat.Hom₂.toNatTrans (Pseudofunctor.StrongTrans.isoApp_hom hLX_inv_proj bU))
          have hcomm : ∀ x, ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm bU)).app x).hom =
              (comm.hom.as.app bU).toNatTrans.app x := fun x =>
            congrArg (fun τ => τ.app x)
              (congrArg Cat.Hom₂.toNatTrans (Pseudofunctor.StrongTrans.isoApp_hom comm bU))
          have hθ : (θ.hom.as.app bU).toNatTrans.app y =
              ((LYF ⋙ J_sq ⋙ K_inv).obj y).iso.hom ≫
                pF.map (eqToIso (congrArg (fun f => (f.app bU).toFunctor.obj y) hLY_proj)).hom := by
            have hR : ((LYF ⋙ J_sq ⋙ K_inv).obj y).iso.hom =
                (hLX_inv_proj.hom.as.app bU).toNatTrans.app ((fst.app bU).toFunctor.obj ((LY.app bU).toFunctor.obj y)) ≫
                  (comm.hom.as.app bU).toNatTrans.app ((LY.app bU).toFunctor.obj y) :=
              congrArg₂ (· ≫ ·) (hαU _) (hcomm _)
            rw [hR]
            change (𝟙 _ ≫ (𝟙 _ ≫ (hLX_inv_proj.hom.as.app bU).toNatTrans.app
                ((fst.app bU).toFunctor.obj ((LY.app bU).toFunctor.obj y)) ≫
                (comm.hom.as.app bU).toNatTrans.app ((LY.app bU).toFunctor.obj y)) ≫
                𝟙 _ ≫ (p.app bU).toFunctor.map (((eqToHom hLY_proj).as.app bU).toNatTrans.app y)) = _
            rw [Pseudofunctor.StrongTrans.eqToHom_as_app, heq_app hLY_proj y]
            simp only [Category.id_comp]
            exact congrArg (_ ≫ ·) (Category.id_comp _)
          exact (congrArg (· ≫ _) hid).trans ((Category.id_comp _).trans (hlift'.trans hθ))))
      (fun {y₁ y₂} g => by
        apply Limits.CategoricalPullback.hom_ext
        · exact (Category.comp_id _).trans (Category.id_comp _).symm
        · have hnat : ∀ {A B : SchPseudofunctor.{u}} {f₁ f₂ : A ⟶ B} (hf : f₁ = f₂)
              {z₁ z₂ : A.obj bU} (m : z₁ ⟶ z₂),
              (f₁.app bU).toFunctor.map m ≫ eqToHom (congrArg (fun f => (f.app bU).toFunctor.obj z₂) hf) =
                eqToHom (congrArg (fun f => (f.app bU).toFunctor.obj z₁) hf) ≫
                  (f₂.app bU).toFunctor.map m := by
            rintro _ _ f₁ _ rfl _ _ _; simp
          exact hnat hLY_proj g)
  exact @Functor.isEquivalence_of_iso _ _ _ _ _ _ natIso hComp_equiv

end VectorBundleFieldsBridge


end HodgeAtoms.Stack
