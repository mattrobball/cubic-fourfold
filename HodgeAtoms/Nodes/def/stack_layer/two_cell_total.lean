module

public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import HodgeAtoms.Nodes.«def».stack_layer.two_cell_of_faithful_total
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.total_category

/-!
# Two-cells of maps into a slice extension, read in the total category

A two-cell between maps into the extension of a pseudofunctor `Z` on a slice is read, after a
functor `I` on the total category of `Z`, as a natural isomorphism of functors on total categories.
-/

public section

open CategoryTheory Opposite
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w w' v₁ u₁

set_option backward.isDefEq.respectTransparency false

variable {C : Type u₁} [Category.{v₁} C] {S : C}
  {Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}
  {X Y : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}}
  {E : Type*} [Category* E] (I : Pseudofunctor.CoGrothendieck Z ⥤ E)

/-- The functor on total categories of a map into a slice extension, followed by `I`. -/
noncomputable abbrev totalAfter (a : X ⟶ sliceExtension Z) :
    Pseudofunctor.CoGrothendieck X ⥤ E :=
  (Pseudofunctor.CoGrothendieck.map a ⋙ sliceExtensionTotalComparison Z) ⋙ I

/-- The component of a two-cell at a point, read after `I`. -/
noncomputable abbrev cellTotal {a b : X ⟶ sliceExtension Z} (γ : a ≅ b) (V : C)
    (x : X.obj ⟨op V⟩) : (totalAfter I a).obj ⟨V, x⟩ ⟶ (totalAfter I b).obj ⟨V, x⟩ :=
  I.map ((γ.hom.as.app ⟨op V⟩).toNatTrans.app x).1

theorem cellTotal_trans {a b c : X ⟶ sliceExtension Z} (γ : a ≅ b) (δ : b ≅ c) (V : C)
    (x : X.obj ⟨op V⟩) :
    cellTotal I (γ ≪≫ δ) V x = cellTotal I γ V x ≫ cellTotal I δ V x :=
  I.map_comp _ _

theorem cellTotal_whiskerLeft {a b : X ⟶ sliceExtension Z} (p : Y ⟶ X) (γ : a ≅ b) (V : C)
    (y : Y.obj ⟨op V⟩) :
    cellTotal I (a := p ≫ a) (b := p ≫ b) (Bicategory.whiskerLeftIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) p γ) V y =
      cellTotal I γ V ((p.app ⟨op V⟩).toFunctor.obj y) := by
  rfl

/-- Two-cells are determined by their components after a faithful functor. -/
theorem cellTotal_ext [I.Faithful] {a b : X ⟶ sliceExtension Z} (γ δ : a ≅ b)
    (h : ∀ (V : C) (x : X.obj ⟨op V⟩), cellTotal I γ V x = cellTotal I δ V x) : γ = δ := by
  apply Iso.ext
  ext V x
  exact Subtype.ext (I.map_injective (h V.as.unop x))

/-- The component of a two-cell is the image of the vertical arrow of its value. -/
theorem cellTotal_eq_map_ι {a b : X ⟶ sliceExtension Z} (γ : a ≅ b) (V : C) (x : X.obj ⟨op V⟩) :
    cellTotal I γ V x = I.map ((sliceExtensionTotalComparison Z).map
      ((Pseudofunctor.CoGrothendieck.ι (sliceExtension Z) V).map
        ((γ.hom.as.app ⟨op V⟩).toNatTrans.app x))) :=
  congrArg I.map (sliceExtensionTotalComparison_map_vertical Z
    ((γ.hom.as.app ⟨op V⟩).toNatTrans.app x)).symm

/-- A natural transformation of functors on the total category, evaluated at the vertical arrow of
a two-cell between maps into the source. -/
theorem cellTotal_whiskerRight_comp {P : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}}
    {f g : P ⟶ sliceExtension Z} (t : totalAfter I f ⟶ totalAfter I g) {p q : Y ⟶ P} (γ : p ≅ q)
    (V : C) (y : Y.obj ⟨op V⟩) :
    cellTotal I (a := p ≫ f) (b := q ≫ f) (Bicategory.whiskerRightIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) γ f) V y ≫
        t.app ⟨V, (q.app ⟨op V⟩).toFunctor.obj y⟩ =
      t.app ⟨V, (p.app ⟨op V⟩).toFunctor.obj y⟩ ≫
        cellTotal I (a := p ≫ g) (b := q ≫ g) (Bicategory.whiskerRightIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) γ g) V y := by
  have hn := t.naturality ((Pseudofunctor.CoGrothendieck.ι P V).map
    ((γ.hom.as.app ⟨op V⟩).toNatTrans.app y))
  have h : ∀ k : P ⟶ sliceExtension Z,
      cellTotal I (a := p ≫ k) (b := q ≫ k) (Bicategory.whiskerRightIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) γ k) V y =
      (totalAfter I k).map ((Pseudofunctor.CoGrothendieck.ι P V).map
        ((γ.hom.as.app ⟨op V⟩).toNatTrans.app y)) := fun k =>
    (cellTotal_eq_map_ι I (Bicategory.whiskerRightIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) γ k) V y).trans
      (congrArg I.map (congrArg (sliceExtensionTotalComparison Z).map
        (total_map_vertical k V ((γ.hom.as.app ⟨op V⟩).toNatTrans.app y)).symm))
  rw [h f, h g]
  exact hn

/-- A two-cell gives a natural isomorphism of the functors on total categories. -/
theorem exists_natIso_cellTotal {a b : X ⟶ sliceExtension Z} (γ : a ≅ b) :
    ∃ θ : totalAfter I a ≅ totalAfter I b, ∀ (V : C) (x : X.obj ⟨op V⟩),
      θ.hom.app ⟨V, x⟩ = cellTotal I γ V x := by
  obtain ⟨σ, hσ⟩ := exists_total_natTrans γ.hom
  obtain ⟨σ', hσ'⟩ := exists_total_natTrans γ.inv
  have h₁ : σ ≫ σ' = 𝟙 _ := by
    refine NatTrans.ext (funext fun x => ?_)
    rw [NatTrans.comp_app, hσ, hσ', ← Functor.map_comp]
    have h : ((γ.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber) ≫
        ((γ.inv.as.app ⟨op x.base⟩).toNatTrans.app x.fiber) = 𝟙 _ :=
      congrArg (fun k : a ⟶ a => (k.as.app ⟨op x.base⟩).toNatTrans.app x.fiber) γ.hom_inv_id
    rw [h]
    exact CategoryTheory.Functor.map_id _ _
  have h₂ : σ' ≫ σ = 𝟙 _ := by
    refine NatTrans.ext (funext fun x => ?_)
    rw [NatTrans.comp_app, hσ, hσ', ← Functor.map_comp]
    have h : ((γ.inv.as.app ⟨op x.base⟩).toNatTrans.app x.fiber) ≫
        ((γ.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber) = 𝟙 _ :=
      congrArg (fun k : b ⟶ b => (k.as.app ⟨op x.base⟩).toNatTrans.app x.fiber) γ.inv_hom_id
    rw [h]
    exact CategoryTheory.Functor.map_id _ _
  let e : Pseudofunctor.CoGrothendieck.map a ≅ Pseudofunctor.CoGrothendieck.map b :=
    ⟨σ, σ', h₁, h₂⟩
  refine ⟨Functor.isoWhiskerRight (Functor.isoWhiskerRight e
    (sliceExtensionTotalComparison Z)) I, fun V x => ?_⟩
  exact (congrArg I.map (congrArg (sliceExtensionTotalComparison Z).map (hσ ⟨V, x⟩))).trans
    (cellTotal_eq_map_ι I γ V x).symm

/-- The functor on total categories of a composite, compared with the composite functor. The
components of the comparison are identities. -/
theorem exists_natIso_totalAfter_comp (p : Y ⟶ X) (a : X ⟶ sliceExtension Z) :
    ∃ θ : totalAfter I (p ≫ a) ≅ Pseudofunctor.CoGrothendieck.map p ⋙ totalAfter I a,
      ∀ y, θ.hom.app y = 𝟙 ((totalAfter I (p ≫ a)).obj y) := by
  refine ⟨Functor.isoWhiskerRight (Functor.isoWhiskerRight
    (Pseudofunctor.CoGrothendieck.mapCompIso p a) (sliceExtensionTotalComparison Z)) I,
    fun y => ?_⟩
  exact (congrArg I.map ((sliceExtensionTotalComparison Z).map_id
    ((Pseudofunctor.CoGrothendieck.map (p ≫ a)).obj y))).trans (I.map_id _)

end HodgeAtoms.Stack
