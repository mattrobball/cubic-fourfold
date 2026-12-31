module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.reindex_curve.api
import all HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.reindex_curve.api
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.coordinate
public import HodgeAtoms.Nodes.def.stack_layer.cogrothendieck_precomp
public import HodgeAtoms.Nodes.def.stack_layer.slice_extension.extension_along_inclusion
import all HodgeAtoms.Nodes.def.stack_layer.slice_extension.extension_along_inclusion

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- The total functor of a map defined on slice inclusions is the
corresponding reindexed total functor over test schemes. -/
theorem sliceExtension_reindex_total {B S : Scheme.{0}} (b : B ⟶ S)
    {A : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    {D : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    {i : A ⟶ (Over.forget B).op.toPseudofunctor.comp (sliceExtension A)}
    {j : D ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension D)}
    (hi : IsSliceInclusion.{1,0,0,1} A i) (hj : IsSliceInclusion.{1,0,0,1} D j)
    (β : A ⟶ (Over.map b).op.toPseudofunctor.comp D)
    (α : sliceExtension A ⟶ sliceExtension D)
    (e : i ≫ (Over.forget B).op.toPseudofunctor.whiskerLeft α ≅
      β ≫ reindexSliceToRestriction b j) :
    let X := sliceExtensionTotalComparison A
    let Z := CoGrothendieck.map β ⋙ coGrothendieckPrecomp (Over.map b) D
    ∃ c : CoGrothendieck.map α ⋙ sliceExtensionTotalComparison D ≅ X ⋙ Z,
      ∀ x, (c.hom.app x).base.left ≫ (sliceExtensionTotalComparisonProjection A).hom.app x =
        (sliceExtensionTotalComparisonProjection D).hom.app ((CoGrothendieck.map α).obj x) := by
  intro X Z
  let J := CoGrothendieck.map j ⋙ compGrothForget (sliceExtension D)
  let R := reindexSliceToRestriction b j
  let F := CoGrothendieck.map α
  let T := sliceExtensionTotalComparison D
  have lift {V : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0,1}}
      (g : sliceExtension A ⟶ V) (d : A ⟶ (Over.forget B).op.toPseudofunctor.comp V)
      (r : i ≫ (Over.forget B).op.toPseudofunctor.whiskerLeft g ≅ d) :
      ∃ w : (X ⋙ CoGrothendieck.map d) ⋙ compGrothForget (S := B) V ≅ CoGrothendieck.map g,
        ∀ x, ∃ h, (w.hom.app x).base = eqToHom h := by
    obtain ⟨a, ha, hn⟩ := contact_slice_forget_iso hi g d r
    let W := (X ⋙ CoGrothendieck.map d) ⋙ compGrothForget (S := B) V
    let w : W ≅ CoGrothendieck.map g :=
      NatIso.ofComponents (F := W) (G := CoGrothendieck.map g) a (@hn)
    exact ⟨w, fun x => ⟨x.fiber.2, ha x⟩⟩
  have aux := lift α (β ≫ R) e
  have hcomp : (X ⋙ CoGrothendieck.map (β ≫ R)) ⋙ compGrothForget (S := B) (sliceExtension D) =
      (X ⋙ Z) ⋙ J := by
    rw [CoGrothendieck.map_comp_eq]
    rfl
  rw [hcomp] at aux
  have hw : ∃ w : (X ⋙ Z) ⋙ J ≅ F, ∀ x, ∃ h, (w.hom.app x).base = eqToHom h := aux
  obtain ⟨w, hw⟩ := hw
  obtain ⟨τ, hτ⟩ := sliceInclusion_totalIso hj
  let c : F ⋙ T ≅ X ⋙ Z := Functor.isoWhiskerRight w.symm T ≪≫
    Functor.isoWhiskerLeft (X ⋙ Z) τ
  refine ⟨c, ?_⟩
  intro x
  let z := (X ⋙ Z).obj x
  obtain ⟨h, ht⟩ := hτ z
  have hw' : (w.inv.app x).base = eqToHom x.fiber.2.symm := by
    have h₁ := congrArg (CoGrothendieck.forget (sliceExtension D)).map (w.inv_hom_id_app x)
    rw [Functor.map_comp, CategoryTheory.Functor.map_id] at h₁
    change (w.inv.app x).base ≫ (w.hom.app x).base = 𝟙 _ at h₁
    rw [(hw x).choose_spec] at h₁
    apply (cancel_mono (eqToHom x.fiber.2)).mp
    rw [h₁, eqToHom_trans, eqToHom_refl]
  have hn := (sliceExtensionTotalComparisonProjection D).hom.naturality (w.inv.app x)
  change (totalProj D).map (T.map (w.inv.app x)) ≫ eqToHom (J.obj z).fiber.2 =
    (sliceExtensionTotalComparisonProjection D).hom.app (F.obj x) ≫ (w.inv.app x).base at hn
  change (totalProj D).map (T.map (w.inv.app x) ≫ τ.hom.app z) ≫ eqToHom x.fiber.2 = _
  erw [Functor.map_comp, ht,
    hn, hw', Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

end HodgeAtoms.Stack
