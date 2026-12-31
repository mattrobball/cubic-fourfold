module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chow_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.slice_chart_cone.api
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.algebraic_stack_local_on_base.atlas_geometric_lifts
import HodgeAtoms.Nodes.def.stack_layer.representable_with.api
import HodgeAtoms.Nodes.def.stack_layer.holds_via_some_etale_presentation.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_cone.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projection_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.order_chart_atlas
import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map.fiber.api
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map ι)
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "S" => Spec (CommRingCat.of ℂ)

open TauCeti.Stack

/-- A nonzero cycle on the source forces a complex comparison with the atlas family. -/
theorem bigJFixed_complex_lift {B Z : StackOver S} (hB : IsSeparatedDMFiniteType B)
    (q : StackOver.Hom B Z)
    {U Y : Scheme.{0}} (p : StackInGroupoids.Hom (schemeStack U) Z.X)
    (hp : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) p)
    {f : Y ⟶ S} {k : ℕ}
    (P : (markedMapSlicePseudofunctor f k).ObjectProperty) [P.IsClosedUnderMapObj]
    {X : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}} (α : X ⟶ P.fullsubcategory)
    (j : B.X.toSchPseudofunctor ⟶ sliceExtension X)
    (i : Z.X.toSchPseudofunctor ⟶ sliceExtension P.fullsubcategory)
    (e : j ≫ sliceExtensionMap α ≅ q.left ≫ i)
    {a : ℤ} {c : rationalChowGroup B.X a} (hc : c ≠ 0) :
    let G := map α
    let o : (schemeStack U).toSchPseudofunctor.CoGrothendieck := ⟨U,⟨⟨𝟙 U⟩⟩⟩
    let T := (map (p ≫ i)).obj o
    let J := fun (V : Scheme.{0}) => (j.app ⟨op V⟩).toFunctor
    ∃ x : B.X.toSchPseudofunctor.obj ⟨op S⟩, B.str x = 𝟙 S ∧
      Nonempty (G.obj ((J S).obj x).1 ⟶ T.fiber.1) := by
  obtain ⟨x, hx⟩ := bigJFixed_chow_point hB hc
  have sm : IsRepresentableWith (HoldsViaSome @Smooth) p := by
    obtain ⟨h₁,h₂,h₃⟩ := (isRepresentableWith_iff _).mp hp
    refine (isRepresentableWith_iff _).mpr ⟨h₁,h₂,fun V v => ?_⟩
    obtain ⟨R,hR⟩ := h₃ V v
    obtain ⟨r,hr⟩ := (holdsViaSome_iff_exists _).mp hR
    exact ⟨R,(holdsViaSome_iff_exists _).mpr ⟨r, by infer_instance⟩⟩
  let A : SmoothAtlas Z.X.toSchPseudofunctor := ⟨U,p,sm,hs⟩
  obtain ⟨u,⟨l⟩⟩ := A.lift_geometricPoint ℂ ((q.left.app ⟨op S⟩).toFunctor.obj x)
  obtain ⟨d,-⟩ := bigJFixed_chart_square q.left p j i (sliceExtensionMap α) e
  obtain ⟨b,-⟩ := bigJFixed_slice_chart_cone α (twoFiberProduct.snd q.left p)
    (p ≫ i) (twoFiberProduct.fst q.left p ≫ j) d
  exact ⟨x,hx,⟨b ⟨S,⟨x,⟨⟨u⟩⟩,l.symm⟩⟩⟩⟩

end HodgeAtoms
