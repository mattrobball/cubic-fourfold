module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.closed_tuples
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.closed_tuples
public section
open CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms.Stack
universe v w

variable {U V X Y : Type w} [Category.{v} U] [Category.{v} V] [Category.{v} X] [Category.{v} Y]
    {I : Type} {a : U ⥤ X} {b : V ⥤ Y} (f : X ⥤ Y) (k : U ⥤ V)
    (e : ∀ u, f.obj (a.obj u) ≅ b.obj (k.obj u))

theorem cechTuple_closedMap_eq (x : RelativeCechFibre (𝟭 X) a I) :
    cechTuple_closedMap f k e x =
  let θ (i : I) := Iso.refl (f.obj x.fst) ≪≫ f.mapIso (show x.fst ≅ a.obj (x.snd i) from
    ⟨x.iso.hom i, x.iso.inv i, congrFun x.iso.hom_inv_id i, congrFun x.iso.inv_hom_id i⟩) ≪≫ e (x.snd i)
  ⟨f.obj x.fst, fun i => k.obj (x.snd i),
    ⟨fun i => (θ i).hom, fun i => (θ i).inv,
      funext fun i => (θ i).hom_inv_id, funext fun i => (θ i).inv_hom_id⟩⟩ := by
  simp only [Iso.refl_trans]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem cechTuple_closedMap_twist (x : RelativeCechFibre (𝟭 X) a I)
    (c : f.obj x.fst ≅ f.obj x.fst) :
  let θ (i : I) := c ≪≫ f.mapIso (show x.fst ≅ a.obj (x.snd i) from
    ⟨x.iso.hom i, x.iso.inv i, congrFun x.iso.hom_inv_id i, congrFun x.iso.inv_hom_id i⟩) ≪≫ e (x.snd i)
  let y : RelativeCechFibre (𝟭 Y) b I :=
    ⟨f.obj x.fst, fun i => k.obj (x.snd i),
    ⟨fun i => (θ i).hom, fun i => (θ i).inv,
      funext fun i => (θ i).hom_inv_id, funext fun i => (θ i).inv_hom_id⟩⟩
  Nonempty (y ≅ cechTuple_closedMap f k e x) := by
  intro θ y
  refine ⟨CategoricalPullback.mkIso c (Iso.refl _) ?_⟩
  funext i
  change c.hom ≫ f.map (x.iso.hom i) ≫ (e (x.snd i)).hom =
    (c.hom ≫ f.map (x.iso.hom i) ≫ (e (x.snd i)).hom) ≫ b.map (𝟙 _)
  erw [b.map_id, Category.comp_id]

end HodgeAtoms.Stack
