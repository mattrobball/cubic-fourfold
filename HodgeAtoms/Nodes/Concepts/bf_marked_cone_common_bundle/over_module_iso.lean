module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_transport
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.ringed_reindex
public section
open CategoryTheory Opposite
namespace HodgeAtoms.Stack
variable {C D : Type 1} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}

set_option backward.isDefEq.respectTransparency false in
/-- Pushforward along a continuous functor commutes with restriction to a slice:
pushing forward and then restricting over `x` is restricting over the image point
and then pushing forward along the postcomposed slice functor. The comparison is
the identity on represented sections. -/
theorem markedOverModuleIso (F : D ⥤ C) [F.IsContinuous K J] {x : D} {z : C}
    [(Over.post (X := x) F).IsContinuous (K.over x) (J.over (F.obj x))]
    (j : F.obj x ≅ z) (R : Sheaf J RingCat.{1}) (S : Sheaf K RingCat.{1})
    (a : S.obj ≅ F.op ⋙ R.obj) :
    let T := Over.post (X := x) F ⋙ Over.map j.hom
    let b : (S.over x).obj ≅ T.op ⋙ (R.over z).obj := Functor.isoWhiskerLeft (Over.forget x).op a
    let L := SheafOfModules.pushforward.{1} (F := F) (R := R) (S := S) ⟨a.hom⟩
    let G := SheafOfModules.pushforward.{1} (F := T) (R := R.over z) (S := S.over x) ⟨b.hom⟩
    ∃ i : L ⋙ SheafOfModules.overFunctor S x ≅ SheafOfModules.overFunctor R z ⋙ G,
      ∀ M (V : Over x) m, (i.hom.app M).val.app (op V) m = m := by
  intro T b L G
  have hb : ∀ V : Over x, b.hom.app (op V) = a.hom.app (op V.left) := fun V => rfl
  have : (Over.forget x ⋙ F).IsContinuous (K.over x) J :=
    Functor.isContinuous_comp _ _ _ K _
  have : (T ⋙ Over.forget z).IsContinuous (K.over x) J :=
    Functor.isContinuous_comp _ _ _ (J.over z) _
  refine ⟨SheafOfModules.pushforwardComp (F := Over.forget x) (G := F) (S := S.over x)
        (R := S) (R' := R) (𝟙 (S.over x)) ⟨a.hom⟩ ≪≫
      SheafOfModules.pushforwardCongr (F := Over.forget x ⋙ F) ?_ ≪≫
      (SheafOfModules.pushforwardComp (F := T) (G := Over.forget z) (S := S.over x)
        (R := R.over z) (R' := R) ⟨b.hom⟩ (𝟙 (R.over z))).symm, ?_⟩
  · ext : 2
    simp
    funext V
    exact hb V.unop
  · intro M V m
    rfl

end HodgeAtoms.Stack
