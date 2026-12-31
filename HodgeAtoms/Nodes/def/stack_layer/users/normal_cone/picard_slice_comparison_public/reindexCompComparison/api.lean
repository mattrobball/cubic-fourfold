module

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_slice_comparison_public.reindexCompComparison
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_slice_comparison_public.reindexCompComparison

public section

open CategoryTheory

namespace HodgeAtoms.Stack.PicardStackDiagram

/-- The component of `reindexCompComparison` at every object is the identity 1-morphism. -/
theorem reindexCompComparison_app {B B' B'' : Type*} [Category* B] [Category* B'] [Category* B'']
    (k : B' ⥤ B) (l : B'' ⥤ B') {P : PicardStackDiagram B} {hP : P.Transition}
    (X : LocallyDiscrete B'') :
    (reindexCompComparison k l (P := P) (hP := hP)).toStrongTrans.app X = 𝟙 _ := by
  rfl

/-- The naturality 2-isomorphism of `reindexCompComparison` at `f` is the right unitor composed
with the inverse left unitor, conjugated by `reindexCompComparison_app`. -/
theorem reindexCompComparison_naturality {B B' B'' : Type*} [Category* B] [Category* B']
    [Category* B''] (k : B' ⥤ B) (l : B'' ⥤ B') {P : PicardStackDiagram B} {hP : P.Transition}
    {X Y : LocallyDiscrete B''} (f : X ⟶ Y) :
    (reindexCompComparison k l (P := P) (hP := hP)).toStrongTrans.naturality f =
      eqToIso (congrArg (fun F => (P.reindex (l ⋙ k)).diagram.map f ≫ F)
        (reindexCompComparison_app k l Y)) ≪≫
      (Bicategory.rightUnitor (((P.reindex (l ⋙ k)).diagram.map f)) ≪≫
        (Bicategory.leftUnitor (((P.reindex k).reindex l).diagram.map f)).symm) ≪≫
      eqToIso (congrArg (fun F => F ≫ ((P.reindex k).reindex l).diagram.map f)
        (reindexCompComparison_app k l X).symm) := by
  exact (Iso.refl_trans _).symm.trans (congrArg (Iso.refl _ ≪≫ ·) (Iso.trans_refl _).symm)

/-- The braided structure on each component of `reindexCompComparison` is the canonical braided
structure of the identity functor. -/
theorem reindexCompComparison_braided {B B' B'' : Type*} [Category* B] [Category* B']
    [Category* B''] (k : B' ⥤ B) (l : B'' ⥤ B') {P : PicardStackDiagram B} {hP : P.Transition}
    (X : LocallyDiscrete B'') :
    letI := (P.reindex (l ⋙ k)).monoidal X
    letI := (P.reindex (l ⋙ k)).symmetric X
    HEq ((reindexCompComparison k l (P := P) (hP := hP)).braided X)
      (inferInstance : (𝟭 ((P.reindex (l ⋙ k)).diagram.obj X)).Braided) := by
  exact HEq.rfl

end HodgeAtoms.Stack.PicardStackDiagram
