module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.slice
public import HodgeAtoms.Nodes.def.stack_layer.slice_extension.extension_along_inclusion
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

/-- Reindex a transformation between restrictions along a morphism of bases. -/
def reindexSliceRestriction {W B : Scheme.{0}} (b : W ⟶ B)
    (P Q : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0,1})
    (j : (Over.forget B).op.toPseudofunctor.comp P ⟶ (Over.forget B).op.toPseudofunctor.comp Q) :
    (Over.forget W).op.toPseudofunctor.comp P ⟶ (Over.forget W).op.toPseudofunctor.comp Q where
  app x := j.app ⟨op ((Over.map b).obj x.as.unop)⟩
  naturality f := j.naturality ((Over.map b).op.map f.as).toLoc
  naturality_naturality {x y f g} e := by
    obtain rfl := LocallyDiscrete.eq_of_hom e
    rw [show e = 𝟙 f from Subsingleton.elim _ _]
    simp
  naturality_id x := j.naturality_id ⟨op ((Over.map b).obj x.as.unop)⟩
  naturality_comp f g := j.naturality_comp ((Over.map b).op.map f.as).toLoc
    ((Over.map b).op.map g.as).toLoc

/-- The extension of the restriction to a scheme slice is compatible with
base change, with a specified identification on the canonical inclusions. -/
theorem exists_sliceRestriction_baseChange {W B : Scheme.{0}} (b : W ⟶ B)
    (P : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0,1}) :
    let A := (Over.forget W).op.toPseudofunctor.comp P
    let D := (Over.forget B).op.toPseudofunctor.comp P
    ∀ (hA : ∀ V, IsGroupoid (A.obj ⟨V⟩)) (sA : A.IsStack (Scheme.fppfTopology.over W))
      (hD : ∀ V, IsGroupoid (D.obj ⟨V⟩)) (sD : D.IsStack (Scheme.fppfTopology.over B))
      (i : A ⟶ (Over.forget W).op.toPseudofunctor.comp (sliceExtension A))
      (j : D ⟶ (Over.forget B).op.toPseudofunctor.comp (sliceExtension D)),
      IsSliceInclusion.{1,0,0,1} A i → IsSliceInclusion.{1,0,0,1} D j →
      let M := StackOver.ofSlice A hA sA
      let N := StackOver.ofSlice D hD sD
      ∃ (f : sliceExtension A ⟶ sliceExtension D)
        (e : f ≫ N.toBase ≅ M.toBase ≫ schemeStackMap b),
        IsTwoCartesianWithCell (F := N.X) (F' := M.X) N.toBase (schemeStackMap b) f M.toBase e ∧
        Nonempty (i ≫ (Over.forget W).op.toPseudofunctor.whiskerLeft f ≅
          reindexSliceRestriction b P (sliceExtension D) j) := by
  intro A D hA sA hD sD i j hi hj M N
  obtain ⟨f,⟨e⟩⟩ := exists_extension_of_sliceInclusion (V := sliceExtension D)
    (fun U => N.X.isGroupoid U.unop) hi (reindexSliceRestriction b P (sliceExtension D) j)
  suffices ∃ l : f ≫ N.toBase ≅ M.toBase ≫ schemeStackMap b,
      IsTwoCartesianWithCell (F := N.X) (F' := M.X) N.toBase (schemeStackMap b) f M.toBase l by
    obtain ⟨l,hl⟩ := this
    exact ⟨f,l,hl,⟨e⟩⟩
  refine isTwoCartesian_of_sliceInclusion b P hA sA hD sD f ?_
  intro V k
  let t := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨op (Over.mk k)⟩)
  exact ⟨Functor.isoWhiskerRight (eqToIso (hi.choose (Over.mk k))).symm (f.app ⟨op V⟩).toFunctor ≪≫
    t ≪≫ eqToIso (hj.choose ((Over.map b).obj (Over.mk k)))⟩

end HodgeAtoms.Stack
