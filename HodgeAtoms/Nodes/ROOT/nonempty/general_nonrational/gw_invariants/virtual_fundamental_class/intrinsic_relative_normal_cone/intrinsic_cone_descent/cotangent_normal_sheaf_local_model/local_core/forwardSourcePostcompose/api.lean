module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardSourcePostcompose
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardSourcePostcompose

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory
namespace HodgeAtoms.Stack.CotangentLocal

universe u

variable {Base : Scheme.{u}} {Y W : StackInGroupoids.{u}}
  {ρ : W.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
  {pY : Y.toSchPseudofunctor ⟶ (schemeStack Base).toSchPseudofunctor}
  (B : HodgeAtoms.Cones.PointedContractingA1Action Y W ρ pY)
  {C : Type*} [Category* C] {J : GrothendieckTopology C}
  {O : Sheaf J CommRingCat.{1}}
  {Pm Pn : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat}
  (Lm : StructureSheafLinearPicardStack J O Pm)
  (Ln : StructureSheafLinearPicardStack J O Pn)
  (H : PicardStackMorphism Pm Pn
    (fun c => Lm.monoidal c.as.unop) (fun c => Ln.monoidal c.as.unop)
    (fun c => Lm.symmetric c.as.unop) (fun c => Ln.symmetric c.as.unop)
    (fun f => Lm.restrictionMonoidal f) (fun f => Ln.restrictionMonoidal f))
  (hH : PicardStackScalarCompatibility Lm Ln H)
  (V : W.toSchPseudofunctor.CoGrothendieck ⥤ Pm.CoGrothendieck)
  (r : ∀ w : W.toSchPseudofunctor.CoGrothendieck, Γ(w.base, ⊤) →
    O.obj.obj (op (V.obj w).base))
  (d : ∀ (w : W.toSchPseudofunctor.CoGrothendieck) (t : Γ(w.base, ⊤)),
    let y := V.obj w
    V.obj ⟨w.base, (B.m w.base t).obj w.fiber⟩ ≅
      ⟨y.base, (Lm.scalar y.base (r w t)).obj y.fiber⟩)
  (d0 : ∀ w : W.toSchPseudofunctor.CoGrothendieck,
    let y := V.obj w
    letI := Lm.monoidal y.base
    V.obj ⟨w.base, (B.zeroSection.app ⟨op w.base⟩).toFunctor.obj
        ((ρ.app ⟨op w.base⟩).toFunctor.obj w.fiber)⟩ ≅ ⟨y.base, 𝟙_ (Pm.obj ⟨op y.base⟩)⟩)

set_option backward.isDefEq.respectTransparency false in
/-- The base of the postcomposed scalar comparison is the base of the original comparison. -/
theorem normalScalarPostcomposeCmp_hom_base
    (w : W.toSchPseudofunctor.CoGrothendieck) (t : Γ(w.base, ⊤)) :
    ((normalScalarPostcomposeCmp B Lm Ln H hH V r d w t).hom).base =
      ((d w t).hom).base := by
  show ((d w t).hom).base ≫ 𝟙 (V.obj w).base = ((d w t).hom).base
  exact Category.comp_id _

set_option backward.isDefEq.respectTransparency false in
/-- The base of the postcomposed zero comparison is the base of the original comparison. -/
theorem normalScalarPostcomposeZeroCmp_hom_base
    (w : W.toSchPseudofunctor.CoGrothendieck) :
    ((normalScalarPostcomposeZeroCmp B Lm Ln H V d0 w).hom).base =
      ((d0 w).hom).base := by
  show ((d0 w).hom).base ≫ 𝟙 (V.obj w).base = ((d0 w).hom).base
  exact Category.comp_id _

set_option backward.isDefEq.respectTransparency false in
/-- The hom of the postcomposed zero comparison is the image of the original zero hom
under the Picard morphism, followed by the monoidal unit comparison. -/
theorem normalScalarPostcomposeZeroCmp_hom
    (w : W.toSchPseudofunctor.CoGrothendieck) :
    letI := Lm.monoidal (V.obj w).base
    letI := Ln.monoidal (V.obj w).base
    letI := H.braided ⟨op (V.obj w).base⟩
    (normalScalarPostcomposeZeroCmp B Lm Ln H V d0 w).hom =
      (Pseudofunctor.CoGrothendieck.map H.toStrongTrans).map (d0 w).hom ≫
        (Pseudofunctor.CoGrothendieck.ι Pn (V.obj w).base).map
          (Functor.OplaxMonoidal.η
            ((H.toStrongTrans.app ⟨op (V.obj w).base⟩).toFunctor)) := by
  simp only [normalScalarPostcomposeZeroCmp, Iso.trans_hom, Functor.mapIso_hom, asIso_hom]

end HodgeAtoms.Stack.CotangentLocal
