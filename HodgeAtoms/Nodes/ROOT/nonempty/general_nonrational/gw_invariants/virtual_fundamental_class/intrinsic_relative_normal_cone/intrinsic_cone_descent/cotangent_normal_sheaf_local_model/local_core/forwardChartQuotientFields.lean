module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_atlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardOverSlice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardChartAtlas
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory
namespace HodgeAtoms.Stack.CotangentLocal

universe uC uD vC vD

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Whiskering a slice comparison by a map of pseudofunctors commutes with projection
from the slice. -/
def sliceTotalComparison_whiskerLeft_proj {B : Type*} [Category* B]
    {Fq Gq : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{1, 2}} (q : B) (gam : Fq ⟶ Gq) :
    (map ((Over.forget q).op.toPseudofunctor.whiskerLeft gam) ⋙
        sliceTotalComparison Gq q ⋙
        CostructuredArrow.proj (Pseudofunctor.CoGrothendieck.forget Gq) q) ≅
      (sliceTotalComparison Fq q ⋙
        CostructuredArrow.proj (Pseudofunctor.CoGrothendieck.forget Fq) q ⋙ map gam) :=
  Iso.refl _

set_option backward.isDefEq.respectTransparency false in
/-- The last comparison isomorphism for a chart map represented along a slice
comparison: composition and whiskering of Grothendieck maps, the slice projection
lemma, and the comparison isomorphism. -/
def forwardPicard_last_iso {B₁ : Type uC} [Category.{vC} B₁] {B₂ : Type uD}
    [Category.{vD} B₂] {W F₂ Nf : LocallyDiscrete B₁ᵒᵖ ⥤ᵖ Cat.{0, 1}} (q : B₂)
    {Qd : LocallyDiscrete (Over q)ᵒᵖ ⥤ᵖ Cat.{1, 2}}
    {Q Qrep Pflat : LocallyDiscrete B₂ᵒᵖ ⥤ᵖ Cat.{1, 2}}
    (φ : W ⟶ F₂) (fst₁ : F₂ ⟶ Nf) (Gfun : W.CoGrothendieck ⥤ Qd.CoGrothendieck)
    (n : Nf.CoGrothendieck ⥤ Q.CoGrothendieck)
    (s : Qd ⟶ (Over.forget q).op.toPseudofunctor.comp Q)
    (cmp : Qd ⟶ (Over.forget q).op.toPseudofunctor.comp Qrep) (gam : Q ⟶ Qrep)
    (dmap : Qrep ⟶ Pflat)
    (α : map φ ⋙ map fst₁ ⋙ n ≅
      (Gfun ⋙ map s ⋙ sliceTotalComparison Q q ⋙
        CostructuredArrow.proj (Pseudofunctor.CoGrothendieck.forget Q) q))
    (hcmp : cmp ≅ s ≫ (Over.forget q).op.toPseudofunctor.whiskerLeft gam) :
    map (φ ≫ fst₁) ⋙ n ⋙ map gam ⋙ map dmap ≅
      Gfun ⋙ map cmp ⋙ sliceTotalComparison Qrep q ⋙
        CostructuredArrow.proj (Pseudofunctor.CoGrothendieck.forget Qrep) q ⋙ map dmap :=
  (Functor.isoWhiskerRight
      (Functor.isoWhiskerRight
        (Functor.isoWhiskerRight (Pseudofunctor.CoGrothendieck.mapCompIso φ fst₁) n)
        (map gam)) (map dmap)) ≪≫
    (Functor.isoWhiskerRight α (map gam ⋙ map dmap)) ≪≫
    (Functor.isoWhiskerRight
      (Functor.isoWhiskerLeft Gfun
        (Functor.isoWhiskerLeft (map s)
          (sliceTotalComparison_whiskerLeft_proj q gam).symm)) (map dmap)) ≪≫
    (Functor.isoWhiskerRight
      (Functor.isoWhiskerLeft Gfun
        (Functor.isoWhiskerRight
          (Pseudofunctor.CoGrothendieck.mapCompIso s
            ((Over.forget q).op.toPseudofunctor.whiskerLeft gam)).symm
          (sliceTotalComparison Qrep q ⋙
            CostructuredArrow.proj (Pseudofunctor.CoGrothendieck.forget Qrep) q)))
      (map dmap)) ≪≫
    (Functor.isoWhiskerRight
      (Functor.isoWhiskerLeft Gfun
        (Functor.isoWhiskerRight (coGrothendieckMapIso hcmp).symm
          (sliceTotalComparison Qrep q ⋙
            CostructuredArrow.proj (Pseudofunctor.CoGrothendieck.forget Qrep) q)))
      (map dmap))

set_option backward.isDefEq.respectTransparency false in
/-- A quotient stack over a chart that is equal to the translation quotient, with the
standard atlas and a chart map, has the atlas property and the comparison of the
translation quotient. -/
theorem chartQuotient_fields {U : Scheme.{0}} {I V : QuasicoherentSheaf U} (d : I ⟶ V)
    (hV : Scheme.Modules.isFiniteLocallyFree U V.obj) {Q₀ : StackOver U}
    (atlas₀ : (schemeStack ((relativeSpecSymmetricAlgebraAddGrp U).obj
      (op I)).X.left).toSchPseudofunctor ⟶ Q₀.X.toSchPseudofunctor)
    (qEq : Q₀ = conormalTranslationQuotient d)
    (ha : HEq atlas₀ (conormalTranslationQuotient_chartAtlas d hV).choose)
    {N : StackInGroupoids.{0}} {K E : Type*} [Category* K] [Category* E]
    (G : (conormalTranslationQuotient d).X.toSchPseudofunctor.CoGrothendieck ≌ K)
    (f₀ : Q₀.X.toSchPseudofunctor ⟶ N.toSchPseudofunctor)
    (φ : (conormalTranslationQuotient d).X.toSchPseudofunctor ⟶ N.toSchPseudofunctor)
    (hf : HEq f₀ φ) (n : N.toSchPseudofunctor.CoGrothendieck ⥤ E) (R : K ⥤ E)
    (i : map φ ⋙ n ≅ G.functor ⋙ R) :
    isConormalQuotientAtlasAlong d (conormalTranslationQuotient d) (qEq ▸ atlas₀)
        (𝟙 (StackOver.toOver (conormalTranslationQuotient d))) ∧
      Nonempty (map f₀ ⋙ n ≅
        (qEq ▸ G.functor : Q₀.X.toSchPseudofunctor.CoGrothendieck ⥤ K) ⋙ R) := by
  subst qEq
  cases ha
  cases hf
  exact ⟨conormalTranslationQuotient_chartAtlas_along_id d hV, ⟨i⟩⟩

end HodgeAtoms.Stack.CotangentLocal
