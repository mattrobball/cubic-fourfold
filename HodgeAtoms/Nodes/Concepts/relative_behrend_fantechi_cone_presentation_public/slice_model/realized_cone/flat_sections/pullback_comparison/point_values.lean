module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.flat_sections.point_values
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.flat_sections.directImage_sections
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.flat_sections.adjoint_sections

/-!
# Maps out of the pullback of a module, chart by chart, with point values

The sections over `q b` of the pullback of a module which come from sections over `p b` are the values
of the pulled back sections at the tautological point of the chart `b`.
-/

public section

open CategoryTheory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w v₁ u₁

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})] [HasSheafify K AddCommGrpCat.{w}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {R : Sheaf J CommRingCat.{w}} {T : Sheaf K CommRingCat.{w}}

/-- Sections over `p b` pull back to sections over `q b`, naturally in the module, and maps out of
the pullback of a module are the natural linear families of maps on the sections over `p b`. The
section over `q b` is the value of the pulled back section at the tautological point of the chart. -/
theorem exists_pullbackSection_pointValue (φ : Sheaf.RingedToposMorphism R T)
    {B : Type u₁} [Category.{v₁} B] (p : B ⥤ C) (q : B ⥤ D)
    [p.IsCoverDense J] [p.Full] [p.Faithful]
    (d : φ.geometric.R ⋙ sheafToPresheaf J (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj p.op ≅
      sheafToPresheaf K (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op) :
    ∃ σ : ∀ (E : SheafOfModules.{w} (ringCatSheaf R)) (b : B),
        E.val.obj (op (p.obj b)) → ((Sheaf.modulePullback R T φ).obj E).val.obj (op (q.obj b)),
      (∀ {E E' : SheafOfModules.{w} (ringCatSheaf R)} (f : E ⟶ E') (b : B)
        (m : E.val.obj (op (p.obj b))),
        ((Sheaf.modulePullback R T φ).map f).val.app (op (q.obj b)) (σ E b m) =
          σ E' b (f.val.app (op (p.obj b)) m)) ∧
      (∀ (E : SheafOfModules.{w} (ringCatSheaf R)) (N : SheafOfModules.{w} (ringCatSheaf T))
        (t t' : (Sheaf.modulePullback R T φ).obj E ⟶ N),
        (∀ (b : B) (m : E.val.obj (op (p.obj b))),
          t.val.app (op (q.obj b)) (σ E b m) = t'.val.app (op (q.obj b)) (σ E b m)) → t = t') ∧
      (∀ (E : SheafOfModules.{w} (ringCatSheaf R)) (N : SheafOfModules.{w} (ringCatSheaf T))
        (β : ∀ b : B, E.val.obj (op (p.obj b)) →+ N.val.obj (op (q.obj b)))
        (_ : ∀ {b b' : B} (g : b' ⟶ b) (m : E.val.obj (op (p.obj b))),
          β b' (E.val.map (p.map g).op m) = N.val.map (q.map g).op (β b m))
        (_ : ∀ (b : B) (r : (ringCatSheaf R).obj.obj (op (p.obj b))) (m : E.val.obj (op (p.obj b))),
          β b (r • m) = (show (ringCatSheaf T).obj.obj (op (q.obj b)) from
            (d.hom.app ((sheafCompose K (forget CommRingCat.{w})).obj T)).app (op b)
              ((((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction φ.geometric).homEquiv R T
                φ.structureMap).hom.app (op (p.obj b))).hom r)) • β b m),
        ∃ t : (Sheaf.modulePullback R T φ).obj E ⟶ N,
          ∀ (b : B) (m : E.val.obj (op (p.obj b))),
            t.val.app (op (q.obj b)) (σ E b m) = β b m) ∧
      ∀ (E : SheafOfModules.{w} (ringCatSheaf R)) (b : B)
        (P : (φ.geometric.L.obj ((presheafToSheaf J (Type w)).obj
          (yoneda.obj (p.obj b)))).obj.obj (op (q.obj b)))
        (_ : (geometricChartComparison p q φ.geometric d b).hom.app (op (q.obj b)) P =
          ((sheafificationAdjunction K (Type w)).unit.app (yoneda.obj (q.obj b))).app
            (op (q.obj b)) (𝟙 (q.obj b)))
        (m : E.val.obj (op (p.obj b))),
        σ E b m = modulePullbackPointValue φ E P m := by
  obtain ⟨e, he1, he2, he3, he4⟩ := exists_moduleDirectImage_sections_eq φ p q d
  let A := Sheaf.modulePullbackDirectImageAdjunction R T φ
  exact ⟨fun E b m => e _ b ((A.unit.app E).val.app (op (p.obj b)) m),
    fun f b m => adjoint_section_natural p q A e he1 f b m,
    fun E N t t' h => adjoint_hom_ext p q A e he1 t t' h,
    fun E N β h1 h2 => exists_adjoint_hom p q A e he1 he2 _
      (fun N b r x => he3 N b r _ rfl x) E N β h1 h2,
    fun E b P hP m => (he4 _ b _).trans
      (modulePullbackPointValue_of_geometricChartComparison φ p q d E b P hP m).symm⟩

end HodgeAtoms.Stack
