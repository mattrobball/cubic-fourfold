module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_inverse_direct_adjunction
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.flat_sections.directImage_sections
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.flat_sections.adjoint_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1

import StacksFrontier.AlgebraicGeometry.Spaces.SheafOfDifferentialsBaseChange

public section

open CategoryTheory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w v₁ u₁

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})] [HasWeakSheafify K AddCommGrpCat.{w}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {R : Sheaf J CommRingCat.{w}} {T : Sheaf K CommRingCat.{w}}

/-- The unit is invertible if bijectivity on chart sections detects isomorphisms,
these sections identify linearly with
the sections of a module on the other site and chartwise surjections from
the pullback to that module are isomorphisms. -/
theorem bijective_unit_of_chart_sections (φ : Sheaf.RingedToposMorphism R T)
    {B : Type u₁} [Category.{v₁} B] (p : B ⥤ C) (q : B ⥤ D)
    [p.IsCoverDense J] [p.Full] [p.Faithful]
    (d : φ.geometric.R ⋙ sheafToPresheaf J (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj p.op ≅
      sheafToPresheaf K (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op)
    (E : SheafOfModules.{w} (ringCatSheaf R)) (N : SheafOfModules.{w} (ringCatSheaf T))
        (β : ∀ b : B, E.val.obj (op (p.obj b)) ≃+ N.val.obj (op (q.obj b)))
        (h₁ : ∀ {b b' : B} (g : b' ⟶ b) (m : E.val.obj (op (p.obj b))),
          β b' (E.val.map (p.map g).op m) = N.val.map (q.map g).op (β b m))
        (h₂ : ∀ (b : B) (r : (ringCatSheaf R).obj.obj (op (p.obj b))) (m : E.val.obj (op (p.obj b))),
          β b (r • m) = (show (ringCatSheaf T).obj.obj (op (q.obj b)) from
            (d.hom.app ((sheafCompose K (forget CommRingCat.{w})).obj T)).app (op b)
              ((((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction φ.geometric).homEquiv R T
                φ.structureMap).hom.app (op (p.obj b))).hom r)) • β b m)
    (hiso : ∀ t : (Sheaf.modulePullback R T φ).obj E ⟶ N,
      (∀ b, Function.Surjective (t.val.app (op (q.obj b)))) → IsIso t)
    (detect : ∀ {Y : SheafOfModules.{w} (ringCatSheaf R)} (f : E ⟶ Y),
      (∀ b : B, Function.Bijective (f.val.app (op (p.obj b)))) → IsIso f) :
    IsIso ((Sheaf.modulePullbackDirectImageAdjunction R T φ).unit.app E) := by
  apply detect
  intro b
  change Function.Bijective (((Sheaf.modulePullbackDirectImageAdjunction R T φ).unit.app E).val.app
      (op (p.obj b)))
  obtain ⟨e, he1, he2, he3⟩ := exists_moduleDirectImage_sections φ p q d
  let A := Sheaf.modulePullbackDirectImageAdjunction R T φ
  obtain ⟨t, ht⟩ := exists_adjoint_hom p q A e he1 he2 _
    (fun N b r x => he3 N b r _ rfl x) E N (fun b => (β b).toAddMonoidHom) h₁ h₂
  have : IsIso t := by
    apply hiso t
    intro a y
    obtain ⟨x, rfl⟩ := (β a).surjective y
    exact ⟨_, ht a x⟩
  have h := Stacks.SheafOfModules.bijective_app_of_isIso t (op (q.obj b))
  refine ⟨fun x y hxy => (β b).injective ?_, fun y => ?_⟩
  · exact (ht b x).symm.trans ((congrArg (fun z => t.val.app (op (q.obj b))
      (e _ b z)) hxy).trans (ht b y))
  · obtain ⟨x, hx⟩ := (β b).surjective (t.val.app (op (q.obj b)) (e _ b y))
    exact ⟨x, (e _ b).injective (h.1 ((ht b x).trans hx))⟩

end HodgeAtoms.Stack
