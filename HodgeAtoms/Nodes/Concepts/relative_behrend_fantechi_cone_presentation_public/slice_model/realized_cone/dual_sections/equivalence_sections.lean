module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api

/-!
# Sections of a vector bundle along an equivalence of stacks

Let `e` be an equivalence from a stack `M` to a stack `X` and let `N` be a finite locally free module
on `X`. The sections of `N` over a point `x` are the sections of the pullback of `N` to `M` over the
image of `x` under the inverse of `e`.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w v u₁ v₁ u

/-- For an equivalence of pseudofunctors, the inverse followed by the equivalence is isomorphic to
the identity on total categories, by maps over the identity. -/
theorem exists_totalCounit {C : Type u₁} [Category.{v₁} C]
    {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, w}} (e : Bicategory.Equivalence F G) :
    ∃ τ : Pseudofunctor.CoGrothendieck.map e.inv ⋙ Pseudofunctor.CoGrothendieck.map e.hom ≅
        𝟭 G.CoGrothendieck, ∀ x, (τ.hom.app x).base = 𝟙 x.base := by
  refine ⟨(Pseudofunctor.CoGrothendieck.mapCompIso e.inv e.hom).symm ≪≫
    coGrothendieckMapIso e.counit ≪≫ Pseudofunctor.CoGrothendieck.mapIdIso G, fun x => ?_⟩
  have h1 : ((Pseudofunctor.CoGrothendieck.mapCompIso e.inv e.hom).inv.app x).base =
      𝟙 x.base := rfl
  have h2 : ((coGrothendieckMapIso e.counit).hom.app x).base = 𝟙 x.base := by
    rw [coGrothendieckMapIso_hom_app]
    rfl
  have h3 : ((Pseudofunctor.CoGrothendieck.mapIdIso G).hom.app x).base = 𝟙 x.base := rfl
  refine (congrArg₂ (fun (a b : x.base ⟶ x.base) => a ≫ b) h1
    (congrArg₂ (fun (a b : x.base ⟶ x.base) => a ≫ b) h2 h3)).trans ?_
  exact (Category.id_comp _).trans (Category.id_comp _)

/-- Pullback of functions along the identity. -/
theorem functions_map_eq_id {T : Scheme.{u}} {f : T ⟶ T} (hf : f = 𝟙 T) (a : Scheme.Γ.obj (op T)) :
    Scheme.Γ.map f.op a = a := by
  subst hf
  exact congrArg (fun t => t a) (Scheme.Γ.map_id (op T))

/-- The sections of a finite locally free module over a point are those of its pullback along an
equivalence over the image of the point under the inverse, naturally and linearly. The isomorphism is
the restriction along a map over the identity of the test scheme. -/
theorem exists_equivalence_sections_counit {M X : StackInGroupoids.{u}}
    (e : Bicategory.Equivalence M.toSchPseudofunctor X.toSchPseudofunctor) :
    ∃ (τ : Pseudofunctor.CoGrothendieck.map e.inv ⋙ Pseudofunctor.CoGrothendieck.map e.hom ≅
          𝟭 X.toSchPseudofunctor.CoGrothendieck)
      (w : ∀ N : StackFiniteLocallyFreeModule X, N.carrier.val.presheaf ≅
        (Pseudofunctor.CoGrothendieck.map e.inv).op ⋙
          (stackFiniteLocallyFree_pullback e.hom N).carrier.val.presheaf),
      (∀ x, (τ.hom.app x).base = 𝟙 x.base) ∧
      (∀ (N : StackFiniteLocallyFreeModule X) (x : X.toSchPseudofunctor.CoGrothendieck)
        (m : N.carrier.val.obj (op x)),
        (w N).hom.app (op x) m = N.carrier.val.map (τ.hom.app x).op m) ∧
      (∀ {N N' : StackFiniteLocallyFreeModule X} (δ : N.carrier ⟶ N'.carrier),
        (PresheafOfModules.toPresheaf _).map δ.val ≫ (w N').hom =
          (w N).hom ≫ Functor.whiskerLeft (Pseudofunctor.CoGrothendieck.map e.inv).op
            ((PresheafOfModules.toPresheaf _).map (stackFiniteLocallyFree_pullbackMap e.hom δ).val)) ∧
      ∀ (N : StackFiniteLocallyFreeModule X) (x : X.toSchPseudofunctor.CoGrothendieck)
        (a : Scheme.Γ.obj (op x.base)) (m : N.carrier.val.obj (op x)),
        (w N).hom.app (op x) ((show (ringCatSheaf (StackBigFlatSite.structureSheaf
            X.toSchPseudofunctor X.isGroupoid)).obj.obj (op x) from a) • m) =
          (show (ringCatSheaf (StackBigFlatSite.structureSheaf M.toSchPseudofunctor
              M.isGroupoid)).obj.obj (op ((Pseudofunctor.CoGrothendieck.map e.inv).obj x)) from a) •
            (show (stackFiniteLocallyFree_pullback e.hom N).carrier.val.obj
                (op ((Pseudofunctor.CoGrothendieck.map e.inv).obj x)) from
              (w N).hom.app (op x) m) := by
  obtain ⟨τ, hτ⟩ := exists_totalCounit e
  refine ⟨τ, fun N => Functor.isoWhiskerRight (NatIso.op τ) N.carrier.val.presheaf,
    hτ, fun N x m => rfl, fun {N N'} δ => ?_, fun N x a m => ?_⟩
  · refine NatTrans.ext (funext fun x => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun m => ?_))
    refine (PresheafOfModules.naturality_apply δ.val (τ.hom.app x.unop).op m).symm.trans ?_
    exact (congrArg (fun t => t.app (op ((Pseudofunctor.CoGrothendieck.map e.inv).obj x.unop))
      (N.carrier.val.map (τ.hom.app x.unop).op m))
        (stackFiniteLocallyFree_pullbackMap_val e.hom δ)).symm
  · refine (PresheafOfModules.map_smul N.carrier.val (τ.hom.app x).op _ m).trans ?_
    exact congrArg (fun r : (ringCatSheaf (StackBigFlatSite.structureSheaf
        X.toSchPseudofunctor X.isGroupoid)).obj.obj (op ((Pseudofunctor.CoGrothendieck.map e.hom).obj
          ((Pseudofunctor.CoGrothendieck.map e.inv).obj x))) =>
      r • N.carrier.val.map (τ.hom.app x).op m) (functions_map_eq_id (hτ x) a)

/-- The sections of a finite locally free module over a point are those of its pullback along an
equivalence over the image of the point under the inverse, naturally and linearly. -/
theorem exists_equivalence_sections {M X : StackInGroupoids.{u}}
    (e : Bicategory.Equivalence M.toSchPseudofunctor X.toSchPseudofunctor) :
    ∃ w : ∀ N : StackFiniteLocallyFreeModule X, N.carrier.val.presheaf ≅
        (Pseudofunctor.CoGrothendieck.map e.inv).op ⋙
          (stackFiniteLocallyFree_pullback e.hom N).carrier.val.presheaf,
      (∀ {N N' : StackFiniteLocallyFreeModule X} (δ : N.carrier ⟶ N'.carrier),
        (PresheafOfModules.toPresheaf _).map δ.val ≫ (w N').hom =
          (w N).hom ≫ Functor.whiskerLeft (Pseudofunctor.CoGrothendieck.map e.inv).op
            ((PresheafOfModules.toPresheaf _).map (stackFiniteLocallyFree_pullbackMap e.hom δ).val)) ∧
      ∀ (N : StackFiniteLocallyFreeModule X) (x : X.toSchPseudofunctor.CoGrothendieck)
        (a : Scheme.Γ.obj (op x.base)) (m : N.carrier.val.obj (op x)),
        (w N).hom.app (op x) ((show (ringCatSheaf (StackBigFlatSite.structureSheaf
            X.toSchPseudofunctor X.isGroupoid)).obj.obj (op x) from a) • m) =
          (show (ringCatSheaf (StackBigFlatSite.structureSheaf M.toSchPseudofunctor
              M.isGroupoid)).obj.obj (op ((Pseudofunctor.CoGrothendieck.map e.inv).obj x)) from a) •
            (show (stackFiniteLocallyFree_pullback e.hom N).carrier.val.obj
                (op ((Pseudofunctor.CoGrothendieck.map e.inv).obj x)) from
              (w N).hom.app (op x) m) := by
  obtain ⟨_, w, _, _, hw⟩ := exists_equivalence_sections_counit e
  exact ⟨w, hw⟩

end HodgeAtoms.Stack
