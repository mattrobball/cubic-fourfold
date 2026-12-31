module
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction_object_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction_site_functor
public import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
import all HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction_object_map
import all HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction
public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms

namespace HodgeAtoms.Stack

universe u

theorem zariskiRestrictionObj_V (Y : SchPseudofunctor.{u}) (U : Scheme.{u})
    (u : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).StrongTrans Y)
    (hu : IsRepresentableWith (HoldsViaSome @Etale) u) (W : U.Opens) :
    (zariskiRestrictionObj Y U u hu W).V =
      AlgSpace.ofScheme.obj ((U.restrictFunctor ⋙ Over.forget U).obj W) := by
  rfl

theorem zariskiRestrictionObj_v (Y : SchPseudofunctor.{u}) (U : Scheme.{u})
    (u : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).StrongTrans Y)
    (hu : IsRepresentableWith (HoldsViaSome @Etale) u) (W : U.Opens) :
    (zariskiRestrictionObj Y U u hu W).v =
      (HodgeAtoms.Stack.ofPresheafHom
        (yoneda.map W.ι)).vcomp u := by
  rfl

theorem zariskiRestrictionObj_comparison_id_v (U : Scheme.{u}) (W : U.Opens) :
    let q := ((schemeEtaleComparisonFunctor U).obj (Scheme.Etale.mk (𝟙 U))).object
    (zariskiRestrictionObj (schemeStack U).toSchPseudofunctor U q.v q.isEtale W).v =
      (HodgeAtoms.Stack.ofPresheafHom
        (yoneda.map W.ι)).vcomp q.v := by
  rfl

theorem zariskiRestrictionObj_schemeStack_V
    (Y : SchPseudofunctor.{u}) (U : Scheme.{u})
    (u : ((schemeStack U).toSchPseudofunctor).StrongTrans Y)
    (hu : IsRepresentableWith (HoldsViaSome @Etale) u) (W : U.Opens) :
    (zariskiRestrictionObj Y U u hu W).V =
      AlgSpace.ofScheme.obj ((U.restrictFunctor ⋙ Over.forget U).obj W) := by
  rfl

theorem zariskiRestrictionObj_schemeStack_v {X : StackInGroupoids.{u}}
    (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) X)
    (hp : IsRepresentableWith (HoldsViaSome @Etale) p) (W : U.Opens) :
    (zariskiRestrictionObj X.toSchPseudofunctor U p hp W).v =
      (HodgeAtoms.Stack.ofPresheafHom
        (yoneda.map W.ι)).vcomp p := by
  rfl

/-- The coefficient map for Zariski restriction, before restricting module scalars. -/
noncomputable def zariskiRestrictionRingHom
    (Y : SchPseudofunctor.{u}) (U : Scheme.{u})
    (f : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).StrongTrans Y)
    (hf : IsRepresentableWith (HoldsViaSome @Etale) f)
    (W : U.Opensᵒᵖ) :
    U.ringCatSheaf.obj.obj W →+*
      ((zariskiRestrictionSiteFunctor Y U f hf).op ⋙ (structureSheaf Y).obj).obj W :=
  let G := zariskiRestrictionSiteFunctor Y U f hf
  ((toSheafify (etaleTopology Y)
      (structurePresheaf Y ⋙ forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).app
      (op (G.obj W.unop))).hom.comp
    ((representedGlobalSectionsEvaluation
      ((U.restrictFunctor ⋙ Over.forget U).obj W.unop)).symm.toRingHom.comp
      (U.restrictFunctorΓ.inv.app W).hom)

theorem zariskiRestrictionRingHom_apply
    (Y : SchPseudofunctor.{u}) (U : Scheme.{u})
    (f : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).StrongTrans Y)
    (hf : IsRepresentableWith (HoldsViaSome @Etale) f)
    (W : U.Opensᵒᵖ) (a : U.ringCatSheaf.obj.obj W) :
    zariskiRestrictionRingHom Y U f hf W a =
      (toSheafify (etaleTopology Y)
        (structurePresheaf Y ⋙ forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).app
        (op ((zariskiRestrictionSiteFunctor Y U f hf).obj W.unop))
        ((representedGlobalSectionsEvaluation
          ((U.restrictFunctor ⋙ Over.forget U).obj W.unop)).symm
          ((U.restrictFunctorΓ.inv.app W).hom a)) := by
  rfl

theorem zariskiRestrictionRingHom_naturality
    (Y : SchPseudofunctor.{u}) (U : Scheme.{u})
    (f : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).StrongTrans Y)
    (hf : IsRepresentableWith (HoldsViaSome @Etale) f)
    {W V : U.Opensᵒᵖ} (i : W ⟶ V) (a : U.ringCatSheaf.obj.obj W) :
    ((zariskiRestrictionSiteFunctor Y U f hf).op ⋙ (structureSheaf Y).obj).map i
        (zariskiRestrictionRingHom Y U f hf W a) =
      zariskiRestrictionRingHom Y U f hf V (U.ringCatSheaf.obj.map i a) :=
  openRestriction_ringNaturality Y U (zariskiRestrictionSiteFunctor Y U f hf)
    (fun _ => rfl) (fun _ => HEq.rfl)
    (fun W => (representedGlobalSectionsEvaluation
        ((U.restrictFunctor ⋙ Over.forget U).obj W)).symm.toRingHom.comp
      (U.restrictFunctorΓ.inv.app (op W)).hom)
    (fun _ _ _ _ => rfl) i.unop a

theorem zariskiRestriction_obj_val
    (Y : SchPseudofunctor.{u}) (U : Scheme.{u})
    (f : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).StrongTrans Y)
    (hf : IsRepresentableWith (HoldsViaSome @Etale) f)
    (M : SheafOfModules.{u + 1} (structureSheaf Y)) :
    ((zariskiRestriction Y U f hf).obj M).val =
      (zariskiPresheafModuleRestriction
        ((zariskiRestrictionSiteFunctor Y U f hf).op ⋙ (structureSheaf Y).obj)
        U.ringCatSheaf.obj (zariskiRestrictionRingHom Y U f hf)
        (zariskiRestrictionRingHom_naturality Y U f hf)).obj
        ((PresheafOfModules.pushforward₀ (zariskiRestrictionSiteFunctor Y U f hf)
          (structureSheaf Y).obj).obj M.val) := by
  rfl

theorem zariskiPresheafModuleRestriction_comp_restrictScalars.{v, w₁, w₂, c}
    {D : Type c} [Category.{v} D]
    (R : Dᵒᵖ ⥤ RingCat.{w₁}) (S : Dᵒᵖ ⥤ RingCat.{w₂}) (R' : Dᵒᵖ ⥤ RingCat.{w₁})
    (β : R' ⟶ R)
    (φ' : ∀ W, S.obj W →+* R'.obj W)
    (hφ' : ∀ {W V} (i : W ⟶ V) (r : S.obj W), R'.map i (φ' W r) = φ' V (S.map i r)) :
    ∃ (φ : ∀ W, S.obj W →+* R.obj W)
      (hφ : ∀ {W V} (i : W ⟶ V) (r : S.obj W), R.map i (φ W r) = φ V (S.map i r)),
      (PresheafOfModules.restrictScalars β ⋙ zariskiPresheafModuleRestriction R' S φ' hφ') =
        zariskiPresheafModuleRestriction R S φ hφ ∧
      ∀ W, φ W = (β.app W).hom.comp (φ' W) := by
  refine ⟨fun W => (β.app W).hom.comp (φ' W), ?_, ?_, fun W => rfl⟩
  · intro W V i r
    have hβ := congrFun (congrArg (fun f => f.hom) (β.naturality i)) (φ' W r)
    simp only [RingCat.hom_comp, RingHom.comp_apply] at hβ
    show (R.map i).hom ((β.app W).hom (φ' W r)) =
      (β.app V).hom (φ' V ((S.map i).hom r))
    rw [← hβ]
    congr 1
    exact hφ' i r
  · rfl

end HodgeAtoms.Stack
