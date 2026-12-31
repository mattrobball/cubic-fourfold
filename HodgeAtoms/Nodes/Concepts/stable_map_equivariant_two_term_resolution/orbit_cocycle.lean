module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.PresentationSquare
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.TorusStableMapPostcompositionAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector

import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.orbit.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq

import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.cocycle_trivial.api

import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.linearization_cocycle_transport

public noncomputable section

open Opposite CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory

/-- Conjugating a morphism by two compatible linearizations commutes
with passage from the multiplication face to iterated faces. -/
theorem orbitCocycleConjugate {C E Z : Type*} [Category C] [Category E] [Category Z]
    (P A : C ⥤ E) (M D R : E ⥤ Z)
    (γ : P ⋙ M ≅ P ⋙ R) (δ : P ⋙ D ≅ A ⋙ R) (e : A ⋙ M ≅ A ⋙ D)
    {B F : C} (b : P.obj B ≅ A.obj B) (l : P.obj F ≅ A.obj F)
    (hb : M.map b.inv ≫ γ.hom.app B =
      e.hom.app B ≫ D.map b.inv ≫ δ.hom.app B ≫ R.map b.inv)
    (hl : M.map l.inv ≫ γ.hom.app F =
      e.hom.app F ≫ D.map l.inv ≫ δ.hom.app F ≫ R.map l.inv)
    (v : B ⟶ F) :
    let x := b.hom ≫ A.map v ≫ l.inv
    γ.inv.app B ≫ M.map x ≫ γ.hom.app F =
      R.map b.hom ≫ δ.inv.app B ≫ D.map x ≫ δ.hom.app F ≫ R.map l.inv := by
  have h : (M.mapIso b).symm ≪≫ γ.app B =
      e.app B ≪≫ (D.mapIso b).symm ≪≫ δ.app B ≪≫ (R.mapIso b).symm := Iso.ext hb
  have hi := congrArg Iso.inv h
  have hn : M.map (A.map v) ≫ e.hom.app F = e.hom.app B ≫ D.map (A.map v) :=
    e.hom.naturality v
  simp only [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_hom, Iso.app_inv] at hi
  intro x
  dsimp only [x]
  simp only [Functor.map_comp, Category.assoc]
  rw [hl, ← Category.assoc, hi]
  simp only [Category.assoc, reassoc_of% hn, Iso.inv_hom_id_app_assoc]

universe u

/-- For a diagram of three faces, linearizations satisfying the expanded
component equality conjugate any morphism compatibly with the faces. -/
theorem dmOrbitCocycle_general
    {X P R : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hP : IsDeligneMumford P) (hR : IsDeligneMumford R)
    (a q : StackInGroupoids.Hom P X) (m b rr : StackInGroupoids.Hom R P)
    (hmq : Pseudofunctor.StrongTrans.vcomp m q = Pseudofunctor.StrongTrans.vcomp rr q)
    (hmul : Pseudofunctor.StrongTrans.vcomp m a = Pseudofunctor.StrongTrans.vcomp b a)
    (hba : Pseudofunctor.StrongTrans.vcomp b q = Pseudofunctor.StrongTrans.vcomp rr a)
    (L : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) → Type (u+1))
    (lin : ∀ {H : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}, L H →
      ((dmModulePullback q hX hP).obj H ≅ (dmModulePullback a hX hP).obj H))
    (Law : ∀ {H : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))},
      ((dmModulePullback q hX hP).obj H ≅ (dmModulePullback a hX hP).obj H) → Prop)
    (hlaw : ∀ {H} (l : L H), Law (lin l))
    (hexp : ∀ {H : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
      (i : (dmModulePullback q hX hP).obj H ≅ (dmModulePullback a hX hP).obj H) (_ : Law i),
      (dmModulePullbackComp m a hR hP hX).inv.app H ≫
        (dmModulePullback m hP hR).map i.inv ≫
        (dmModulePullbackComp m q hR hP hX).hom.app H ≫
        eqToHom (congrArg (fun k => (dmModulePullback k hX hR).obj H) hmq) =
      (eqToHom (congrArg (fun k => (dmModulePullback k hX hR).obj H) hmul) ≫
          (dmModulePullbackComp b a hR hP hX).inv.app H ≫
          (dmModulePullback b hP hR).map i.inv ≫
          (dmModulePullbackComp b q hR hP hX).hom.app H) ≫
        eqToHom (congrArg (fun k => (dmModulePullback k hX hR).obj H) hba) ≫
        ((dmModulePullbackComp rr a hR hP hX).inv.app H ≫
          (dmModulePullback rr hP hR).map i.inv ≫
          (dmModulePullbackComp rr q hR hP hX).hom.app H)) :
    let Q := dmModulePullback q hX hP
    let A := dmModulePullback a hX hP
    let M := dmModulePullback m hP hR
    let D := dmModulePullback b hP hR
    let R' := dmModulePullback rr hP hR
    ∃ (γ : Q ⋙ M ≅ Q ⋙ R') (δ : Q ⋙ D ≅ A ⋙ R'),
      ∀ {B F : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))} (u : L B) (l : L F) (v : B ⟶ F),
        let b₀ := lin u
        let l₀ := lin l
        let x := b₀.hom ≫ A.map v ≫ l₀.inv
        γ.inv.app B ≫ M.map x ≫ γ.hom.app F =
          R'.map b₀.hom ≫ δ.inv.app B ≫ D.map x ≫ δ.hom.app F ≫ R'.map l₀.inv := by
    intro Q A M D R'
    let γ := dmModulePullbackComp m q hR hP hX ≪≫
      dmModulePullbackCongr hX hR hmq ≪≫ (dmModulePullbackComp rr q hR hP hX).symm
    let δ := dmModulePullbackComp b q hR hP hX ≪≫
      dmModulePullbackCongr hX hR hba ≪≫ (dmModulePullbackComp rr a hR hP hX).symm
    let e := dmModulePullbackComp m a hR hP hX ≪≫
      dmModulePullbackCongr hX hR hmul ≪≫ (dmModulePullbackComp b a hR hP hX).symm
    refine ⟨γ, δ, ?_⟩
    intro B F u l v
    exact orbitCocycleConjugate Q A M D R' γ δ e (lin u) (lin l)
      (orbitCocycleFaces hX hP hR a q m b rr hmq hmul hba B (lin u) (hexp (lin u) (hlaw u)))
      (orbitCocycleFaces hX hP hR a q m b rr hmq hmul hba F (lin l) (hexp (lin l) (hlaw l))) v

/-- The linearization law over a general base gives conjugation along the action faces. -/
theorem orbitCocycleAction {S : Scheme.{u}} {X : StackInGroupoids.{u}}
    {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X) (G : Over S) [GrpObj G]
    (a : DmStackGroupAction (G := G) X toBase)
    (hp : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (ht : IsDeligneMumford (tripDom (G := G) toBase)) :
    let P := dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hp
    let A := dmModulePullback a.smul hX hp
    let L := DmStackModuleLinearization S G hX a hp ht
    let M := dmModulePullback a.mulWhisker hp ht
    let D := dmModulePullback (Pseudofunctor.StrongTrans.vcomp a.assoc a.actWhisker) hp ht
    let R' := dmModulePullback a.faceDrop hp ht
    ∃ (γ : P ⋙ M ≅ P ⋙ R') (δ : P ⋙ D ≅ A ⋙ R'),
      ∀ {B F : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))} (b : L B) (l : L F) (v : B ⟶ F),
        let b₀ : P.obj B ≅ A.obj B := b.lin
        let l₀ : P.obj F ≅ A.obj F := l.lin
        let x := b₀.hom ≫ A.map v ≫ l₀.inv
        γ.inv.app B ≫ M.map x ≫ γ.hom.app F =
          R'.map b₀.hom ≫ δ.inv.app B ≫ D.map x ≫ δ.hom.app F ≫ R'.map l₀.inv :=
  by
  refine @dmOrbitCocycle_general X (groupSchemeActionProduct G ⟨X, toBase⟩).X
    (tripDom (G := G) toBase) hX hp ht a.smul
    (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) a.mulWhisker
    (Pseudofunctor.StrongTrans.vcomp a.assoc a.actWhisker) a.faceDrop
    (a.mulWhisker_snd.trans a.faceDrop_snd.symm) a.mul_smul
    (equivariantLinearization_hbq S G a) (DmStackModuleLinearization S G hX a hp ht)
    (@DmStackModuleLinearization.lin S G _ X toBase hX a hp ht)
    (@twoTermCocycleLaw S G _ X toBase hX a hp ht)
    (@DmStackModuleLinearization.cocycle S G _ X toBase hX a hp ht)
    ?_
  intro H i hi
  have hexp := twoTermCocycleLaw_expanded S G hX a hp ht i hi
  have hHH : HEq H H := HEq.refl H
  refine cocycleEquation_congr hexp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_
  · exact dmModulePullback_obj_congr rfl (vcomp_heq_of_heq rfl rfl HEq.rfl) hHH
  · exact dmModulePullback_obj_congr rfl (HEq.rfl)
      (heq_of_eq (dmModulePullback_obj_congr rfl HEq.rfl hHH))
  · exact dmModulePullback_obj_congr rfl (HEq.rfl)
      (heq_of_eq (dmModulePullback_obj_congr rfl HEq.rfl hHH))
  · exact dmModulePullback_obj_congr rfl (vcomp_heq_of_heq rfl rfl HEq.rfl) hHH
  · exact dmModulePullback_obj_congr rfl (vcomp_heq_of_heq rfl rfl HEq.rfl) hHH
  · exact dmModulePullback_obj_congr rfl (vcomp_heq_of_heq rfl rfl HEq.rfl) hHH
  · exact dmModulePullback_obj_congr rfl (HEq.rfl)
      (heq_of_eq (dmModulePullback_obj_congr rfl HEq.rfl hHH))
  · exact dmModulePullback_obj_congr rfl (HEq.rfl)
      (heq_of_eq (dmModulePullback_obj_congr rfl HEq.rfl hHH))
  · exact dmModulePullback_obj_congr rfl (vcomp_heq_of_heq rfl rfl HEq.rfl) hHH
  · exact dmModulePullback_obj_congr rfl (vcomp_heq_of_heq rfl rfl HEq.rfl) hHH
  · exact dmModulePullback_obj_congr rfl (HEq.rfl)
      (heq_of_eq (dmModulePullback_obj_congr rfl HEq.rfl hHH))
  · exact dmModulePullback_obj_congr rfl (HEq.rfl)
      (heq_of_eq (dmModulePullback_obj_congr rfl HEq.rfl hHH))
  · exact dmModulePullbackComp_inv_app_heq rfl rfl HEq.rfl hHH
  · exact dmModulePullback_map_heq rfl (dmModulePullback_obj_congr rfl HEq.rfl hHH)
      (dmModulePullback_obj_congr rfl HEq.rfl hHH) (HEq.refl i.inv)
  · exact dmModulePullbackComp_hom_app_heq rfl rfl HEq.rfl hHH
  · exact dmModulePullbackComp_inv_app_heq rfl rfl HEq.rfl hHH
  · exact dmModulePullback_map_heq rfl (dmModulePullback_obj_congr rfl HEq.rfl hHH)
      (dmModulePullback_obj_congr rfl HEq.rfl hHH) (HEq.refl i.inv)
  · exact dmModulePullbackComp_hom_app_heq rfl rfl HEq.rfl hHH
  · exact dmModulePullbackComp_inv_app_heq rfl rfl HEq.rfl hHH
  · exact dmModulePullback_map_heq rfl (dmModulePullback_obj_congr rfl HEq.rfl hHH)
      (dmModulePullback_obj_congr rfl HEq.rfl hHH) (HEq.refl i.inv)
  · exact dmModulePullbackComp_hom_app_heq rfl rfl HEq.rfl hHH
  · exact eqToHom_heq_of_eq (dmModulePullback_obj_congr rfl (vcomp_heq_of_heq rfl rfl HEq.rfl) hHH)
      (dmModulePullback_obj_congr rfl (vcomp_heq_of_heq rfl rfl HEq.rfl) hHH) _ _
  · exact eqToHom_heq_of_eq (dmModulePullback_obj_congr rfl (vcomp_heq_of_heq rfl rfl HEq.rfl) hHH)
      (dmModulePullback_obj_congr rfl (vcomp_heq_of_heq rfl rfl HEq.rfl) hHH) _ _
  · exact eqToHom_heq_of_eq (dmModulePullback_obj_congr rfl (vcomp_heq_of_heq rfl rfl HEq.rfl) hHH)
      (dmModulePullback_obj_congr rfl (vcomp_heq_of_heq rfl rfl HEq.rfl) hHH) _ _



set_option cleanup.letToHave false in
/-- For a smooth affine group of finite presentation acting on a complex DM stack with DM action and triple products there are natural isomorphisms comparing the projection after the multiplication and inner faces and the intermediate action and projection. Under these comparisons the pullback of a conjugated module morphism by multiplication is the iterated conjugation. -/
theorem dmOrbitCocycle {X : StackOver (Spec (CommRingCat.of ℂ))}
    (hX : IsDeligneMumford X.X)
    (T : Grp (Over (Spec (.of ℂ))))
    [IsAffineHom T.X.hom] [Smooth T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    (a : DmStackGroupAction (G := T.X) X.X X.toBase)
    (hp : IsDeligneMumford (groupSchemeActionProduct T.X X).X)
    (ht : IsDeligneMumford (tripDom (G := T.X) X.toBase)) :
    let S := Spec (CommRingCat.of ℂ)
    let R := ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)
    let P := dmModulePullback (groupSchemeActionProjectionPseudofunctor T.X X) hX hp
    let A := dmModulePullback a.smul hX hp
    let L := DmStackModuleLinearization S T.X hX a hp ht
    let M := dmModulePullback a.mulWhisker hp ht
    let D := dmModulePullback (Pseudofunctor.StrongTrans.vcomp a.assoc a.actWhisker) hp ht
    let R' := dmModulePullback a.faceDrop hp ht
    ∃ (γ : P ⋙ M ≅ P ⋙ R') (δ : P ⋙ D ≅ A ⋙ R'),
      ∀ {B F : DifferentialStackModules X.X} (b : L B) (l : L F) (v : B ⟶ F),
        let b₀ : P.obj B ≅ A.obj B := b.lin
        let l₀ : P.obj F ≅ A.obj F := l.lin
        let x := b₀.hom ≫ A.map v ≫ l₀.inv
        γ.inv.app B ≫ M.map x ≫ γ.hom.app F =
          R'.map b₀.hom ≫ δ.inv.app B ≫ D.map x ≫ δ.hom.app F ≫ R'.map l₀.inv := by
  cases X
  exact orbitCocycleAction hX T.X a hp ht

end HodgeAtoms
