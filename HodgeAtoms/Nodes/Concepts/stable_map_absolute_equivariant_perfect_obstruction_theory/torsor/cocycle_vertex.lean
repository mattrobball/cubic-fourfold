module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.module.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.triple
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.square_pullback_map
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.module_unit_face
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.cocycle_edge

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open Bicategory
attribute [local instance] Pseudofunctor.StrongTrans.homCategory

universe u

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

local notation "Mod(" X ")" =>
  SheafOfModules (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))

/-- The map induced around a pasted square whose cell is an equality on the
base side and an equality on the face side is the equality of the pulled-back
module, followed by the map induced around the inner square, followed by the
pullback of the face equality. -/
theorem squarePullbackMap_vertex {P X D T : StackInGroupoids.{u}}
    (hP : IsDeligneMumford P) (hX : IsDeligneMumford X) (hD : IsDeligneMumford D)
    (hT : IsDeligneMumford T)
    (p : StackInGroupoids.Hom P X) (τ : StackInGroupoids.Hom D T)
    {g₁ g₂ : StackInGroupoids.Hom D P} (hg : g₁ = g₂)
    {f₁ f₂ : StackInGroupoids.Hom T X} (hf : f₁ = f₂)
    (c₂ : Cell(D, X; g₂.vcomp p, τ.vcomp f₁)) {M : Mod(X)} :
    squarePullbackMap hP hX hD hT p f₂ g₁ τ
        (whiskerRightIso (B := SchPseudofunctor.{u}) (eqToIso hg) p ≪≫ c₂ ≪≫
          whiskerLeftIso (B := SchPseudofunctor.{u}) τ (eqToIso hf)) (𝟙 _) =
      eqToHom (congrArg (fun g => (dmModulePullback g hP hD).obj
          ((dmModulePullback p hX hP).obj M)) hg) ≫
        squarePullbackMap hP hX hD hT p f₁ g₂ τ c₂ (𝟙 _) ≫
          (dmModulePullback τ hT hD).map
            (eqToHom (congrArg (fun f => (dmModulePullback f hX hT).obj M) hf)) := by
  have hcell : eqToIso (congrArg (fun k => k.vcomp p) hg.symm) ≪≫
        (whiskerRightIso (B := SchPseudofunctor.{u}) (eqToIso hg) p ≪≫ c₂) = c₂ := by
    have hwr : ∀ {A B C : StackInGroupoids.{u}} {a₁ a₂ : StackInGroupoids.Hom A B}
        (e : a₁ = a₂) (b : StackInGroupoids.Hom B C),
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
            (eqToIso e) b =
          @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
            (congrArg (fun k => k.vcomp b) e) := by
      intro A B C a₁ a₂ e b
      subst e
      apply Iso.ext
      exact Bicategory.id_whiskerRight (B := SchPseudofunctor.{u}) a₁ b
    rw [← Iso.trans_assoc, hwr hg p, eqToIso_trans]
    have hrr : (congrArg (fun k => k.vcomp p) hg.symm).trans
        (congrArg (fun k => k.vcomp p) hg) = rfl := by subst hg; rfl
    rw [hrr, eqToIso_refl, Iso.refl_trans]
  rw [← Iso.trans_assoc, ← squarePullbackMap_whiskerLeft hP hX hD hT p (eqToIso hf) g₁ τ
        (whiskerRightIso (B := SchPseudofunctor.{u}) (eqToIso hg) p ≪≫ c₂) (𝟙 _),
    RestrictedModule.etalePullbackTwoIso_eqc hX hT hf M, Category.comp_id,
    squarePullbackMap_comp_map hP hX hD hT p f₁ g₁ τ
      (whiskerRightIso (B := SchPseudofunctor.{u}) (eqToIso hg) p ≪≫ c₂)
      (eqToHom (congrArg (fun f => (dmModulePullback f hX hT).obj M) hf)),
    squarePullbackMap_congr hP hX hD hT p f₁ hg τ
      (whiskerRightIso (B := SchPseudofunctor.{u}) (eqToIso hg) p ≪≫ c₂) (𝟙 _),
    dmModulePullbackCongr_hom_app hP hD hg ((dmModulePullback p hX hP).obj M), hcell,
    Category.assoc]


/-- The first vertex comparison for the kernel-pair cocycle: the source
square comparison at the first pair is the vertex identification followed by
the source square comparison at the composite pair and the face identification. -/
theorem dmModuleTransition_vertex1 {S : Scheme.{0}} {G : Over S} [GrpObj G] {X : StackOver S}
    {P Z : StackInGroupoids.{0}} (c : StackInGroupoids.Hom P Z)
    (p : StackInGroupoids.Hom P X.X) (act : DmStackGroupAction (G := G) X.X X.toBase)
    (O : DmTorsorActionOverlap c p act)
    (hX : IsDeligneMumford X.X) (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    {ht : IsDeligneMumford (tripDom (G := G) X.toBase)}
    (M : DifferentialStackModules X.X)
    {D : StackInGroupoids.{0}} (hD : IsDeligneMumford D)
    (i j k : StackInGroupoids.Hom D (twoFibreProductStack c c))
    (h₀ : i.vcomp (TauCeti.Stack.twoFiberProduct.fst.{1,0} c c) = k.vcomp (TauCeti.Stack.twoFiberProduct.fst.{1,0} c c))
    (τ : StackInGroupoids.Hom D (tripDom (G := G) X.toBase)) (ei : (i ≫ O.transition : D.toSchPseudofunctor ⟶ (groupSchemeActionProduct G X).X.toSchPseudofunctor) ≅ τ ≫ act.faceDrop) (ek : (k ≫ O.transition : D.toSchPseudofunctor ⟶ (groupSchemeActionProduct G X).X.toSchPseudofunctor) ≅ τ ≫ act.mulWhisker)
    (h1 : (associator (B := SchPseudofunctor.{0}) i (TauCeti.Stack.twoFiberProduct.fst.{1,0} c c) p ≪≫ whiskerLeftIso (B := SchPseudofunctor.{0}) i O.before ≪≫ (associator (B := SchPseudofunctor.{0}) i O.transition (groupSchemeActionProjectionPseudofunctor G X)).symm ≪≫ whiskerRightIso (B := SchPseudofunctor.{0}) ei (groupSchemeActionProjectionPseudofunctor G X) ≪≫ associator (B := SchPseudofunctor.{0}) τ act.faceDrop (groupSchemeActionProjectionPseudofunctor G X)) =
      whiskerRightIso (B := SchPseudofunctor.{0}) (eqToIso h₀) p ≪≫ (associator (B := SchPseudofunctor.{0}) k (TauCeti.Stack.twoFiberProduct.fst.{1,0} c c) p ≪≫ whiskerLeftIso (B := SchPseudofunctor.{0}) k O.before ≪≫ (associator (B := SchPseudofunctor.{0}) k O.transition (groupSchemeActionProjectionPseudofunctor G X)).symm ≪≫ whiskerRightIso (B := SchPseudofunctor.{0}) ek (groupSchemeActionProjectionPseudofunctor G X) ≪≫ associator (B := SchPseudofunctor.{0}) τ act.mulWhisker (groupSchemeActionProjectionPseudofunctor G X)) ≪≫ whiskerLeftIso (B := SchPseudofunctor.{0}) τ (eqToIso (act.mulWhisker_snd.trans act.faceDrop_snd.symm))) :
    squarePullbackMap hP hX hD ht p
        (act.faceDrop.vcomp (groupSchemeActionProjectionPseudofunctor G X))
        (i.vcomp (TauCeti.Stack.twoFiberProduct.fst.{1,0} c c)) τ
        (pasteSquareCells O.before ei) (𝟙 _) =
      eqToHom (congrArg (fun g => (dmModulePullback g hP hD).obj
          ((dmModulePullback p hX hP).obj M)) h₀) ≫
        squarePullbackMap hP hX hD ht p
          (act.mulWhisker.vcomp (groupSchemeActionProjectionPseudofunctor G X))
          (k.vcomp (TauCeti.Stack.twoFiberProduct.fst.{1,0} c c)) τ
          (pasteSquareCells O.before ek) (𝟙 _) ≫
        (dmModulePullback τ ht hD).map
          (eqToHom (congrArg (fun f => (dmModulePullback f hX ht).obj M) (act.mulWhisker_snd.trans act.faceDrop_snd.symm))) := by
  have h1' : pasteSquareCells O.before ei =
      whiskerRightIso (B := SchPseudofunctor.{0}) (eqToIso h₀) p ≪≫
        pasteSquareCells O.before ek ≪≫
        whiskerLeftIso (B := SchPseudofunctor.{0}) τ (eqToIso (act.mulWhisker_snd.trans act.faceDrop_snd.symm)) := h1
  rw [h1']
  exact squarePullbackMap_vertex hP hX hD ht p τ h₀ (act.mulWhisker_snd.trans act.faceDrop_snd.symm) (pasteSquareCells O.before ek)

/-- The second vertex comparison for the kernel-pair cocycle: the target
square comparison at the first pair is the vertex identification followed by
the source square comparison at the middle pair and the face identification. -/
theorem dmModuleTransition_vertex2 {S : Scheme.{0}} {G : Over S} [GrpObj G] {X : StackOver S}
    {P Z : StackInGroupoids.{0}} (c : StackInGroupoids.Hom P Z)
    (p : StackInGroupoids.Hom P X.X) (act : DmStackGroupAction (G := G) X.X X.toBase)
    (O : DmTorsorActionOverlap c p act)
    (hX : IsDeligneMumford X.X) (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    {ht : IsDeligneMumford (tripDom (G := G) X.toBase)}
    (M : DifferentialStackModules X.X)
    {D : StackInGroupoids.{0}} (hD : IsDeligneMumford D)
    (i j k : StackInGroupoids.Hom D (twoFibreProductStack c c))
    (h₁ : i.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1,0} c c) = j.vcomp (TauCeti.Stack.twoFiberProduct.fst.{1,0} c c))
    (τ : StackInGroupoids.Hom D (tripDom (G := G) X.toBase)) (ei : (i ≫ O.transition : D.toSchPseudofunctor ⟶ (groupSchemeActionProduct G X).X.toSchPseudofunctor) ≅ τ ≫ act.faceDrop) (ej : (j ≫ O.transition : D.toSchPseudofunctor ⟶ (groupSchemeActionProduct G X).X.toSchPseudofunctor) ≅ τ ≫ (act.assoc.vcomp act.actWhisker))
    (h2 : (associator (B := SchPseudofunctor.{0}) i (TauCeti.Stack.twoFiberProduct.snd.{1,0} c c) p ≪≫ whiskerLeftIso (B := SchPseudofunctor.{0}) i O.afterAction ≪≫ (associator (B := SchPseudofunctor.{0}) i O.transition act.smul).symm ≪≫ whiskerRightIso (B := SchPseudofunctor.{0}) ei act.smul ≪≫ associator (B := SchPseudofunctor.{0}) τ act.faceDrop act.smul) =
      whiskerRightIso (B := SchPseudofunctor.{0}) (eqToIso h₁) p ≪≫ (associator (B := SchPseudofunctor.{0}) j (TauCeti.Stack.twoFiberProduct.fst.{1,0} c c) p ≪≫ whiskerLeftIso (B := SchPseudofunctor.{0}) j O.before ≪≫ (associator (B := SchPseudofunctor.{0}) j O.transition (groupSchemeActionProjectionPseudofunctor G X)).symm ≪≫ whiskerRightIso (B := SchPseudofunctor.{0}) ej (groupSchemeActionProjectionPseudofunctor G X) ≪≫ associator (B := SchPseudofunctor.{0}) τ (act.assoc.vcomp act.actWhisker) (groupSchemeActionProjectionPseudofunctor G X)) ≪≫ whiskerLeftIso (B := SchPseudofunctor.{0}) τ (eqToIso (equivariantLinearization_hbq S G act))) :
    squarePullbackMap hP hX hD ht p (act.faceDrop.vcomp act.smul)
        (i.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1,0} c c)) τ
        (pasteSquareCells O.afterAction ei) (𝟙 _) =
      eqToHom (congrArg (fun g => (dmModulePullback g hP hD).obj
          ((dmModulePullback p hX hP).obj M)) h₁) ≫
        squarePullbackMap hP hX hD ht p
          ((act.assoc.vcomp act.actWhisker).vcomp
            (groupSchemeActionProjectionPseudofunctor G X))
          (j.vcomp (TauCeti.Stack.twoFiberProduct.fst.{1,0} c c)) τ
          (pasteSquareCells O.before ej) (𝟙 _) ≫
        (dmModulePullback τ ht hD).map
          (eqToHom (congrArg (fun f => (dmModulePullback f hX ht).obj M)
            (equivariantLinearization_hbq S G act))) := by
  have h2' : pasteSquareCells O.afterAction ei =
      whiskerRightIso (B := SchPseudofunctor.{0}) (eqToIso h₁) p ≪≫
        pasteSquareCells O.before ej ≪≫
        whiskerLeftIso (B := SchPseudofunctor.{0}) τ (eqToIso (equivariantLinearization_hbq S G act)) := h2
  rw [h2']
  exact squarePullbackMap_vertex hP hX hD ht p τ h₁ (equivariantLinearization_hbq S G act) (pasteSquareCells O.before ej)

/-- The third vertex comparison for the kernel-pair cocycle: the target
square comparison at the middle pair is the vertex identification followed by
the target square comparison at the composite pair and the face identification. -/
theorem dmModuleTransition_vertex3 {S : Scheme.{0}} {G : Over S} [GrpObj G] {X : StackOver S}
    {P Z : StackInGroupoids.{0}} (c : StackInGroupoids.Hom P Z)
    (p : StackInGroupoids.Hom P X.X) (act : DmStackGroupAction (G := G) X.X X.toBase)
    (O : DmTorsorActionOverlap c p act)
    (hX : IsDeligneMumford X.X) (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    {ht : IsDeligneMumford (tripDom (G := G) X.toBase)}
    (M : DifferentialStackModules X.X)
    {D : StackInGroupoids.{0}} (hD : IsDeligneMumford D)
    (i j k : StackInGroupoids.Hom D (twoFibreProductStack c c))
    (h₂ : j.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1,0} c c) = k.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1,0} c c))
    (τ : StackInGroupoids.Hom D (tripDom (G := G) X.toBase)) (ej : (j ≫ O.transition : D.toSchPseudofunctor ⟶ (groupSchemeActionProduct G X).X.toSchPseudofunctor) ≅ τ ≫ (act.assoc.vcomp act.actWhisker)) (ek : (k ≫ O.transition : D.toSchPseudofunctor ⟶ (groupSchemeActionProduct G X).X.toSchPseudofunctor) ≅ τ ≫ act.mulWhisker)
    (h3 : (associator (B := SchPseudofunctor.{0}) j (TauCeti.Stack.twoFiberProduct.snd.{1,0} c c) p ≪≫ whiskerLeftIso (B := SchPseudofunctor.{0}) j O.afterAction ≪≫ (associator (B := SchPseudofunctor.{0}) j O.transition act.smul).symm ≪≫ whiskerRightIso (B := SchPseudofunctor.{0}) ej act.smul ≪≫ associator (B := SchPseudofunctor.{0}) τ (act.assoc.vcomp act.actWhisker) act.smul) =
      whiskerRightIso (B := SchPseudofunctor.{0}) (eqToIso h₂) p ≪≫ (associator (B := SchPseudofunctor.{0}) k (TauCeti.Stack.twoFiberProduct.snd.{1,0} c c) p ≪≫ whiskerLeftIso (B := SchPseudofunctor.{0}) k O.afterAction ≪≫ (associator (B := SchPseudofunctor.{0}) k O.transition act.smul).symm ≪≫ whiskerRightIso (B := SchPseudofunctor.{0}) ek act.smul ≪≫ associator (B := SchPseudofunctor.{0}) τ act.mulWhisker act.smul) ≪≫ whiskerLeftIso (B := SchPseudofunctor.{0}) τ (eqToIso act.mul_smul)) :
    squarePullbackMap hP hX hD ht p
        ((act.assoc.vcomp act.actWhisker).vcomp act.smul)
        (j.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1,0} c c)) τ
        (pasteSquareCells O.afterAction ej) (𝟙 _) =
      eqToHom (congrArg (fun g => (dmModulePullback g hP hD).obj
          ((dmModulePullback p hX hP).obj M)) h₂) ≫
        squarePullbackMap hP hX hD ht p (act.mulWhisker.vcomp act.smul)
          (k.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1,0} c c)) τ
          (pasteSquareCells O.afterAction ek) (𝟙 _) ≫
        (dmModulePullback τ ht hD).map
          (eqToHom (congrArg (fun f => (dmModulePullback f hX ht).obj M) act.mul_smul)) := by
  have h3' : pasteSquareCells O.afterAction ej =
      whiskerRightIso (B := SchPseudofunctor.{0}) (eqToIso h₂) p ≪≫
        pasteSquareCells O.afterAction ek ≪≫
        whiskerLeftIso (B := SchPseudofunctor.{0}) τ (eqToIso act.mul_smul) := h3
  rw [h3']
  exact squarePullbackMap_vertex hP hX hD ht p τ h₂ act.mul_smul (pasteSquareCells O.afterAction ek)


end HodgeAtoms
