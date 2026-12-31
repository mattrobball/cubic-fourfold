module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.pull
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.unit.api
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.cocycle.api
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.pairing
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.pairing_face


public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_dual.api

import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_dual.api

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.MonoidalCategory CategoryTheory.ExactPairing
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms


attribute [local instance] framePullbackMonoidal

set_option backward.isDefEq.respectTransparency false in
/-- The comparison of iterated pullbacks transports a pair of evaluation-compatible morphisms to evaluation-compatible morphisms over the composite stack maps. -/
theorem framePairingPullbackHom
    {X Y Z : StackInGroupoids.{0}} (f g : StackInGroupoids.Hom Y X)
    (s : StackInGroupoids.Hom Z Y)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    {A B : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    [ExactPairing A B]
    {v : (dmModulePullback f hX hY).obj B ⟶ (dmModulePullback g hX hY).obj B}
    {u : (dmModulePullback f hX hY).obj A ⟶ (dmModulePullback g hX hY).obj A}
    (h : (v ⊗ₘ u) ≫ framePullbackEvaluation g hX hY (ε_ A B) =
      framePullbackEvaluation f hX hY (ε_ A B)) :
    (dmModulePullbackHom s hZ hY hX v ⊗ₘ dmModulePullbackHom s hZ hY hX u) ≫
      framePullbackEvaluation (s.vcomp g) hX hZ (ε_ A B) =
      framePullbackEvaluation (s.vcomp f) hX hZ (ε_ A B) := by
  rw [dmModulePullbackHom_def, dmModulePullbackHom_def]
  exact framePairingPullbackFace f g s hX hY hZ (ε_ A B) h

set_option backward.isDefEq.respectTransparency false in
/-- For an evaluation-compatible pair of arrows along equal stack maps, the second arrow is a transported identity if the first one is. -/
theorem framePairingUnitHEq
    {X Z : StackInGroupoids.{0}} (hX : IsDeligneMumford X) (hZ : IsDeligneMumford Z)
    {A B : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    [ExactPairing A B]
    {i j k : StackInGroupoids.Hom Z X} (hi : k = i) (hj : j = k)
    (u : (dmModulePullback i hX hZ).obj A ⟶ (dmModulePullback j hX hZ).obj A)
    (v : (dmModulePullback i hX hZ).obj B ⟶ (dmModulePullback j hX hZ).obj B)
    (hu : (v ⊗ₘ u) ≫ framePullbackEvaluation j hX hZ (ε_ A B) =
      framePullbackEvaluation i hX hZ (ε_ A B))
    (h : HEq u (𝟙 ((dmModulePullback k hX hZ).obj A))) :
    HEq v (𝟙 ((dmModulePullback k hX hZ).obj B)) := by
  subst i j
  rw [eq_of_heq h] at hu
  apply heq_of_eq
  apply framePairingCancelPullback (A := A) (B := B) k hX hZ (𝟙 _)
  rw [hu]
  simp

set_option backward.isDefEq.respectTransparency false in
/-- A triangle of evaluation-compatible pairs of arrows over identified stack maps commutes on the duals when it commutes on the original modules and the direct arrow is invertible. -/
theorem framePairingCocycleHEq
    {X Z : StackInGroupoids.{0}} (hX : IsDeligneMumford X) (hZ : IsDeligneMumford Z)
    {A B : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    [ExactPairing A B]
    {i j k l m n : StackInGroupoids.Hom Z X} (hm : j = n) (ha : i = k) (hb : l = m)
    (u : (dmModulePullback i hX hZ).obj A ⟶ (dmModulePullback j hX hZ).obj A)
    (v : (dmModulePullback i hX hZ).obj B ⟶ (dmModulePullback j hX hZ).obj B)
    (hu : (v ⊗ₘ u) ≫ framePullbackEvaluation j hX hZ (ε_ A B) =
      framePullbackEvaluation i hX hZ (ε_ A B))
    (w : (dmModulePullback k hX hZ).obj A ⟶ (dmModulePullback l hX hZ).obj A)
    (x : (dmModulePullback k hX hZ).obj B ⟶ (dmModulePullback l hX hZ).obj B)
    (hw : (x ⊗ₘ w) ≫ framePullbackEvaluation l hX hZ (ε_ A B) =
      framePullbackEvaluation k hX hZ (ε_ A B))
    (y : (dmModulePullback m hX hZ).obj A ⟶ (dmModulePullback n hX hZ).obj A)
    (z : (dmModulePullback m hX hZ).obj B ⟶ (dmModulePullback n hX hZ).obj B)
    (hy : (z ⊗ₘ y) ≫ framePullbackEvaluation n hX hZ (ε_ A B) =
      framePullbackEvaluation m hX hZ (ε_ A B))
    [IsIso u]
    (h : HEq u (w ≫ eqToHom (congrArg (fun a => (dmModulePullback a hX hZ).obj A) hb) ≫ y)) :
    HEq v (x ≫ eqToHom (congrArg (fun a => (dmModulePullback a hX hZ).obj B) hb) ≫ z) := by
  subst n k m
  simp only [eqToHom_refl, Category.id_comp, heq_eq_eq] at h ⊢
  have hh := framePairingComp hw hy
  rw [← h] at hh
  exact framePairingCancelPullback (A := A) (B := B) j hX hZ u v (x ≫ z) (hu.trans hh.symm)

set_option backward.isDefEq.respectTransparency false in
/-- The unit equation for pulled-back maps passes to a pair of dual maps preserving evaluation. -/
theorem framePairingUnitTransport
    {X Y : StackInGroupoids.{0}} (q f : StackInGroupoids.Hom Y X)
    (hX : IsDeligneMumford X) (hP : IsDeligneMumford Y)
    (s : StackInGroupoids.Hom X Y)
    (hs : Pseudofunctor.StrongTrans.id X.toSchPseudofunctor = s.vcomp q)
    (hf : s.vcomp f = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    {A B : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    [ExactPairing A B]
    (u : (dmModulePullback q hX hP).obj A ≅ (dmModulePullback f hX hP).obj A) (v : (dmModulePullback q hX hP).obj B ≅ (dmModulePullback f hX hP).obj B)
    (h : (v.hom ⊗ₘ u.hom) ≫ framePullbackEvaluation f hX hP (ε_ A B) = framePullbackEvaluation q hX hP (ε_ A B))
    (hu : HEq (dmModulePullbackHom s hX hP hX u.hom)
      (𝟙 ((dmModulePullback (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX hX).obj A))) :
    HEq (dmModulePullbackHom s hX hP hX v.hom)
      (𝟙 ((dmModulePullback (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX hX).obj B)) := by
  exact framePairingUnitHEq (A := A) (B := B) hX hX hs hf _ _
    (framePairingPullbackHom q f s hX hP hX (u := u.hom) (v := v.hom) h) hu

set_option backward.isDefEq.respectTransparency false in
/-- The cocycle equation for pulled-back maps passes to a pair of dual maps preserving evaluation. -/
theorem framePairingCocycleTransport
    {X Y Z : StackInGroupoids.{0}} (q f : StackInGroupoids.Hom Y X)
    (hX : IsDeligneMumford X) (hP : IsDeligneMumford Y)
    (hD : IsDeligneMumford Z) (m b r : StackInGroupoids.Hom Z Y)
    (hm : m.vcomp q = r.vcomp q) (ha : m.vcomp f = b.vcomp f) (hb : b.vcomp q = r.vcomp f)
    {A B : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    [ExactPairing A B]
    (u : (dmModulePullback q hX hP).obj A ≅ (dmModulePullback f hX hP).obj A) (v : (dmModulePullback q hX hP).obj B ≅ (dmModulePullback f hX hP).obj B)
    (h : (v.hom ⊗ₘ u.hom) ≫ framePullbackEvaluation f hX hP (ε_ A B) = framePullbackEvaluation q hX hP (ε_ A B))
    (hu : HEq (dmModulePullbackHom m hD hP hX u.inv)
      (dmModulePullbackHom b hD hP hX u.inv ≫
        eqToHom (congrArg (fun k => (dmModulePullback k hX hD).obj A) hb) ≫
        dmModulePullbackHom r hD hP hX u.inv)) :
    HEq (dmModulePullbackHom m hD hP hX v.inv)
      (dmModulePullbackHom b hD hP hX v.inv ≫
        eqToHom (congrArg (fun k => (dmModulePullback k hX hD).obj B) hb) ≫
        dmModulePullbackHom r hD hP hX v.inv) := by
  have hi := framePairingInverse v u h
  have face (s : StackInGroupoids.Hom Z Y) :=
    framePairingPullbackHom f q s hX hP hD (u := u.inv) (v := v.inv) hi
  have : IsIso (dmModulePullbackHom m hD hP hX u.inv) := by
    rw [dmModulePullbackHom_def]
    infer_instance
  exact framePairingCocycleHEq (A := A) (B := B) hX hD hm ha hb
    _ _ (face m) _ _ (face b) _ _ (face r) hu

variable {S : Scheme.{0}} {T : Over S} [GrpObj T] {X : StackInGroupoids.{0}}
    {t : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X) (a : DmStackGroupAction (G := T) X t)
    (hP : IsDeligneMumford (groupSchemeActionProduct T ⟨X,t⟩).X)
    (hD : IsDeligneMumford (tripDom (G := T) t)) {A B : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))} [ExactPairing A B]


set_option backward.isDefEq.respectTransparency false in
/-- A dual isomorphism compatible with evaluation satisfies the unit law when the original isomorphism does. -/
theorem framePairingUnitLaw
    (u : (dmModulePullback (groupSchemeActionProjectionPseudofunctor T ⟨X,t⟩) hX hP).obj A ≅ (dmModulePullback a.smul hX hP).obj A) (v : (dmModulePullback (groupSchemeActionProjectionPseudofunctor T ⟨X,t⟩) hX hP).obj B ≅ (dmModulePullback a.smul hX hP).obj B)
    (h : (v.hom ⊗ₘ u.hom) ≫ framePullbackEvaluation a.smul hX hP (ε_ A B) = framePullbackEvaluation (groupSchemeActionProjectionPseudofunctor T ⟨X,t⟩) hX hP (ε_ A B))
    (hu : twoTermUnitLaw S T hX a hP u) : twoTermUnitLaw S T hX a hP v := by
  apply twoTermUnitLaw_of_pullbackHom_heq_id hX a hP v
  exact framePairingUnitTransport (X := X) (Y := (groupSchemeActionProduct T ⟨X,t⟩).X)
    (groupSchemeActionProjectionPseudofunctor T ⟨X,t⟩) a.smul hX hP
    a.unitMap a.unitMap_snd.symm a.one_smul u v h (twoTermUnitLaw_pullbackHom hX a hP u hu)

set_option backward.isDefEq.respectTransparency false in
/-- A dual isomorphism compatible with evaluation satisfies the cocycle law when the original isomorphism does. -/
theorem framePairingCocycleLaw
    (u : (dmModulePullback (groupSchemeActionProjectionPseudofunctor T ⟨X,t⟩) hX hP).obj A ≅ (dmModulePullback a.smul hX hP).obj A) (v : (dmModulePullback (groupSchemeActionProjectionPseudofunctor T ⟨X,t⟩) hX hP).obj B ≅ (dmModulePullback a.smul hX hP).obj B)
    (h : (v.hom ⊗ₘ u.hom) ≫ framePullbackEvaluation a.smul hX hP (ε_ A B) = framePullbackEvaluation (groupSchemeActionProjectionPseudofunctor T ⟨X,t⟩) hX hP (ε_ A B))
    (hu : twoTermCocycleLaw S T hX a hP hD u) : twoTermCocycleLaw S T hX a hP hD v := by
  refine twoTermCocycleLaw_of_pullbackHom_heq hX a hP hD v rfl rfl rfl rfl rfl
    (equivariantLinearization_hbq S T a) (θ := v.inv) HEq.rfl ?_
  exact framePairingCocycleTransport (X := X) (Y := (groupSchemeActionProduct T ⟨X,t⟩).X)
    (Z := tripDom (G := T) t) (groupSchemeActionProjectionPseudofunctor T ⟨X,t⟩) a.smul hX hP hD
    a.mulWhisker (a.assoc.vcomp a.actWhisker) a.faceDrop
    (a.mulWhisker_snd.trans a.faceDrop_snd.symm) a.mul_smul
    (equivariantLinearization_hbq S T a) u v h
    (twoTermCocycleLaw_pullbackHom hX a hP hD u rfl rfl rfl rfl rfl
      (equivariantLinearization_hbq S T a) (θ := u.inv) HEq.rfl hu)

set_option backward.isDefEq.respectTransparency false in
/-- A right dual of a linearized étale module on a Deligne–Mumford stack admits a linearization for the same action. -/
theorem dmLinearizedRightDual
    (l : DmStackModuleLinearization S T hX a hP hD A) :
    Nonempty (DmStackModuleLinearization S T hX a hP hD B) := by
  let : ExactPairing ((dmModulePullback (groupSchemeActionProjectionPseudofunctor T ⟨X,t⟩) hX hP).obj A) ((dmModulePullback (groupSchemeActionProjectionPseudofunctor T ⟨X,t⟩) hX hP).obj B) := (dmModulePullback (groupSchemeActionProjectionPseudofunctor T ⟨X,t⟩) hX hP).mapExactPairing A B
  let : ExactPairing ((dmModulePullback a.smul hX hP).obj A) ((dmModulePullback a.smul hX hP).obj B) := (dmModulePullback a.smul hX hP).mapExactPairing A B
  obtain ⟨v,h⟩ := framePairingLift (A := (dmModulePullback (groupSchemeActionProjectionPseudofunctor T ⟨X,t⟩) hX hP).obj B)
    (B := (dmModulePullback a.smul hX hP).obj B) l.lin
  simp only [Functor.mapExactPairing_evaluation] at h
  refine ⟨⟨v,?_,?_⟩⟩
  · exact framePairingUnitLaw hX a hP l.lin v h l.unit
  · exact framePairingCocycleLaw hX a hP hD l.lin v h l.cocycle

end HodgeAtoms
