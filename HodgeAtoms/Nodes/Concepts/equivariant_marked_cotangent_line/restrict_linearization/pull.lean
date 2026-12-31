module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_assoc.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

namespace HodgeAtoms

local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp

/-- Conjugate a morphism `F M ⟶ G N` by a functor `K` and two composition isomorphisms. -/
private def conjugateHom {A B C : Type*} [Category* A] [Category* B] [Category* C]
    (F G : A ⥤ B) (K : B ⥤ C) {F' G' : A ⥤ C} (α : F ⋙ K ≅ F') (β : G ⋙ K ≅ G')
    {M N : A} (lin : F.obj M ⟶ G.obj N) : F'.obj M ⟶ G'.obj N :=
  α.inv.app M ≫ K.map lin ≫ β.hom.app N

/-- Pull a morphism `p^* M ⟶ q^* N` of modules on `D` back along `k : T ⟶ D`, as a morphism
`(k ≫ p)^* M ⟶ (k ≫ q)^* N`. -/
def dmModulePullbackHom {T D X : StackInGroupoids.{u}} (k : StackInGroupoids.Hom T D)
    (hT : IsDeligneMumford T) (hD : IsDeligneMumford D) (hX : IsDeligneMumford X)
    {p q : StackInGroupoids.Hom D X} {M N : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback p hX hD).obj M ⟶ (dmModulePullback q hX hD).obj N) :
    (dmModulePullback (k ≫ₛ p) hX hT).obj M ⟶ (dmModulePullback (k ≫ₛ q) hX hT).obj N :=
  conjugateHom (dmModulePullback p hX hD) (dmModulePullback q hX hD) (dmModulePullback k hD hT)
    (dmModulePullbackComp k p hT hD hX) (dmModulePullbackComp k q hT hD hX) lin

theorem dmModulePullbackHom_def {T D X : StackInGroupoids.{u}} (k : StackInGroupoids.Hom T D)
    (hT : IsDeligneMumford T) (hD : IsDeligneMumford D) (hX : IsDeligneMumford X)
    {p q : StackInGroupoids.Hom D X} {M N : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback p hX hD).obj M ⟶ (dmModulePullback q hX hD).obj N) :
    dmModulePullbackHom k hT hD hX lin =
      (dmModulePullbackComp k p hT hD hX).inv.app M ≫
        (dmModulePullback k hD hT).map lin ≫ (dmModulePullbackComp k q hT hD hX).hom.app N := by
  unfold dmModulePullbackHom conjugateHom
  rfl

theorem dmModulePullbackHom_comp {T D X : StackInGroupoids.{u}} (k : StackInGroupoids.Hom T D)
    (hT : IsDeligneMumford T) (hD : IsDeligneMumford D) (hX : IsDeligneMumford X)
    {p q r : StackInGroupoids.Hom D X} {M N P : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (a : (dmModulePullback p hX hD).obj M ⟶ (dmModulePullback q hX hD).obj N)
    (b : (dmModulePullback q hX hD).obj N ⟶ (dmModulePullback r hX hD).obj P) :
    dmModulePullbackHom k hT hD hX (a ≫ b) =
      dmModulePullbackHom k hT hD hX a ≫ dmModulePullbackHom k hT hD hX b := by
  simp only [dmModulePullbackHom_def, Functor.map_comp, Category.assoc]
  erw [Iso.hom_inv_id_app_assoc]

theorem dmModulePullbackHom_eqToHom {T D X : StackInGroupoids.{u}} (k : StackInGroupoids.Hom T D)
    (hT : IsDeligneMumford T) (hD : IsDeligneMumford D) (hX : IsDeligneMumford X)
    {p q : StackInGroupoids.Hom D X} (h : p = q) (M : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) :
    dmModulePullbackHom k hT hD hX
        (eqToHom (congrArg (fun r => (dmModulePullback r hX hD).obj M) h)) =
      eqToHom (congrArg (fun r => (dmModulePullback (k ≫ₛ r) hX hT).obj M) h) := by
  subst h
  simp only [eqToHom_refl, dmModulePullbackHom_def, CategoryTheory.Functor.map_id]
  exact Iso.inv_hom_id_app _ _

theorem dmModulePullbackHom_heq {T D X : StackInGroupoids.{u}}
    {k k' : StackInGroupoids.Hom T D} (hk : k = k')
    (hT : IsDeligneMumford T) (hD : IsDeligneMumford D) (hX : IsDeligneMumford X)
    {p p' q q' : StackInGroupoids.Hom D X} (hp : p = p') (hq : q = q') {M N : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    {lin : (dmModulePullback p hX hD).obj M ⟶ (dmModulePullback q hX hD).obj N}
    {lin' : (dmModulePullback p' hX hD).obj M ⟶ (dmModulePullback q' hX hD).obj N}
    (h : HEq lin lin') :
    HEq (dmModulePullbackHom k hT hD hX lin) (dmModulePullbackHom k' hT hD hX lin') := by
  subst hk hp hq
  cases eq_of_heq h
  rfl

/-- Conjugating twice, by `K` and then by `J`, is conjugating once by their composite. -/
private theorem conjugateHom_heq_conjugateHom_conjugateHom
    {A B C E : Type*} [Category* A] [Category* B] [Category* C] [Category* E]
    (P Q : A ⥤ B) (K : B ⥤ C) (J : C ⥤ E) {JK : B ⥤ E} (κ : K ⋙ J ≅ JK)
    {KP KQ : A ⥤ C} (ap : P ⋙ K ≅ KP) (aq : Q ⋙ K ≅ KQ)
    {Lp Lq L'p L'q : A ⥤ E} (bp : P ⋙ JK ≅ Lp) (bq : Q ⋙ JK ≅ Lq)
    (cp : KP ⋙ J ≅ L'p) (cq : KQ ⋙ J ≅ L'q) (ep : Lp = L'p) (eq : Lq = L'q)
    (gp : Lp ≅ L'p) (gq : Lq ≅ L'q) (hgp : gp = eqToIso ep) (hgq : gq = eqToIso eq)
    {M N : A} (lin : P.obj M ⟶ Q.obj N)
    (hp : J.map (ap.hom.app M) ≫ cp.hom.app M =
      κ.hom.app (P.obj M) ≫ bp.hom.app M ≫ gp.hom.app M)
    (hq : J.map (aq.hom.app N) ≫ cq.hom.app N =
      κ.hom.app (Q.obj N) ≫ bq.hom.app N ≫ gq.hom.app N) :
    HEq (conjugateHom P Q JK bp bq lin)
      (conjugateHom KP KQ J cp cq (conjugateHom P Q K ap aq lin)) := by
  subst ep eq
  rw [eqToIso_refl] at hgp hgq
  subst hgp hgq
  simp only [Iso.refl_hom, NatTrans.id_app, Category.comp_id] at hp hq
  have h : J.mapIso (ap.app M) ≪≫ cp.app M = κ.app (P.obj M) ≪≫ bp.app M := Iso.ext hp
  have hp' : cp.inv.app M ≫ J.map (ap.inv.app M) = bp.inv.app M ≫ κ.inv.app (P.obj M) :=
    congrArg Iso.inv h
  have nat : J.map (K.map lin) ≫ κ.hom.app (Q.obj N) = κ.hom.app (P.obj M) ≫ JK.map lin :=
    κ.hom.naturality lin
  apply heq_of_eq
  unfold conjugateHom
  rw [J.map_comp, J.map_comp, Category.assoc, Category.assoc, hq, reassoc_of% hp',
    reassoc_of% nat, Iso.inv_hom_id_app_assoc]

/-- Pulling back along a composite is pulling back twice, up to the identification of the
two bracketings. -/
theorem dmModulePullbackHom_vcomp {T E D X : StackInGroupoids.{u}}
    (j : StackInGroupoids.Hom T E) (k : StackInGroupoids.Hom E D)
    (hT : IsDeligneMumford T) (hE : IsDeligneMumford E) (hD : IsDeligneMumford D)
    (hX : IsDeligneMumford X)
    {p q : StackInGroupoids.Hom D X} {M N : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback p hX hD).obj M ⟶ (dmModulePullback q hX hD).obj N) :
    HEq (dmModulePullbackHom (j ≫ₛ k) hT hD hX lin)
      (dmModulePullbackHom j hT hE hX (dmModulePullbackHom k hE hD hX lin)) := by
  exact conjugateHom_heq_conjugateHom_conjugateHom
    (dmModulePullback p hX hD) (dmModulePullback q hX hD) (dmModulePullback k hD hE)
    (dmModulePullback j hE hT) (dmModulePullbackComp j k hT hE hD)
    (dmModulePullbackComp k p hE hD hX) (dmModulePullbackComp k q hE hD hX)
    (dmModulePullbackComp (j ≫ₛ k) p hT hD hX) (dmModulePullbackComp (j ≫ₛ k) q hT hD hX)
    (dmModulePullbackComp j (k ≫ₛ p) hT hE hX) (dmModulePullbackComp j (k ≫ₛ q) hT hE hX)
    (congrArg (fun r => dmModulePullback r hX hT)
      (Category.assoc (obj := StackInGroupoids.{u}) j k p))
    (congrArg (fun r => dmModulePullback r hX hT)
      (Category.assoc (obj := StackInGroupoids.{u}) j k q))
    (dmModulePullbackCongr hX hT (Category.assoc (obj := StackInGroupoids.{u}) j k p))
    (dmModulePullbackCongr hX hT (Category.assoc (obj := StackInGroupoids.{u}) j k q))
    (dmModulePullbackCongr_def hX hT _) (dmModulePullbackCongr_def hX hT _) lin
    (dmModulePullbackComp_assoc j k p hT hE hD hX
      (Category.assoc (obj := StackInGroupoids.{u}) j k p) M)
    (dmModulePullbackComp_assoc j k q hT hE hD hX
      (Category.assoc (obj := StackInGroupoids.{u}) j k q) N)

/-- A morphism `lin'` that is `lin` pulled back along `k`, pulled back along `j`, is `lin`
pulled back along `j ≫ k`. -/
theorem dmModulePullbackHom_heq_of_vcomp_eq {T D' D X : StackInGroupoids.{u}}
    {j : StackInGroupoids.Hom T D'} {k : StackInGroupoids.Hom D' D}
    {f : StackInGroupoids.Hom T D} (hf : j ≫ₛ k = f)
    (hT : IsDeligneMumford T) (hD' : IsDeligneMumford D') (hD : IsDeligneMumford D)
    (hX : IsDeligneMumford X)
    {p q : StackInGroupoids.Hom D X} {p' q' : StackInGroupoids.Hom D' X}
    (hp : p' = k ≫ₛ p) (hq : q' = k ≫ₛ q) {M N : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    {lin : (dmModulePullback p hX hD).obj M ⟶ (dmModulePullback q hX hD).obj N}
    {lin' : (dmModulePullback p' hX hD').obj M ⟶ (dmModulePullback q' hX hD').obj N}
    (h : HEq lin' (dmModulePullbackHom k hD' hD hX lin)) :
    HEq (dmModulePullbackHom j hT hD' hX lin') (dmModulePullbackHom f hT hD hX lin) := by
  subst hf
  exact (dmModulePullbackHom_heq rfl hT hD' hX hp hq h).trans
    (dmModulePullbackHom_vcomp j k hT hD' hD hX lin).symm

end HodgeAtoms
