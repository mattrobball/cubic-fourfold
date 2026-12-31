module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api

public noncomputable section

open CategoryTheory
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

/-- The two-term cocycle law for functors: `K j` is a family of functors, `cm`, `cb`, `cr` identify
the composites of `La` with `Lm`, `Lb`, `Lr` with members of the family whose indices agree. If the
inverse of `lin` satisfies the law in expanded form, then `lin` satisfies the forward law over `Lr`. -/
theorem functor_cocycle_transport {J C D E : Type*} [Category C] [Category D] [Category E]
    (K : J → E ⥤ C) (La : E ⥤ D) (Lm Lb Lr : D ⥤ C) {jm jb jr : J}
    (hmq : jm = jr) (hmul : jm = jb) (hbq : jb = jr)
    (cm : La ⋙ Lm ≅ K jm) (cb : La ⋙ Lb ≅ K jb) (cr : La ⋙ Lr ≅ K jr)
    (γm : K jr ≅ K jm) (γb : K jr ≅ K jb) (H : E)
    (hγm : γm.hom.app H = eqToHom (congrArg (fun k => (K k).obj H) hmq.symm))
    (hγb : γb.hom.app H = eqToHom (congrArg (fun k => (K k).obj H) hbq.symm))
    (lin : La.obj H ≅ La.obj H) (α : La.obj H ⟶ La.obj H) (hα : α = lin.hom)
    (hexp : cm.inv.app H ≫ Lm.map lin.inv ≫ cm.hom.app H ≫
        eqToHom (congrArg (fun k => (K k).obj H) hmq) =
      (eqToHom (congrArg (fun k => (K k).obj H) hmul) ≫
          cb.inv.app H ≫ Lb.map lin.inv ≫ cb.hom.app H) ≫
        eqToHom (congrArg (fun k => (K k).obj H) hbq) ≫
        (cr.inv.app H ≫ Lr.map lin.inv ≫ cr.hom.app H)) :
    (cr ≪≫ γm ≪≫ cm.symm).hom.app H ≫ Lm.map α ≫ (cr ≪≫ γm ≪≫ cm.symm).inv.app H =
      Lr.map α ≫ ((cr ≪≫ γb ≪≫ cb.symm).hom.app H ≫ Lb.map α ≫
        (cr ≪≫ γb ≪≫ cb.symm).inv.app H) := by
  subst hα
  subst hmul
  subst hmq
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hγm hγb hexp
  have hγm' : γm.inv.app H = 𝟙 _ := by
    have h := γm.hom_inv_id_app H
    rwa [hγm, Category.id_comp] at h
  have hγb' : γb.inv.app H = 𝟙 _ := by
    have h := γb.hom_inv_id_app H
    rwa [hγb, Category.id_comp] at h
  have hiso : (cm.app H).symm ≪≫ Lm.mapIso lin ≪≫ cm.app H =
      ((cr.app H).symm ≪≫ Lr.mapIso lin ≪≫ cr.app H) ≪≫
        ((cb.app H).symm ≪≫ Lb.mapIso lin ≪≫ cb.app H) := by
    apply Iso.ext_inv
    simpa using hexp
  have hhom : cm.inv.app H ≫ Lm.map lin.hom ≫ cm.hom.app H =
      cr.inv.app H ≫ Lr.map lin.hom ≫ cr.hom.app H ≫
        cb.inv.app H ≫ Lb.map lin.hom ≫ cb.hom.app H := by
    simpa using congrArg Iso.hom hiso
  have h2 := congrArg (fun f => cr.hom.app H ≫ f ≫ cr.inv.app H) hhom
  simpa [hγm, hγb, hγm', hγb'] using h2

/-- The cocycle transport for any pullback operation `pb` on sheaves of modules over stacks with
composition isomorphisms `pbComp` and comparisons `pbCongr` along equal maps. The operation is a
variable, so that checking the proof never unfolds the construction of the pullback. -/
theorem pullbackOperation_cocycle_transport
    (pb : ∀ {Y Z : StackInGroupoids.{u}} (_ : StackInGroupoids.Hom Y Z)
      (_ : IsDeligneMumford Z) (_ : IsDeligneMumford Y),
      SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)) ⥤
        SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))
    (pbComp : ∀ {Y Z W : StackInGroupoids.{u}} (f : StackInGroupoids.Hom Y Z)
      (g : StackInGroupoids.Hom Z W) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
      (hW : IsDeligneMumford W),
      pb g hW hZ ⋙ pb f hZ hY ≅ pb (Pseudofunctor.StrongTrans.vcomp f g) hW hY)
    (pbCongr : ∀ {Y Z : StackInGroupoids.{u}} {g g' : StackInGroupoids.Hom Y Z}
      (hZ : IsDeligneMumford Z) (hY : IsDeligneMumford Y) (_ : g = g'),
      pb g hZ hY ≅ pb g' hZ hY)
    (pbCongr_app : ∀ {Y Z : StackInGroupoids.{u}} {g g' : StackInGroupoids.Hom Y Z}
      (hZ : IsDeligneMumford Z) (hY : IsDeligneMumford Y) (h : g = g')
      (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor))),
      (pbCongr hZ hY h).hom.app M = eqToHom (congrArg (fun k => (pb k hZ hY).obj M) h))
    {X P R : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hP : IsDeligneMumford P) (hR : IsDeligneMumford R)
    (a q : StackInGroupoids.Hom P X) (m b rr : StackInGroupoids.Hom R P)
    (haq : a = q)
    (hmq : Pseudofunctor.StrongTrans.vcomp m q = Pseudofunctor.StrongTrans.vcomp rr q)
    (hmul : Pseudofunctor.StrongTrans.vcomp m a = Pseudofunctor.StrongTrans.vcomp b a)
    (hba : Pseudofunctor.StrongTrans.vcomp b q = Pseudofunctor.StrongTrans.vcomp rr a)
    (hbq : Pseudofunctor.StrongTrans.vcomp b q = Pseudofunctor.StrongTrans.vcomp rr q)
    (H : DifferentialStackModules X)
    (lin : (pb q hX hP).obj H ≅ (pb a hX hP).obj H)
    (hexp :
      (pbComp m a hR hP hX).inv.app H ≫
        (pb m hP hR).map lin.inv ≫
        (pbComp m q hR hP hX).hom.app H ≫
        eqToHom (congrArg (fun k => (pb k hX hR).obj H) hmq) =
      (eqToHom (congrArg (fun k => (pb k hX hR).obj H) hmul) ≫
          (pbComp b a hR hP hX).inv.app H ≫
          (pb b hP hR).map lin.inv ≫
          (pbComp b q hR hP hX).hom.app H) ≫
        eqToHom (congrArg (fun k => (pb k hX hR).obj H) hba) ≫
        ((pbComp rr a hR hP hX).inv.app H ≫
          (pb rr hP hR).map lin.inv ≫
          (pbComp rr q hR hP hX).hom.app H)) :
    (pbComp rr q hR hP hX ≪≫
        pbCongr hX hR hmq.symm ≪≫
        (pbComp m q hR hP hX).symm).hom.app H ≫
      (pb m hP hR).map
        (lin.hom ≫ (pbCongr hX hP haq).hom.app H) ≫
      (pbComp rr q hR hP hX ≪≫
        pbCongr hX hR hmq.symm ≪≫
        (pbComp m q hR hP hX).symm).inv.app H =
    (pb rr hP hR).map
        (lin.hom ≫ (pbCongr hX hP haq).hom.app H) ≫
      ((pbComp rr q hR hP hX ≪≫
          pbCongr hX hR hbq.symm ≪≫
          (pbComp b q hR hP hX).symm).hom.app H ≫
        (pb b hP hR).map
          (lin.hom ≫ (pbCongr hX hP haq).hom.app H) ≫
        (pbComp rr q hR hP hX ≪≫
          pbCongr hX hR hbq.symm ≪≫
          (pbComp b q hR hP hX).symm).inv.app H) := by
  subst haq
  have hα : lin.hom ≫ (pbCongr hX hP (rfl : a = a)).hom.app H = lin.hom := by
    rw [pbCongr_app, eqToHom_refl, Category.comp_id]
  exact functor_cocycle_transport (fun k => pb k hX hR) (pb a hX hP)
    (pb m hP hR) (pb b hP hR) (pb rr hP hR)
    hmq hmul hbq (pbComp m a hR hP hX) (pbComp b a hR hP hX)
    (pbComp rr a hR hP hX) (pbCongr hX hR hmq.symm)
    (pbCongr hX hR hbq.symm) H
    (pbCongr_app hX hR hmq.symm H) (pbCongr_app hX hR hbq.symm H)
    lin _ hα hexp

/-- The two-term cocycle law for a linearization, transported to an automorphism of `q^* M` when
the action `a` equals the projection `q`: every morphism of stacks is a variable, so no particular
action is ever unfolded. The hypothesis is the expanded inverse form of the law, the conclusion is
the forward form over `rr`. -/
theorem dmModulePullback_cocycle_transport
    {X P R : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hP : IsDeligneMumford P) (hR : IsDeligneMumford R)
    (a q : StackInGroupoids.Hom P X) (m b rr : StackInGroupoids.Hom R P)
    (haq : a = q)
    (hmq : Pseudofunctor.StrongTrans.vcomp m q = Pseudofunctor.StrongTrans.vcomp rr q)
    (hmul : Pseudofunctor.StrongTrans.vcomp m a = Pseudofunctor.StrongTrans.vcomp b a)
    (hba : Pseudofunctor.StrongTrans.vcomp b q = Pseudofunctor.StrongTrans.vcomp rr a)
    (hbq : Pseudofunctor.StrongTrans.vcomp b q = Pseudofunctor.StrongTrans.vcomp rr q)
    (H : DifferentialStackModules X)
    (lin : (dmModulePullback q hX hP).obj H ≅ (dmModulePullback a hX hP).obj H)
    (hexp :
      (dmModulePullbackComp m a hR hP hX).inv.app H ≫
        (dmModulePullback m hP hR).map lin.inv ≫
        (dmModulePullbackComp m q hR hP hX).hom.app H ≫
        eqToHom (congrArg (fun k => (dmModulePullback k hX hR).obj H) hmq) =
      (eqToHom (congrArg (fun k => (dmModulePullback k hX hR).obj H) hmul) ≫
          (dmModulePullbackComp b a hR hP hX).inv.app H ≫
          (dmModulePullback b hP hR).map lin.inv ≫
          (dmModulePullbackComp b q hR hP hX).hom.app H) ≫
        eqToHom (congrArg (fun k => (dmModulePullback k hX hR).obj H) hba) ≫
        ((dmModulePullbackComp rr a hR hP hX).inv.app H ≫
          (dmModulePullback rr hP hR).map lin.inv ≫
          (dmModulePullbackComp rr q hR hP hX).hom.app H)) :
    (dmModulePullbackComp rr q hR hP hX ≪≫
        dmModulePullbackCongr hX hR hmq.symm ≪≫
        (dmModulePullbackComp m q hR hP hX).symm).hom.app H ≫
      (dmModulePullback m hP hR).map
        (lin.hom ≫ (dmModulePullbackCongr hX hP haq).hom.app H) ≫
      (dmModulePullbackComp rr q hR hP hX ≪≫
        dmModulePullbackCongr hX hR hmq.symm ≪≫
        (dmModulePullbackComp m q hR hP hX).symm).inv.app H =
    (dmModulePullback rr hP hR).map
        (lin.hom ≫ (dmModulePullbackCongr hX hP haq).hom.app H) ≫
      ((dmModulePullbackComp rr q hR hP hX ≪≫
          dmModulePullbackCongr hX hR hbq.symm ≪≫
          (dmModulePullbackComp b q hR hP hX).symm).hom.app H ≫
        (dmModulePullback b hP hR).map
          (lin.hom ≫ (dmModulePullbackCongr hX hP haq).hom.app H) ≫
        (dmModulePullbackComp rr q hR hP hX ≪≫
          dmModulePullbackCongr hX hR hbq.symm ≪≫
          (dmModulePullbackComp b q hR hP hX).symm).inv.app H) :=
  pullbackOperation_cocycle_transport @dmModulePullback @dmModulePullbackComp
    @dmModulePullbackCongr @dmModulePullbackCongr_hom_app
    hX hP hR a q m b rr haq hmq hmul hba hbq H lin hexp

end HodgeAtoms
