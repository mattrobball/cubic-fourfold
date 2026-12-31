module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

/-- The pullback along a face of an automorphism, on the pullback along the composite. -/
local notation "face[" f ", " p ", " _q ", " h ", " hF ", " hP ", " hY ", " M ", " e "]" =>
  eqToHom (congrArg (fun k => (dmModulePullback k hF hY).obj M) (Eq.symm h)) ≫
    (dmModulePullbackComp f p hY hP hF).inv.app M ≫ (dmModulePullback f hP hY).map e ≫
      (dmModulePullbackComp f p hY hP hF).hom.app M ≫
        eqToHom (congrArg (fun k => (dmModulePullback k hF hY).obj M) h)

/-- The formal content of the face law, for arrows only: a product law for three arrows between
objects which are equal in pairs is a product law for their conjugates on one object. -/
theorem conjugate_product_law {C : Type*} [Category* C] {Vm Vb Vr Tm Tb Tr Tm' Tb' Tr' : C}
    (im : Vm ⟶ Tm) (xm : Tm ⟶ Tm') (jm : Tm' ⟶ Vm) (ib : Vb ⟶ Tb) (xb : Tb ⟶ Tb') (jb : Tb' ⟶ Vb)
    (ir : Vr ⟶ Tr) (xr : Tr ⟶ Tr') (jr : Tr' ⟶ Vr) (h₁ : Vm = Vb) (h₂ : Vb = Vr) (h₃ : Vm = Vr)
    (h₃' : Vr = Vm) (hb : Vb = Vr) (hb' : Vr = Vb) (hr hr' : Vr = Vr)
    (law : im ≫ xm ≫ jm ≫ eqToHom h₃ =
      (eqToHom h₁ ≫ ib ≫ xb ≫ jb) ≫ eqToHom h₂ ≫ ir ≫ xr ≫ jr) :
    eqToHom h₃' ≫ im ≫ xm ≫ jm ≫ eqToHom h₃ =
      (eqToHom hb' ≫ ib ≫ xb ≫ jb ≫ eqToHom hb) ≫ eqToHom hr ≫ ir ≫ xr ≫ jr ≫ eqToHom hr' := by
  subst h₁ h₂
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc] using law

/-- When the two maps of an action agree, the cocycle law of a linearization is a product law for
the pullbacks of its inverse along the three faces, all on the pullback along one map. -/
theorem face_law_of_cocycle {Y P F : StackInGroupoids.{u}} {p a : StackInGroupoids.Hom P F}
    (ha : a = p) (hF : IsDeligneMumford F) (hP : IsDeligneMumford P) (hY : IsDeligneMumford Y)
    (m b r : StackInGroupoids.Hom Y P) (h₁ : m.vcomp a = b.vcomp a) (h₂ : b.vcomp p = r.vcomp a)
    (h₃ : m.vcomp p = r.vcomp p) (hb : b.vcomp p = r.vcomp p)
    (M : DifferentialStackModules F)
    (lin : (dmModulePullback p hF hP).obj M ≅ (dmModulePullback a hF hP).obj M)
    (law : (dmModulePullbackComp m a hY hP hF).inv.app M ≫
        (dmModulePullback m hP hY).map lin.inv ≫ (dmModulePullbackComp m p hY hP hF).hom.app M ≫
          eqToHom (congrArg (fun k => (dmModulePullback k hF hY).obj M) h₃) =
      (eqToHom (congrArg (fun k => (dmModulePullback k hF hY).obj M) h₁) ≫
          (dmModulePullbackComp b a hY hP hF).inv.app M ≫
            (dmModulePullback b hP hY).map lin.inv ≫
              (dmModulePullbackComp b p hY hP hF).hom.app M) ≫
        eqToHom (congrArg (fun k => (dmModulePullback k hF hY).obj M) h₂) ≫
          (dmModulePullbackComp r a hY hP hF).inv.app M ≫
            (dmModulePullback r hP hY).map lin.inv ≫
              (dmModulePullbackComp r p hY hP hF).hom.app M)
    (l : (dmModulePullback p hF hP).obj M ≅ (dmModulePullback p hF hP).obj M) (hl : HEq l lin) :
    face[m, p, r.vcomp p, h₃, hF, hP, hY, M, l.inv] =
      face[b, p, r.vcomp p, hb, hF, hP, hY, M, l.inv] ≫
        face[r, p, r.vcomp p, rfl, hF, hP, hY, M, l.inv] := by
  subst ha
  obtain rfl := eq_of_heq hl
  exact conjugate_product_law _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ law

end HodgeAtoms
