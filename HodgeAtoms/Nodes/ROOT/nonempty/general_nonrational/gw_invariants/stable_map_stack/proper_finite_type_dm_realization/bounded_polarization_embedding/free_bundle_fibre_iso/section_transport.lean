module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import Mathlib.RingTheory.MvPolynomial.Ideal
import TauCeti.AlgebraicGeometry.Modules.Sheaf

public section

open CategoryTheory AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace HodgeAtoms

/-- A comparison along a factorisation `g = s ≫ p`, evaluated on the pullback of a global
section. -/
theorem factoredPullback_section {X P Q : Scheme.{u}} {g : X ⟶ P} (s : X ⟶ Q) (p : Q ⟶ P)
    (hg : g = s ≫ p) {T : P.Modules} {T' : Q.Modules} {M : X.Modules}
    (τ : (Scheme.Modules.pullback p).obj T ⟶ T') (σ : (Scheme.Modules.pullback s).obj T' ⟶ M)
    (w : Γ(T, ⊤)) :
    ((Scheme.Modules.pullbackCongr hg).hom.app T ≫ (Scheme.Modules.pullbackComp s p).inv.app T ≫
        (Scheme.Modules.pullback s).map τ ≫ σ).app ⊤ (g.pullbackSectionsLE T ⊤ ⊤ (by simp) w) =
      σ.app ⊤ (s.pullbackSectionsLE T' ⊤ ⊤ (by simp)
        (τ.app ⊤ (p.pullbackSectionsLE T ⊤ ⊤ (by simp) w))) := by
  have h1 := Scheme.Hom.pullbackSectionsLE_congr g T ⊤ ⊤ (by simp) hg w
  have h2 := Scheme.Hom.pullbackSectionsLE_comp p T ⊤ s ⊤ (by simp) (W := ⊤) (by simp) w
  have h3 := Scheme.Hom.pullbackSectionsLE_naturality s ((Scheme.Modules.pullback p).obj T) ⊤ ⊤
    (by simp) τ (p.pullbackSectionsLE T ⊤ ⊤ (by simp) w)
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  exact (congrArg (fun z ↦ σ.app ⊤ (((Scheme.Modules.pullback s).map τ).app ⊤
      (((Scheme.Modules.pullbackComp s p).inv.app T).app ⊤ z))) h1).trans
    ((congrArg (fun z ↦ σ.app ⊤ (((Scheme.Modules.pullback s).map τ).app ⊤ z)) h2).trans
      (congrArg (fun z ↦ σ.app ⊤ z) h3))

/-- The inverse step: for a scheme isomorphism `e : P ≅ Q` with inverse `g = e.inv`, the
comparison built from `e` and an isomorphism `s` over `e.hom` sends the pullback along `g` of
the section that `s` carries `x` to, back to `x`. -/
theorem pullbackInvStep_section {P Q : Scheme.{u}} (e : P ≅ Q) (g : Q ⟶ P) (hg : e.inv = g)
    {M : Q.Modules} {N : P.Modules}
    (s : (Scheme.Modules.pullback e.hom).obj M ≅ N) (x : Γ(M, ⊤)) (y : Γ(N, ⊤))
    (hx : s.hom.app ⊤ (e.hom.pullbackSectionsLE M ⊤ ⊤ (by simp) x) = y) :
    (((Scheme.Modules.pullbackCongr hg.symm).app N ≪≫
        (Scheme.Modules.pullback e.inv).mapIso s.symm ≪≫
        (Scheme.Modules.pullbackComp e.inv e.hom).app M ≪≫
        (Scheme.Modules.pullbackCongr e.inv_hom_id).app M ≪≫
        (Scheme.Modules.pullbackId Q).app M).hom).app ⊤
      (g.pullbackSectionsLE N ⊤ ⊤ (by simp) y) = x := by
  subst hg
  have hy : s.symm.hom.app ⊤ y = e.hom.pullbackSectionsLE M ⊤ ⊤ (by simp) x := by
    rw [← hx]
    have hh := congrArg (fun φ : (Scheme.Modules.pullback e.hom).obj M ⟶
        (Scheme.Modules.pullback e.hom).obj M ↦
      φ.app ⊤ (e.hom.pullbackSectionsLE M ⊤ ⊤ (by simp) x)) s.hom_inv_id
    simpa only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, Iso.symm_hom,
      Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] using hh
  have h1 := Scheme.Hom.pullbackSectionsLE_congr e.inv N ⊤ ⊤ (by simp) (Eq.refl e.inv) y
  have h2 := (Scheme.Hom.pullbackSectionsLE_naturality e.inv N ⊤ ⊤ (by simp) s.symm.hom y).trans
    (congrArg (fun z ↦ e.inv.pullbackSectionsLE ((Scheme.Modules.pullback e.hom).obj M)
      ⊤ ⊤ (by simp) z) hy)
  have h3 := Scheme.Hom.pullbackSectionsLE_comp_hom e.hom M ⊤ e.inv ⊤ (by simp) (W := ⊤) (by simp) x
  have h4 := Scheme.Hom.pullbackSectionsLE_congr (e.inv ≫ e.hom) M ⊤ ⊤ (by simp)
    e.inv_hom_id x
  have h5 : ((Scheme.Modules.pullbackId Q).hom.app M).app ⊤
      (Scheme.Hom.pullbackSectionsLE (𝟙 Q) M ⊤ ⊤ (by simp) x) = x :=
    (congrArg (fun z ↦ ((Scheme.Modules.pullbackId Q).hom.app M).app ⊤ z)
      (Scheme.Hom.pullbackSectionsLE_top (𝟙 Q) M x)).trans
      (Scheme.Hom.pullbackSections_id M ⊤ x)
  simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply]
  simp only [h1, h2, h3, h4, h5]

/-- The top step: over a commutative square `t ≫ r = k ≫ j`, the comparison built from the
square and an identification `O1 = r^* O` sends the pullback along `t` of the section
identified with `r^* u` to its image under `z` of the pullback along `k` of `i` applied to
`j^* u`. -/
theorem topStep_section {C B R D : Scheme.{u}} (t : C ⟶ B) (r : B ⟶ R) (k : C ⟶ D) (j : D ⟶ R)
    (h : t ≫ r = k ≫ j) {O : R.Modules} {O1 : B.Modules}
    (hO : O1 = (Scheme.Modules.pullback r).obj O) {N' : D.Modules} {N : C.Modules}
    (i : (Scheme.Modules.pullback j).obj O ⟶ N') (z : (Scheme.Modules.pullback k).obj N' ⟶ N)
    (w : Γ(O, ⊤)) :
    (((Scheme.Modules.pullback t).map (eqToHom hO) ≫
        (Scheme.Modules.pullbackComp t r).hom.app O ≫
        (Scheme.Modules.pullbackCongr h).hom.app O ≫
        (Scheme.Modules.pullbackComp k j).inv.app O ≫
        (Scheme.Modules.pullback k).map i ≫ z).app ⊤
      (t.pullbackSectionsLE O1 ⊤ ⊤ (by simp)
        ((eqToHom hO.symm).app ⊤ (r.pullbackSectionsLE O ⊤ ⊤ (by simp) w)))) =
      z.app ⊤ (k.pullbackSectionsLE N' ⊤ ⊤ (by simp)
        (i.app ⊤ (j.pullbackSectionsLE O ⊤ ⊤ (by simp) w))) := by
  have ha2 : (eqToHom hO).app ⊤
      ((eqToHom hO.symm).app ⊤ (r.pullbackSectionsLE O ⊤ ⊤ (by simp) w)) =
        r.pullbackSectionsLE O ⊤ ⊤ (by simp) w := by
    have hh : eqToHom hO.symm ≫ eqToHom hO =
        𝟙 ((Scheme.Modules.pullback r).obj O) := by
      cases hO
      simp
    have hh' := congrArg (fun φ : (Scheme.Modules.pullback r).obj O ⟶
        (Scheme.Modules.pullback r).obj O ↦
      φ.app ⊤ (r.pullbackSectionsLE O ⊤ ⊤ (by simp) w)) hh
    simpa only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] using hh'
  have h1 := (Scheme.Hom.pullbackSectionsLE_naturality t O1 ⊤ ⊤ (by simp) (eqToHom hO)
      ((eqToHom hO.symm).app ⊤ (r.pullbackSectionsLE O ⊤ ⊤ (by simp) w))).trans
    (congrArg (fun s ↦ t.pullbackSectionsLE ((Scheme.Modules.pullback r).obj O)
      ⊤ ⊤ (by simp) s) ha2)
  have h2 := Scheme.Hom.pullbackSectionsLE_comp_hom r O ⊤ t ⊤ (by simp) (W := ⊤) (by simp) w
  have h3 := Scheme.Hom.pullbackSectionsLE_congr (t ≫ r) O ⊤ ⊤ (by simp) h w
  have h4 := Scheme.Hom.pullbackSectionsLE_comp j O ⊤ k ⊤ (by simp) (W := ⊤) (by simp) w
  have h5 := Scheme.Hom.pullbackSectionsLE_naturality k ((Scheme.Modules.pullback j).obj O)
    ⊤ ⊤ (by simp) i (j.pullbackSectionsLE O ⊤ ⊤ (by simp) w)
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  simp only [h1, h2, h3, h4, h5]

/-- The composite comparison along a factorisation of schemes `Pk ≅ PΓ ≅ Hir ≅ Tau`,
built from a twisting comparison `stepA`, an affine comparison `α` and an object
identification along `e`, sends the pullback of a section whose image under `stepA` and
then under `α` matches to the original section on `Tau`. -/
theorem compositePullbackSection {Pk PΓ Hir Tau : Scheme}
    (trans : Pk ≅ PΓ) (haff : PΓ ≅ Hir) (e : Hir ≅ Tau)
    {twK : Pk.Modules} {twΓ : PΓ.Modules} {S : Hir.Modules} {Tt : Tau.Modules}
    (stepA : (Scheme.Modules.pullback trans.inv).obj twK ≅ twΓ)
    (α : (Scheme.Modules.pullback haff.hom).obj S ≅ twΓ)
    (eqObj : (Scheme.Modules.pullback e.hom).obj Tt = S) :
    ∃ τ : (Scheme.Modules.pullback ((trans ≪≫ haff) ≪≫ e).inv).obj twK ≅ Tt,
      ∀ {xK : Γ(twK, ⊤)} {xΓ : Γ(twΓ, ⊤)} {s0 : Γ(S, ⊤)} {u : Γ(Tt, ⊤)},
        stepA.hom.app ⊤ (trans.inv.pullbackSectionsLE twK ⊤ ⊤ (by simp) xK) = xΓ →
        α.hom.app ⊤ (haff.hom.pullbackSectionsLE S ⊤ ⊤ (by simp) s0) = xΓ →
        (eqToHom eqObj).app ⊤ (e.hom.pullbackSectionsLE Tt ⊤ ⊤ (by simp) u) = s0 →
        τ.hom.app ⊤ (((trans ≪≫ haff) ≪≫ e).inv.pullbackSectionsLE twK ⊤ ⊤ (by simp) xK) =
          u := by
  let Φ' : Pk ≅ Hir := trans ≪≫ haff
  let step4 : (Scheme.Modules.pullback haff.inv).obj twΓ ≅ S :=
    (Scheme.Modules.pullbackCongr (rfl : haff.inv = haff.inv).symm).app _ ≪≫
      (Scheme.Modules.pullback haff.inv).mapIso α.symm ≪≫
      (Scheme.Modules.pullbackComp haff.inv haff.hom).app _ ≪≫
      (Scheme.Modules.pullbackCongr haff.inv_hom_id).app _ ≪≫
      (Scheme.Modules.pullbackId _).app _
  let step6 : (Scheme.Modules.pullback e.inv).obj S ≅ Tt :=
    (Scheme.Modules.pullbackCongr (rfl : e.inv = e.inv).symm).app _ ≪≫
      (Scheme.Modules.pullback e.inv).mapIso (eqToIso eqObj).symm ≪≫
      (Scheme.Modules.pullbackComp e.inv e.hom).app _ ≪≫
      (Scheme.Modules.pullbackCongr e.inv_hom_id).app _ ≪≫
      (Scheme.Modules.pullbackId _).app _
  let τ0 : (Scheme.Modules.pullback Φ'.inv).obj twK ≅ S :=
    (Scheme.Modules.pullbackCongr (rfl : Φ'.inv = haff.inv ≫ trans.inv)).app _ ≪≫
      (Scheme.Modules.pullbackComp haff.inv trans.inv).symm.app _ ≪≫
      (Scheme.Modules.pullback haff.inv).mapIso stepA ≪≫ step4
  let Φ : Pk ≅ Tau := Φ' ≪≫ e
  let τ : (Scheme.Modules.pullback Φ.inv).obj twK ≅ Tt :=
    (Scheme.Modules.pullbackCongr (rfl : Φ.inv = e.inv ≫ Φ'.inv)).app _ ≪≫
      (Scheme.Modules.pullbackComp e.inv Φ'.inv).symm.app _ ≪≫
      (Scheme.Modules.pullback e.inv).mapIso τ0 ≪≫ step6
  refine ⟨τ, fun {xK xΓ s0 u} h1 h2 h3 ↦ ?_⟩
  have hstep4 : step4.hom.app ⊤ (haff.inv.pullbackSectionsLE twΓ ⊤ ⊤ (by simp) xΓ) = s0 :=
    pullbackInvStep_section haff haff.inv rfl α s0 xΓ h2
  have hstep6 : step6.hom.app ⊤ (e.inv.pullbackSectionsLE S ⊤ ⊤ (by simp) s0) = u :=
    pullbackInvStep_section e e.inv rfl (eqToIso eqObj) u s0 h3
  have hτ0 : τ0.hom.app ⊤ (Φ'.inv.pullbackSectionsLE twK ⊤ ⊤ (by simp) xK) = s0 :=
    (factoredPullback_section haff.inv trans.inv rfl stepA.hom step4.hom xK).trans
      ((congrArg (fun z ↦ step4.hom.app ⊤
        (haff.inv.pullbackSectionsLE twΓ ⊤ ⊤ (by simp) z)) h1).trans hstep4)
  exact (factoredPullback_section e.inv Φ'.inv rfl τ0.hom step6.hom xK).trans
    ((congrArg (fun z ↦ step6.hom.app ⊤
      (e.inv.pullbackSectionsLE S ⊤ ⊤ (by simp) z)) hτ0).trans hstep6)


end HodgeAtoms
