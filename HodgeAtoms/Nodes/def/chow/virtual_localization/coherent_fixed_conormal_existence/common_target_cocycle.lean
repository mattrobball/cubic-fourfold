module

public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.cocycle.api

/-!
# The cocycle law from six maps to a common module
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

private lemma strip {C : Type*} [Category C] {A B D : C} (u : A = B) (v : A = D)
    (f : A ⟶ A) (g : B ⟶ D) (h : f ≫ eqToHom v = eqToHom u ≫ g) : HEq f g := by
  cases u
  cases v
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at h
  exact heq_of_eq h

/-- The pullback of `b₂ ≫ b₁⁻¹` along `k`, followed by the map induced by `b₁`, is the map induced
by `b₂`. -/
private theorem dmModulePullbackHom_comp_induced {T D X : StackInGroupoids.{u}}
    (k : StackInGroupoids.Hom T D) (hT : IsDeligneMumford T) (hD : IsDeligneMumford D)
    (hX : IsDeligneMumford X) (q : StackInGroupoids.Hom D X)
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    {N : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing D.toSchPseudofunctor))}
    {P : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing T.toSchPseudofunctor))}
    (b₁ b₂ : (dmModulePullback q hX hD).obj M ≅ N) (d : (dmModulePullback k hD hT).obj N ⟶ P) :
    dmModulePullbackHom k hT hD hX (b₁ ≪≫ b₂.symm).inv ≫
        (dmModulePullbackComp k q hT hD hX).inv.app M ≫
          (dmModulePullback k hD hT).map b₁.hom ≫ d =
      (dmModulePullbackComp k q hT hD hX).inv.app M ≫
        (dmModulePullback k hD hT).map b₂.hom ≫ d := by
  rw [dmModulePullbackHom_def]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.trans_inv, Iso.symm_inv,
    Functor.map_comp]
  have h : (dmModulePullback k hD hT).map b₁.inv ≫ (dmModulePullback k hD hT).map b₁.hom ≫ d = d :=
    ((dmModulePullback k hD hT).mapIso b₁).inv_hom_id_assoc d
  rw [h]

/-- Six maps to a common object, compared in three pairs, give the cocycle relation. -/
private theorem telescope {C : Type*} [Category C] {A B D P : C}
    {hm : A ⟶ A} {hb : B ⟶ B} {hr : D ⟶ D} {m₁ m₂ : A ⟶ P} {b₁ b₂ : B ⟶ P} {r₁ r₂ : D ⟶ P}
    [Mono r₁] {κ₁ : A ⟶ D} {κ₂ : A ⟶ B} {κ₃ : B ⟶ D} (em : hm ≫ m₁ = m₂) (eb : hb ≫ b₁ = b₂)
    (er : hr ≫ r₁ = r₂) (h₁ : m₁ = κ₁ ≫ r₁) (h₂ : m₂ = κ₂ ≫ b₂) (h₃ : b₁ = κ₃ ≫ r₂) :
    hm ≫ κ₁ = κ₂ ≫ hb ≫ κ₃ ≫ hr := by
  rw [← cancel_mono r₁]
  simp only [Category.assoc]
  rw [← h₁, em, er, ← h₃, eb, h₂]

/-- Six maps induced on `T` by two identifications of `q^* M` with a common module, compared in
three pairs, give the cocycle relation for `b₂ ≫ b₁⁻¹`. -/
private theorem dmModulePullbackHom_cocycle {T D X : StackInGroupoids.{u}}
    (hT : IsDeligneMumford T) (hD : IsDeligneMumford D) (hX : IsDeligneMumford X)
    {m b r : StackInGroupoids.Hom T D} {q : StackInGroupoids.Hom D X}
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    {N : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing D.toSchPseudofunctor))}
    {P : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing T.toSchPseudofunctor))}
    (b₁ b₂ : (dmModulePullback q hX hD).obj M ≅ N)
    (dm : (dmModulePullback m hD hT).obj N ⟶ P) (db : (dmModulePullback b hD hT).obj N ⟶ P)
    (dr : (dmModulePullback r hD hT).obj N ⟶ P) [Mono dr]
    (e₁ : m ≫ₛ q = r ≫ₛ q) (e₂ : m ≫ₛ q = b ≫ₛ q) (e₃ : b ≫ₛ q = r ≫ₛ q)
    (h₁ : (dmModulePullbackComp m q hT hD hX).inv.app M ≫
        (dmModulePullback m hD hT).map b₁.hom ≫ dm =
      (dmModulePullbackCongr hX hT e₁).hom.app M ≫
        (dmModulePullbackComp r q hT hD hX).inv.app M ≫
          (dmModulePullback r hD hT).map b₁.hom ≫ dr)
    (h₂ : (dmModulePullbackComp m q hT hD hX).inv.app M ≫
        (dmModulePullback m hD hT).map b₂.hom ≫ dm =
      (dmModulePullbackCongr hX hT e₂).hom.app M ≫
        (dmModulePullbackComp b q hT hD hX).inv.app M ≫
          (dmModulePullback b hD hT).map b₂.hom ≫ db)
    (h₃ : (dmModulePullbackComp b q hT hD hX).inv.app M ≫
        (dmModulePullback b hD hT).map b₁.hom ≫ db =
      (dmModulePullbackCongr hX hT e₃).hom.app M ≫
        (dmModulePullbackComp r q hT hD hX).inv.app M ≫
          (dmModulePullback r hD hT).map b₂.hom ≫ dr) :
    HEq (dmModulePullbackHom m hT hD hX (b₁ ≪≫ b₂.symm).inv)
      (dmModulePullbackHom b hT hD hX (b₁ ≪≫ b₂.symm).inv ≫
        eqToHom (congrArg (fun k => (dmModulePullback k hX hT).obj M) e₃) ≫
          dmModulePullbackHom r hT hD hX (b₁ ≪≫ b₂.symm).inv) := by
  have ht := telescope
    (dmModulePullbackHom_comp_induced m hT hD hX q b₁ b₂ dm)
    (dmModulePullbackHom_comp_induced b hT hD hX q b₁ b₂ db)
    (dmModulePullbackHom_comp_induced r hT hD hX q b₁ b₂ dr) h₁ h₂ h₃
  rw [dmModulePullbackCongr_hom_app, dmModulePullbackCongr_hom_app,
    dmModulePullbackCongr_hom_app] at ht
  exact strip _ _ _ _ ht

/-- The cocycle law for a linearization of a module `M` for an action map equal to the projection
`q`, when its inverse is `b₂ ≫ b₁⁻¹` for two identifications `b₁` and `b₂` of `q^* M` with a common
module: it is enough to compare, in three pairs, the six maps that `b₁` and `b₂` induce on the
triple product into one module. -/
theorem twoTermCocycleLaw_of_common_target {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (G := G) X toBase)
    (hProd : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (hTriple : IsDeligneMumford (tripDom (G := G) toBase))
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩)
        hX hProd).obj M ≅ (dmModulePullback action.smul hX hProd).obj M)
    {N : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing
      (groupSchemeActionProduct G ⟨X, toBase⟩).X.toSchPseudofunctor))}
    {P : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing
      (tripDom (G := G) toBase).toSchPseudofunctor))}
    {m b r : StackInGroupoids.Hom (tripDom (G := G) toBase)
      (groupSchemeActionProduct G ⟨X, toBase⟩).X}
    {q : StackInGroupoids.Hom (groupSchemeActionProduct G ⟨X, toBase⟩).X X}
    (hm : m = action.mulWhisker) (hb : b = action.assoc ≫ₛ action.actWhisker)
    (hr : r = action.faceDrop) (hs : q = action.smul)
    (hq : q = groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩)
    (b₁ b₂ : (dmModulePullback q hX hProd).obj M ≅ N)
    (hlin : HEq lin.inv (b₁ ≪≫ b₂.symm).inv)
    (dm : (dmModulePullback m hProd hTriple).obj N ⟶ P)
    (db : (dmModulePullback b hProd hTriple).obj N ⟶ P)
    (dr : (dmModulePullback r hProd hTriple).obj N ⟶ P) [Mono dr]
    (e₁ : m ≫ₛ q = r ≫ₛ q) (e₂ : m ≫ₛ q = b ≫ₛ q) (e₃ : b ≫ₛ q = r ≫ₛ q)
    (h₁ : (dmModulePullbackComp m q hTriple hProd hX).inv.app M ≫
        (dmModulePullback m hProd hTriple).map b₁.hom ≫ dm =
      (dmModulePullbackCongr hX hTriple e₁).hom.app M ≫
        (dmModulePullbackComp r q hTriple hProd hX).inv.app M ≫
          (dmModulePullback r hProd hTriple).map b₁.hom ≫ dr)
    (h₂ : (dmModulePullbackComp m q hTriple hProd hX).inv.app M ≫
        (dmModulePullback m hProd hTriple).map b₂.hom ≫ dm =
      (dmModulePullbackCongr hX hTriple e₂).hom.app M ≫
        (dmModulePullbackComp b q hTriple hProd hX).inv.app M ≫
          (dmModulePullback b hProd hTriple).map b₂.hom ≫ db)
    (h₃ : (dmModulePullbackComp b q hTriple hProd hX).inv.app M ≫
        (dmModulePullback b hProd hTriple).map b₁.hom ≫ db =
      (dmModulePullbackCongr hX hTriple e₃).hom.app M ≫
        (dmModulePullbackComp r q hTriple hProd hX).inv.app M ≫
          (dmModulePullback r hProd hTriple).map b₂.hom ≫ dr) :
    twoTermCocycleLaw S G hX action hProd hTriple lin :=
  twoTermCocycleLaw_of_pullbackHom_heq hX action hProd hTriple lin hm hb hr hs hq e₃ hlin
    (dmModulePullbackHom_cocycle hTriple hProd hX b₁ b₂ dm db dr e₁ e₂ e₃ h₁ h₂ h₃)

end HodgeAtoms
