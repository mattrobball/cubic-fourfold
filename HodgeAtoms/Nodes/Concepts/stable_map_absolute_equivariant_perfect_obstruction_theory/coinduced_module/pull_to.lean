module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.pull
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.pull_square
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

/-!
# Pulling back maps between module pullbacks, with named composites

A map `p^* M ⟶ q^* N` of modules on `D` pulls back along `k : T ⟶ D` to a map `p'^* M ⟶ q'^* N`
whenever `k ≫ p = p'` and `k ≫ q = q'`.
-/

public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp
local notation "Mod(" X ")" =>
  SheafOfModules (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))

set_option backward.isDefEq.respectTransparency false

variable {T E D X : StackInGroupoids.{u}} (hT : IsDeligneMumford T) (hE : IsDeligneMumford E)
  (hD : IsDeligneMumford D) (hX : IsDeligneMumford X)

/-- Pull a map `p^* M ⟶ q^* N` on `D` back along `k : T ⟶ D`, as a map `p'^* M ⟶ q'^* N` for
named composites `k ≫ p = p'` and `k ≫ q = q'`. -/
def dmModulePullbackHomTo (k : StackInGroupoids.Hom T D) {p q : StackInGroupoids.Hom D X}
    {p' q' : StackInGroupoids.Hom T X} (hp : k ≫ₛ p = p') (hq : k ≫ₛ q = q') {M N : Mod(X)}
    (lin : (dmModulePullback p hX hD).obj M ⟶ (dmModulePullback q hX hD).obj N) :
    (dmModulePullback p' hX hT).obj M ⟶ (dmModulePullback q' hX hT).obj N :=
  eqToHom (congrArg (fun r => (dmModulePullback r hX hT).obj M) hp.symm) ≫
    dmModulePullbackHom k hT hD hX lin ≫
      eqToHom (congrArg (fun r => (dmModulePullback r hX hT).obj N) hq)

/-- With the composites themselves as names, this is the pull-back of the map. -/
theorem dmModulePullbackHomTo_rfl (k : StackInGroupoids.Hom T D) {p q : StackInGroupoids.Hom D X}
    {M N : Mod(X)} (lin : (dmModulePullback p hX hD).obj M ⟶ (dmModulePullback q hX hD).obj N) :
    dmModulePullbackHomTo hT hD hX k rfl rfl lin = dmModulePullbackHom k hT hD hX lin := by
  rw [dmModulePullbackHomTo, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The pull-back with named composites is the pull-back between two comparisons of equal
functors. -/
theorem dmModulePullbackHomTo_def (k : StackInGroupoids.Hom T D) {p q : StackInGroupoids.Hom D X}
    {p' q' : StackInGroupoids.Hom T X} (hp : k ≫ₛ p = p') (hq : k ≫ₛ q = q') {M N : Mod(X)}
    (lin : (dmModulePullback p hX hD).obj M ⟶ (dmModulePullback q hX hD).obj N) :
    dmModulePullbackHomTo hT hD hX k hp hq lin =
      eqToHom (congrArg (fun r => (dmModulePullback r hX hT).obj M) hp.symm) ≫
        dmModulePullbackHom k hT hD hX lin ≫
          eqToHom (congrArg (fun r => (dmModulePullback r hX hT).obj N) hq) := by
  subst hp hq
  rw [dmModulePullbackHomTo_rfl, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Naming the composites does not change the map. -/
theorem dmModulePullbackHomTo_heq (k : StackInGroupoids.Hom T D) {p q : StackInGroupoids.Hom D X}
    {p' q' : StackInGroupoids.Hom T X} (hp : k ≫ₛ p = p') (hq : k ≫ₛ q = q') {M N : Mod(X)}
    (lin : (dmModulePullback p hX hD).obj M ⟶ (dmModulePullback q hX hD).obj N) :
    HEq (dmModulePullbackHomTo hT hD hX k hp hq lin) (dmModulePullbackHom k hT hD hX lin) := by
  subst hp hq
  exact heq_of_eq (dmModulePullbackHomTo_rfl hT hD hX k lin)

/-- Pulling back respects composition. -/
theorem dmModulePullbackHomTo_comp (k : StackInGroupoids.Hom T D)
    {p q r : StackInGroupoids.Hom D X} {p' q' r' : StackInGroupoids.Hom T X} (hp : k ≫ₛ p = p')
    (hq : k ≫ₛ q = q') (hr : k ≫ₛ r = r') {M N P : Mod(X)}
    (a : (dmModulePullback p hX hD).obj M ⟶ (dmModulePullback q hX hD).obj N)
    (b : (dmModulePullback q hX hD).obj N ⟶ (dmModulePullback r hX hD).obj P) :
    dmModulePullbackHomTo hT hD hX k hp hr (a ≫ b) =
      dmModulePullbackHomTo hT hD hX k hp hq a ≫ dmModulePullbackHomTo hT hD hX k hq hr b := by
  subst hp hq hr
  rw [dmModulePullbackHomTo_rfl, dmModulePullbackHomTo_rfl, dmModulePullbackHomTo_rfl]
  exact dmModulePullbackHom_comp k hT hD hX a b

/-- Pulling back twice is pulling back along the composite. -/
theorem dmModulePullbackHomTo_to (j : StackInGroupoids.Hom T E) (k : StackInGroupoids.Hom E D)
    {f : StackInGroupoids.Hom T D} (hf : j ≫ₛ k = f) {p q : StackInGroupoids.Hom D X}
    {p' q' : StackInGroupoids.Hom E X} {p'' q'' : StackInGroupoids.Hom T X} (hp : k ≫ₛ p = p')
    (hq : k ≫ₛ q = q') (hp' : j ≫ₛ p' = p'') (hq' : j ≫ₛ q' = q'') (hp'' : f ≫ₛ p = p'')
    (hq'' : f ≫ₛ q = q'') {M N : Mod(X)}
    (lin : (dmModulePullback p hX hD).obj M ⟶ (dmModulePullback q hX hD).obj N) :
    dmModulePullbackHomTo hT hE hX j hp' hq' (dmModulePullbackHomTo hE hD hX k hp hq lin) =
      dmModulePullbackHomTo hT hD hX f hp'' hq'' lin := by
  subst hp' hq'
  refine eq_of_heq ((dmModulePullbackHomTo_heq hT hE hX j rfl rfl _).trans
    (HEq.trans ?_ (dmModulePullbackHomTo_heq hT hD hX f hp'' hq'' lin).symm))
  exact dmModulePullbackHom_heq_of_vcomp_eq hf hT hE hD hX hp.symm hq.symm
    (dmModulePullbackHomTo_heq hE hD hX k hp hq lin)

/-- Pulling back along equal maps gives equal maps. -/
theorem dmModulePullbackHomTo_congr {k k' : StackInGroupoids.Hom T D} (hk : k = k')
    {p q : StackInGroupoids.Hom D X} {p' q' : StackInGroupoids.Hom T X} (hp : k ≫ₛ p = p')
    (hq : k ≫ₛ q = q') (hp' : k' ≫ₛ p = p') (hq' : k' ≫ₛ q = q') {M N : Mod(X)}
    (lin : (dmModulePullback p hX hD).obj M ⟶ (dmModulePullback q hX hD).obj N) :
    dmModulePullbackHomTo hT hD hX k hp hq lin = dmModulePullbackHomTo hT hD hX k' hp' hq' lin := by
  subst hk
  rfl

/-- Pulling back the pull-back of a map of modules on `X`. -/
theorem dmModulePullbackHomTo_map (k : StackInGroupoids.Hom T D) {p : StackInGroupoids.Hom D X}
    {p' : StackInGroupoids.Hom T X} (hp : k ≫ₛ p = p') {M N : Mod(X)} (d : M ⟶ N) :
    dmModulePullbackHomTo hT hD hX k hp hp ((dmModulePullback p hX hD).map d) =
      (dmModulePullback p' hX hT).map d := by
  subst hp
  rw [dmModulePullbackHomTo_rfl, dmModulePullbackHom_def]
  have h : (dmModulePullback k hD hT).map ((dmModulePullback p hX hD).map d) ≫
      (dmModulePullbackComp k p hT hD hX).hom.app N =
      (dmModulePullbackComp k p hT hD hX).hom.app M ≫ (dmModulePullback (k ≫ₛ p) hX hT).map d :=
    (dmModulePullbackComp k p hT hD hX).hom.naturality d
  rw [h]
  exact Iso.inv_hom_id_app_assoc _ _ _

/-- Pulling back the identity. -/
theorem dmModulePullbackHomTo_id (k : StackInGroupoids.Hom T D) {p : StackInGroupoids.Hom D X}
    {p' : StackInGroupoids.Hom T X} (hp : k ≫ₛ p = p') (M : Mod(X)) :
    dmModulePullbackHomTo hT hD hX k hp hp (𝟙 ((dmModulePullback p hX hD).obj M)) = 𝟙 _ := by
  have h := dmModulePullbackHomTo_map hT hD hX k hp (𝟙 M)
  rwa [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id] at h

/-- Pulling back along the identity changes nothing. -/
theorem dmModulePullbackHomTo_along_id {p q : StackInGroupoids.Hom D X}
    (hp : Pseudofunctor.StrongTrans.id D.toSchPseudofunctor ≫ₛ p = p)
    (hq : Pseudofunctor.StrongTrans.id D.toSchPseudofunctor ≫ₛ q = q) {M N : Mod(X)}
    (lin : (dmModulePullback p hX hD).obj M ⟶ (dmModulePullback q hX hD).obj N) :
    dmModulePullbackHomTo hD hD hX (Pseudofunctor.StrongTrans.id D.toSchPseudofunctor) hp hq lin =
      lin := by
  let ι : StackInGroupoids.Hom D D := Pseudofunctor.StrongTrans.id D.toSchPseudofunctor
  have hι : ι ≫ₛ ι = ι := Category.id_comp (obj := StackInGroupoids.{u}) ι
  have twice := dmModulePullbackHomTo_to hD hD hD hX ι ι hι hp hq hp hq hp hq lin
  have hF : (dmModulePullback ι hD hD).Faithful :=
    Functor.Faithful.of_iso (dmModulePullbackId hD).symm
  have inj : ∀ a b : (dmModulePullback p hX hD).obj M ⟶ (dmModulePullback q hX hD).obj N,
      dmModulePullbackHomTo hD hD hX ι hp hq a = dmModulePullbackHomTo hD hD hX ι hp hq b →
        a = b := by
    intro a b h
    rw [dmModulePullbackHomTo, dmModulePullbackHomTo, cancel_epi, cancel_mono,
      dmModulePullbackHom_def, dmModulePullbackHom_def] at h
    have h' := (cancel_mono _).mp ((cancel_epi _).mp h)
    exact hF.map_injective h'
  exact inj _ _ twice

/-- A composite of two maps is a composite of heterogeneously equal maps with an identification of
their middle objects in between. -/
theorem heq_comp_eqToHom_comp {C : Type*} [Category* C] {A A' B B' B'' D' D'' : C} (f : A ⟶ B)
    (g : B ⟶ D'') (f' : A' ⟶ B') (g' : B'' ⟶ D') (hA : A' = A) (hB : B' = B) (hD : D' = D'')
    (c : B' = B'') (hf : HEq f f') (hg : HEq g g') : HEq (f ≫ g) (f' ≫ eqToHom c ≫ g') := by
  subst hA hB hD c
  cases eq_of_heq hf
  cases eq_of_heq hg
  rw [eqToHom_refl, Category.id_comp]

/-- A composite of pull-backs with named composites is the composite of the pull-backs along the
composites themselves, with the identification of the middle objects in between. -/
theorem dmModulePullbackHomTo_comp_heq {b r : StackInGroupoids.Hom T D}
    {a p : StackInGroupoids.Hom D X} {e₀ e₁ e₂ : StackInGroupoids.Hom T X} (hba : b ≫ₛ a = e₂)
    (hbp : b ≫ₛ p = e₁) (hra : r ≫ₛ a = e₁) (hrp : r ≫ₛ p = e₀) (c : b ≫ₛ p = r ≫ₛ a) {M : Mod(X)}
    (θ : (dmModulePullback a hX hD).obj M ⟶ (dmModulePullback p hX hD).obj M) :
    HEq (dmModulePullbackHomTo hT hD hX b hba hbp θ ≫ dmModulePullbackHomTo hT hD hX r hra hrp θ)
      (dmModulePullbackHom b hT hD hX θ ≫
        eqToHom (congrArg (fun k => (dmModulePullback k hX hT).obj M) c) ≫
          dmModulePullbackHom r hT hD hX θ) :=
  heq_comp_eqToHom_comp _ _ _ _ (congrArg (fun k => (dmModulePullback k hX hT).obj M) hba)
    (congrArg (fun k => (dmModulePullback k hX hT).obj M) hbp)
    (congrArg (fun k => (dmModulePullback k hX hT).obj M) hrp)
    (congrArg (fun k => (dmModulePullback k hX hT).obj M) c)
    (dmModulePullbackHomTo_heq hT hD hX b hba hbp θ) (dmModulePullbackHomTo_heq hT hD hX r hra hrp θ)

/-- A cocycle identity for the pull-backs with named composites, in the form with the pull-backs
along the composites themselves. -/
theorem dmModulePullbackHom_heq_of_homTo {m b r : StackInGroupoids.Hom T D}
    {a p : StackInGroupoids.Hom D X} {e₀ e₁ e₂ : StackInGroupoids.Hom T X} (hma : m ≫ₛ a = e₂)
    (hmp : m ≫ₛ p = e₀) (hba : b ≫ₛ a = e₂) (hbp : b ≫ₛ p = e₁) (hra : r ≫ₛ a = e₁)
    (hrp : r ≫ₛ p = e₀) (c : b ≫ₛ p = r ≫ₛ a) {M : Mod(X)}
    (θ : (dmModulePullback a hX hD).obj M ⟶ (dmModulePullback p hX hD).obj M)
    (h : dmModulePullbackHomTo hT hD hX m hma hmp θ =
      dmModulePullbackHomTo hT hD hX b hba hbp θ ≫ dmModulePullbackHomTo hT hD hX r hra hrp θ) :
    HEq (dmModulePullbackHom m hT hD hX θ)
      (dmModulePullbackHom b hT hD hX θ ≫
        eqToHom (congrArg (fun k => (dmModulePullback k hX hT).obj M) c) ≫
          dmModulePullbackHom r hT hD hX θ) :=
  (dmModulePullbackHomTo_heq hT hD hX m hma hmp θ).symm.trans ((heq_of_eq h).trans
    (dmModulePullbackHomTo_comp_heq hT hD hX hba hbp hra hrp c θ))

end HodgeAtoms
