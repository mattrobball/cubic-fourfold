module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.pull_to
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.module_pullback_square
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.module_pullback_square.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api

/-!
# Base change of maps into a direct image, with named composites
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp
local notation "Mod(" X ")" =>
  SheafOfModules (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))

set_option backward.isDefEq.respectTransparency false

variable {X D U Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hD : IsDeligneMumford D)
  (hU : IsDeligneMumford U) (hY : IsDeligneMumford Y)
  {e g : StackInGroupoids.Hom D X} {q : StackInGroupoids.Hom Y D}
  {f l : StackInGroupoids.Hom U X} {k : StackInGroupoids.Hom Y U}
  {f₀ f₁ f₂ : StackInGroupoids.Hom Y X}
  (hqe : q ≫ₛ e = f₀) (hqg : q ≫ₛ g = f₁) (hkf : k ≫ₛ f = f₁) (hkl : k ≫ₛ l = f₂)
  (comm : q ≫ₛ g = k ≫ₛ f)

/-- The comparison around a strictly commuting square, at a module. -/
theorem dmModulePullbackSquare_app_of_comm (J : Mod(X)) :
    (dmModulePullbackSquare hY hD hU hX q g k f comm).hom.app J =
      (dmModulePullbackComp q g hY hD hX).hom.app J ≫
        eqToHom (congrArg (fun r => (dmModulePullback r hX hY).obj J) comm) ≫
          (dmModulePullbackComp k f hY hU hX).inv.app J := by
  rw [dmModulePullbackSquare_def]
  exact congrArg (fun t => (dmModulePullbackComp q g hY hD hX).hom.app J ≫ t ≫
    (dmModulePullbackComp k f hY hU hX).inv.app J) (dmModulePullbackCongr_hom_app hX hY comm J)

/-- The inverse of the comparison around a strictly commuting square is the comparison around the
same square read in the other direction. -/
theorem dmModulePullbackSquare_inv_app (J : Mod(X)) :
    (dmModulePullbackSquare hY hU hD hX k f q g comm.symm).inv.app J =
      (dmModulePullbackSquare hY hD hU hX q g k f comm).hom.app J := by
  have h : (dmModulePullbackSquare hY hU hD hX k f q g comm.symm).hom.app J ≫
      (dmModulePullbackSquare hY hD hU hX q g k f comm).hom.app J = 𝟙 _ := by
    rw [dmModulePullbackSquare_app_of_comm hX hD hU hY comm,
      dmModulePullbackSquare_app_of_comm hX hU hD hY]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    exact Iso.hom_inv_id_app _ _
  exact (cancel_epi ((dmModulePullbackSquare hY hU hD hX k f q g comm.symm).hom.app J)).mp
    ((Iso.hom_inv_id_app _ _).trans h.symm)

/-- The composite of two maps, each written with identifications of objects at its two ends, regrouped
around the map between the two middle factors. -/
theorem comp_eq_regroup {C : Type*} [Category* C] {A₀ A₁ A₂ A₃ B₁ B₂ B₃ D₁ D₂ D₃ D₄ : C}
    (i₀ : A₀ = A₁) (cₑ : A₁ ⟶ A₂) (z : A₂ ⟶ A₃) (c₁ : A₃ ⟶ B₁) (i₁ : B₁ = B₂) (i₂ : B₂ = B₃)
    (c₂ : B₃ ⟶ D₁) (v : D₁ ⟶ D₂) (c₃ : D₂ ⟶ D₃) (i₃ : D₃ = D₄) (i : B₁ = B₃)
    {T₁ : A₁ ⟶ B₁} {T₂ : B₃ ⟶ D₃} {H₁ : A₀ ⟶ B₂} {H₂ : B₂ ⟶ D₄} {s : A₃ ⟶ D₁}
    (t₁ : T₁ = cₑ ≫ z ≫ c₁) (t₂ : T₂ = c₂ ≫ v ≫ c₃) (h₁ : H₁ = eqToHom i₀ ≫ T₁ ≫ eqToHom i₁)
    (h₂ : H₂ = eqToHom i₂ ≫ T₂ ≫ eqToHom i₃) (hs : s = c₁ ≫ eqToHom i ≫ c₂) :
    H₁ ≫ H₂ = (eqToHom i₀ ≫ cₑ) ≫ (z ≫ s ≫ v) ≫ c₃ ≫ eqToHom i₃ := by
  subst h₁ h₂ hs t₁ t₂ i₀ i₁ i₂ i₃
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc]

/-- A family of maps is bijective when it is bijective after removing isomorphisms at both ends. -/
theorem bijective_of_iso_comp {C : Type*} [Category* C] {Z : Type*} {A B A' B' : C}
    (H : Z → (A ⟶ B)) (K : Z → (A' ⟶ B')) (α : A ⟶ A') (β : B' ⟶ B) [IsIso α] [IsIso β]
    (hH : ∀ z, H z = α ≫ K z ≫ β) (hK : Function.Bijective K) : Function.Bijective H := by
  constructor
  · intro z z' hz
    rw [hH, hH] at hz
    exact hK.1 ((cancel_mono β).mp ((cancel_epi α).mp hz))
  · intro t
    obtain ⟨z, hz⟩ := hK.2 (inv α ≫ t ≫ inv β)
    refine ⟨z, ?_⟩
    rw [hH, hz, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
      IsIso.hom_inv_id_assoc]

/-- Pulling `z : e^* M ⟶ g^* J` back along `q` and composing with the pull-back of
`ev : f^* J ⟶ l^* N` along `k` is, up to the comparisons at the two ends, the composite through the
square of `q`, `g`, `k` and `f`. -/
theorem dmModulePullbackHomTo_comp_eq_square {M J N : Mod(X)}
    (z : (dmModulePullback e hX hD).obj M ⟶ (dmModulePullback g hX hD).obj J)
    (ev : (dmModulePullback f hX hU).obj J ⟶ (dmModulePullback l hX hU).obj N) :
    dmModulePullbackHomTo hY hD hX q hqe hqg z ≫ dmModulePullbackHomTo hY hU hX k hkf hkl ev =
      (eqToHom (congrArg (fun r => (dmModulePullback r hX hY).obj M) hqe.symm) ≫
        (dmModulePullbackComp q e hY hD hX).inv.app M) ≫
      ((dmModulePullback q hD hY).map z ≫
        (dmModulePullbackSquare hY hD hU hX q g k f comm).hom.app J ≫
          (dmModulePullback k hU hY).map ev) ≫
      ((dmModulePullbackComp k l hY hU hX).hom.app N ≫
        eqToHom (congrArg (fun r => (dmModulePullback r hX hY).obj N) hkl)) := by
  exact comp_eq_regroup (congrArg (fun r => (dmModulePullback r hX hY).obj M) hqe.symm) _ _ _
    (congrArg (fun r => (dmModulePullback r hX hY).obj J) hqg)
    (congrArg (fun r => (dmModulePullback r hX hY).obj J) hkf.symm) _ _ _
    (congrArg (fun r => (dmModulePullback r hX hY).obj N) hkl)
    (congrArg (fun r => (dmModulePullback r hX hY).obj J) comm)
    (dmModulePullbackHom_def q hY hD hX z) (dmModulePullbackHom_def k hY hU hX ev)
    (dmModulePullbackHomTo_def hY hD hX q hqe hqg z)
    (dmModulePullbackHomTo_def hY hU hX k hkf hkl ev)
    (dmModulePullbackSquare_app_of_comm hX hD hU hY comm J)

/-- When maps into the pullback of `J` along `g` correspond to maps after pullback along `q` and
composition with `ev`, the same is true for the pull-backs with named composites. -/
theorem dmModulePullbackHomTo_transpose_bijective {M J N : Mod(X)}
    (ev : (dmModulePullback f hX hU).obj J ⟶ (dmModulePullback l hX hU).obj N)
    (h : Function.Bijective fun z : (dmModulePullback e hX hD).obj M ⟶
        (dmModulePullback g hX hD).obj J =>
      (dmModulePullback q hD hY).map z ≫
        (dmModulePullbackSquare hY hD hU hX q g k f comm).hom.app J ≫
          (dmModulePullback k hU hY).map ev) :
    Function.Bijective fun z : (dmModulePullback e hX hD).obj M ⟶
        (dmModulePullback g hX hD).obj J =>
      dmModulePullbackHomTo hY hD hX q hqe hqg z ≫
        dmModulePullbackHomTo hY hU hX k hkf hkl ev := by
  exact bijective_of_iso_comp _ _ _ _
    (fun z => dmModulePullbackHomTo_comp_eq_square hX hD hU hY hqe hqg hkf hkl comm z ev) h

end HodgeAtoms
