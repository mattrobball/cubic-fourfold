module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.coinduced
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.cycles
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.pull_to

/-!
# The translation equation for coinduced modules on a groupoid of stacks
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp
local notation "Mod(" X ")" =>
  SheafOfModules (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))

set_option backward.isDefEq.respectTransparency false

section To

variable {T D X : StackInGroupoids.{u}} (hT : IsDeligneMumford T) (hD : IsDeligneMumford D)
  (hX : IsDeligneMumford X)

/-- Pull-backs with named composites preserve maps induced on homology. -/
theorem IsInducedOnHomology.homTo (k : StackInGroupoids.Hom T D) {p q : StackInGroupoids.Hom D X}
    {p' q' : StackInGroupoids.Hom T X} (hp : k ≫ₛ p = p') (hq : k ≫ₛ q = q')
    {C C' : CochainComplex Mod(X) ℤ} {n : ℤ}
    {φ : (dmModulePullback p hX hD).obj (C.X n) ⟶ (dmModulePullback q hX hD).obj (C'.X n)}
    {χ : (dmModulePullback p hX hD).obj (C.homology n) ⟶
      (dmModulePullback q hX hD).obj (C'.homology n)}
    (h : IsInducedOnHomology (dmModulePullback p hX hD) (dmModulePullback q hX hD) C C' n φ χ) :
    IsInducedOnHomology (dmModulePullback p' hX hT) (dmModulePullback q' hX hT) C C' n
      (dmModulePullbackHomTo hT hD hX k hp hq φ) (dmModulePullbackHomTo hT hD hX k hp hq χ) := by
  obtain ⟨ζ, h₁, h₂⟩ := isInducedOnHomology_iff.mp h
  refine isInducedOnHomology_iff.mpr ⟨dmModulePullbackHomTo hT hD hX k hp hq ζ, ?_, ?_⟩
  · rw [← dmModulePullbackHomTo_map hT hD hX k hq, ← dmModulePullbackHomTo_map hT hD hX k hp,
      ← dmModulePullbackHomTo_comp hT hD hX k hp hq hq, h₁,
      dmModulePullbackHomTo_comp hT hD hX k hp hp hq]
  · rw [← dmModulePullbackHomTo_map hT hD hX k hq, ← dmModulePullbackHomTo_map hT hD hX k hp,
      ← dmModulePullbackHomTo_comp hT hD hX k hp hq hq, ← h₂,
      dmModulePullbackHomTo_comp hT hD hX k hp hp hq]


end To

variable {X U T : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hU : IsDeligneMumford U)
  (hT : IsDeligneMumford T) {p a : StackInGroupoids.Hom U X} {q b m : StackInGroupoids.Hom T U}
  {d₀ d₁ d₂ : StackInGroupoids.Hom T X}
  (hqp : q ≫ₛ p = d₀) (hqa : q ≫ₛ a = d₁) (hbp : b ≫ₛ p = d₁) (hba : b ≫ₛ a = d₂)
  (hmp : m ≫ₛ p = d₀) (hma : m ≫ₛ a = d₂)

/-- The translation equation: the pull-back of `x : p^* J ⟶ a^* J` along `q` followed by the pull-back
of `ev : p^* J ⟶ a^* N` along `b` is the pull-back of `ev` along `m`. -/
def IsTranslationEquation {J N : Mod(X)}
    (x : (dmModulePullback p hX hU).obj J ⟶ (dmModulePullback a hX hU).obj J)
    (ev : (dmModulePullback p hX hU).obj J ⟶ (dmModulePullback a hX hU).obj N) : Prop :=
  dmModulePullbackHomTo hT hU hX q hqp hqa x ≫ dmModulePullbackHomTo hT hU hX b hbp hba ev =
    dmModulePullbackHomTo hT hU hX m hmp hma ev

theorem isTranslationEquation_iff {J N : Mod(X)}
    (x : (dmModulePullback p hX hU).obj J ⟶ (dmModulePullback a hX hU).obj J)
    (ev : (dmModulePullback p hX hU).obj J ⟶ (dmModulePullback a hX hU).obj N) :
    IsTranslationEquation hX hU hT hqp hqa hbp hba hmp hma x ev ↔
      dmModulePullbackHomTo hT hU hX q hqp hqa x ≫ dmModulePullbackHomTo hT hU hX b hbp hba ev =
        dmModulePullbackHomTo hT hU hX m hmp hma ev := by
  unfold IsTranslationEquation
  exact Iff.rfl

variable {hX hU hT hqp hqa hbp hba hmp hma}

/-- The translation equation in degree `n` of complexes gives the translation equation for the maps
induced on homology. -/
theorem IsTranslationEquation.on_homology {J D : CochainComplex Mod(X) ℤ} {n : ℤ}
    [(dmModulePullback d₀ hX hT).PreservesEpimorphisms]
    [(dmModulePullback d₂ hX hT).PreservesMonomorphisms]
    {x : (dmModulePullback p hX hU).obj (J.X n) ⟶ (dmModulePullback a hX hU).obj (J.X n)}
    {ev : (dmModulePullback p hX hU).obj (J.X n) ⟶ (dmModulePullback a hX hU).obj (D.X n)}
    {x' : (dmModulePullback p hX hU).obj (J.homology n) ⟶
      (dmModulePullback a hX hU).obj (J.homology n)}
    {ev' : (dmModulePullback p hX hU).obj (J.homology n) ⟶
      (dmModulePullback a hX hU).obj (D.homology n)}
    (h : IsTranslationEquation hX hU hT hqp hqa hbp hba hmp hma x ev)
    (hx : IsInducedOnHomology (dmModulePullback p hX hU) (dmModulePullback a hX hU) J J n x x')
    (he : IsInducedOnHomology (dmModulePullback p hX hU) (dmModulePullback a hX hU) J D n ev ev') :
    IsTranslationEquation hX hU hT hqp hqa hbp hba hmp hma x' ev' := by
  have h₁ := (hx.homTo hT hU hX q hqp hqa).comp (he.homTo hT hU hX b hbp hba)
  rw [(isTranslationEquation_iff hX hU hT hqp hqa hbp hba hmp hma _ _).mp h] at h₁
  exact (isTranslationEquation_iff hX hU hT hqp hqa hbp hba hmp hma _ _).mpr
    (h₁.unique (he.homTo hT hU hX m hmp hma))

/-- For a coinduced module at most one map satisfies the translation equation. -/
theorem IsCoinducedModuleEvaluation.translation_unique {Q : StackInGroupoids.{u}}
    {hQ : IsDeligneMumford Q} {r : StackInGroupoids.Hom Q T} {c : StackInGroupoids.Hom Q U}
    {f₀ f₂ f₃ : StackInGroupoids.Hom Q X} {h₀ : r ≫ₛ d₀ = f₀} {h₂ : r ≫ₛ d₂ = f₂}
    {hcp : c ≫ₛ p = f₂} {hca : c ≫ₛ a = f₃} {J N : Mod(X)}
    {ev : (dmModulePullback p hX hU).obj J ⟶ (dmModulePullback a hX hU).obj N}
    (h : IsCoinducedModuleEvaluation hX hU hT hQ hqp hqa hbp hba h₀ h₂ hcp hca ev)
    {x x' : (dmModulePullback p hX hU).obj J ⟶ (dmModulePullback a hX hU).obj J}
    (hx : IsTranslationEquation hX hU hT hqp hqa hbp hba hmp hma x ev)
    (hx' : IsTranslationEquation hX hU hT hqp hqa hbp hba hmp hma x' ev) : x = x' :=
  (h.face J).1 (((isTranslationEquation_iff hX hU hT hqp hqa hbp hba hmp hma _ _).mp hx).trans
    ((isTranslationEquation_iff hX hU hT hqp hqa hbp hba hmp hma _ _).mp hx').symm)

end HodgeAtoms
