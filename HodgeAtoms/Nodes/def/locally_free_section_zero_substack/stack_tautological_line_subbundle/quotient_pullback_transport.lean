module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

public section

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms.Stack

universe u

/-- A quotient factorization is preserved when its projections and target modules are
replaced by equal ones and its quotient maps are identified heterogeneously. -/
theorem quotient_pullback_transport {X Y S S' : Scheme.{u}} (k kA : X ⟶ Y) (g : S' ⟶ S) (ek : k = kA)
    (r rA : Y ⟶ S) (r₂ r₂A : X ⟶ S') (er : r = rA) (er₂ : r₂ = r₂A)
    (w : k ≫ r = r₂ ≫ g)
    {M : S.Modules} {N : S'.Modules} (m : (pullback g).obj M ⟶ N)
    {L LA : Y.Modules} {L₂ L₂A : X.Modules} (eL : L = LA) (eL₂ : L₂ = L₂A)
    (q : (pullback r).obj M ⟶ L) (qA : (pullback rA).obj M ⟶ LA) (hq : HEq q qA)
    (q₂ : (pullback r₂).obj N ⟶ L₂) (q₂A : (pullback r₂A).obj N ⟶ L₂A) (hq₂ : HEq q₂ q₂A)
    (hA : ∃ wA : kA ≫ rA = r₂A ≫ g,
      ∃ ψA : (pullback kA).obj LA ⟶ L₂A,
      (pullbackComp r₂A g).hom.app M ≫ (pullbackCongr wA.symm).hom.app M ≫
        (pullbackComp kA rA).inv.app M ≫ (pullback kA).map qA ≫ ψA =
        (pullback r₂A).map m ≫ q₂A) :
    ∃ ψ : (pullback k).obj L ⟶ L₂,
      (pullbackComp r₂ g).hom.app M ≫ (pullbackCongr w.symm).hom.app M ≫
        (pullbackComp k r).inv.app M ≫ (pullback k).map q ≫ ψ =
        (pullback r₂).map m ≫ q₂ := by
  obtain ⟨wA, ψA, hA⟩ := hA
  subst kA
  subst rA
  subst r₂A
  subst LA
  subst L₂A
  cases hq
  cases hq₂
  exact ⟨ψA, hA⟩

end HodgeAtoms.Stack
