module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.proper_pushforward
public import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge
public import StacksFrontier.AlgebraicGeometry.Chow.TensorZeroScheme.PrincipalReductionExistence

/-!
# The Gysin class of a section depends only on the isomorphism class of the line bundle

For isomorphic invertible modules whose sections have the same zero scheme, the two Gysin classes
correspond under the identification of the zero schemes.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Chow.StacksHomotopyBridge

namespace HodgeAtoms.Stack

universe u

/-- Chow classes on the closed subschemes of two equal ideal sheaves which correspond under the
equality correspond under proper pushforward along the identification of the subschemes. -/
private theorem chowGroup_map_eqToHom {K : Type u} [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType p] {J' J : X.IdealSheafData}
    (h : J' = J) (a b : ℤ)
    (g' : Stacks.Chow.chowGroup (Stacks.Chow.fieldChowSituation K) p b →+
      Stacks.Chow.chowGroup (Stacks.Chow.fieldChowSituation K) (J'.subschemeι ≫ p) a)
    (g : Stacks.Chow.chowGroup (Stacks.Chow.fieldChowSituation K) p b →+
      Stacks.Chow.chowGroup (Stacks.Chow.fieldChowSituation K) (J.subschemeι ≫ p) a)
    (hg : HEq g' g) (x : Stacks.Chow.chowGroup (Stacks.Chow.fieldChowSituation K) p b) :
    letI : J'.subscheme.Over (Spec (CommRingCat.of K)) := ⟨J'.subschemeι ≫ p⟩
    letI : J.subscheme.Over (Spec (CommRingCat.of K)) := ⟨J.subschemeι ≫ p⟩
    ∀ [LocallyOfFiniteType (J'.subscheme ↘ Spec (CommRingCat.of K))]
      [LocallyOfFiniteType (J.subscheme ↘ Spec (CommRingCat.of K))]
      [IsLocallyNoetherian J'.subscheme] [IsLocallyNoetherian J.subscheme]
      [(eqToHom (congrArg Scheme.IdealSheafData.subscheme h)).IsOver (Spec (CommRingCat.of K))]
      [IsProper (eqToHom (congrArg Scheme.IdealSheafData.subscheme h))],
      Chow.ChowGroup.map K (eqToHom (congrArg Scheme.IdealSheafData.subscheme h))
        ((tauCeti_chowEquiv (J'.subschemeι ≫ p) a).symm (g' x)) =
          (tauCeti_chowEquiv (J.subschemeι ≫ p) a).symm (g x) := by
  subst h
  obtain rfl := eq_of_heq hg
  let : J'.subscheme.Over (Spec (CommRingCat.of K)) := ⟨J'.subschemeι ≫ p⟩
  intros
  exact DFunLike.congr_fun (Chow.ChowGroup.map_id K) _

/-- For isomorphic invertible modules whose sections have the same zero scheme, the two Gysin maps agree
under the identification of their targets. -/
private theorem heq_gysinChow {C : Stacks.Chow.ChowSituation.{u}} {X : Scheme.{u}} (p : X ⟶ C.S)
    [LocallyOfFiniteType p] (a : ℤ) {M N : X.Modules}
    [Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property N]
    (sM : Γ(M, ⊤)) (sN : Γ(N, ⊤)) (φ : M ≅ N)
    (hz : Stacks.Divisors.zeroScheme X M sM = Stacks.Divisors.zeroScheme X N sN) :
    HEq (Stacks.Chow.gysinChowOfInvertible C p a M sM)
      (Stacks.Chow.gysinChowOfInvertible C p a N sN) :=
  Stacks.Chow.heq_gysinChowOfInvertible_of_moduleIso C p a sM sN φ hz

/-- **The Gysin class depends only on the isomorphism class of the line bundle.** For an isomorphism
`M ≅ N` of invertible modules and sections with the same zero scheme, the proper pushforward along the
identification of the zero schemes takes the Gysin class for `M` to the Gysin class for `N`. -/
theorem chowGroup_map_gysin_of_moduleIso {K : Type u} [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType p] (a : ℤ) {M N : X.Modules}
    [Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property N]
    (sM : Γ(M, ⊤)) (sN : Γ(N, ⊤)) (φ : M ≅ N)
    (hz : Stacks.Divisors.zeroScheme X M sM = Stacks.Divisors.zeroScheme X N sN)
    (x : Stacks.Chow.chowGroup (Stacks.Chow.fieldChowSituation K) p (a + 1)) :
    letI : (Stacks.Divisors.zeroScheme X M sM).subscheme.Over (Spec (CommRingCat.of K)) :=
      ⟨(Stacks.Divisors.zeroScheme X M sM).subschemeι ≫ p⟩
    letI : (Stacks.Divisors.zeroScheme X N sN).subscheme.Over (Spec (CommRingCat.of K)) :=
      ⟨(Stacks.Divisors.zeroScheme X N sN).subschemeι ≫ p⟩
    ∀ [LocallyOfFiniteType
        ((Stacks.Divisors.zeroScheme X M sM).subscheme ↘ Spec (CommRingCat.of K))]
      [LocallyOfFiniteType
        ((Stacks.Divisors.zeroScheme X N sN).subscheme ↘ Spec (CommRingCat.of K))]
      [IsLocallyNoetherian (Stacks.Divisors.zeroScheme X M sM).subscheme]
      [IsLocallyNoetherian (Stacks.Divisors.zeroScheme X N sN).subscheme]
      [(eqToHom (congrArg Scheme.IdealSheafData.subscheme hz)).IsOver (Spec (CommRingCat.of K))]
      [IsProper (eqToHom (congrArg Scheme.IdealSheafData.subscheme hz))],
      Chow.ChowGroup.map K (eqToHom (congrArg Scheme.IdealSheafData.subscheme hz))
        ((tauCeti_chowEquiv ((Stacks.Divisors.zeroScheme X M sM).subschemeι ≫ p) a).symm
          (Stacks.Chow.gysinChowOfInvertible (Stacks.Chow.fieldChowSituation K) p a M sM x)) =
        (tauCeti_chowEquiv ((Stacks.Divisors.zeroScheme X N sN).subschemeι ≫ p) a).symm
          (Stacks.Chow.gysinChowOfInvertible (Stacks.Chow.fieldChowSituation K) p a N sN x) := by
  intros
  have h := heq_gysinChow (C := Stacks.Chow.fieldChowSituation K) p a sM sN φ hz
  generalize Stacks.Chow.gysinChowOfInvertible (Stacks.Chow.fieldChowSituation K) p a M sM = g' at h ⊢
  generalize Stacks.Chow.gysinChowOfInvertible (Stacks.Chow.fieldChowSituation K) p a N sN = g at h ⊢
  exact chowGroup_map_eqToHom p hz a (a + 1) g' g h x

end HodgeAtoms.Stack
