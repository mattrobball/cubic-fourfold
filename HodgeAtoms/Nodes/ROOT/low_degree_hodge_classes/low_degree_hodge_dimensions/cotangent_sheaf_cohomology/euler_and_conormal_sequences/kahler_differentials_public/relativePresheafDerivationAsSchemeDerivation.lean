module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic

/-!
# Scheme-level universal property of relative Kähler differentials

This definition states the global existence and universal property for every
scheme over `Spec ℂ`. It uses the existing category of module sheaves and the
existing relative derivations. Proving this proposition, and hence constructing
the representing module sheaf and its derivation, remains an obligation.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u



/-- Regard a derivation along the base map as a derivation over the base ring. -/
@[blueprint "relativePresheafDerivationAsSchemeDerivation"]
def relativePresheafDerivationAsSchemeDerivation
    {R : Type u} [CommRing R] (Y : Scheme.{u})
    (f : Y ⟶ Spec (CommRingCat.of R)) (M : Y.Modules)
    (D : PresheafOfModulesOfCommRing.Derivation M.val f.c) :
    letI : Y.Over (Spec (CommRingCat.of R)) := ⟨f⟩
    M.Derivation R := by
  classical
  let _ : Y.Over (Spec (CommRingCat.of R)) := ⟨f⟩
  exact
    { d := D.d
      d_mul := D.d_mul
      d_map := D.d_map
      d_app := fun {U} z ↦ by
        rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE]
        change D.d ((f.appLE ⊤ U.unop (by simp)).hom
          ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom z)) = 0
        change D.d ((Y.presheaf.map (homOfLE
          (show U.unop ≤ f ⁻¹ᵁ ⊤ by simp)).op).hom
            ((f.app ⊤).hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom z))) = 0
        let i := (homOfLE (show U.unop ≤ f ⁻¹ᵁ ⊤ by simp)).op
        let z' := (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom z
        have hz : D.d ((f.app ⊤).hom z') = 0 :=
          D.d_app (X := Opposite.op ⊤) z'
        exact (D.d_map i ((f.app ⊤).hom z')).trans
          ((congrArg (fun x ↦ (M.val.map i).hom x) hz).trans (map_zero _)) }
