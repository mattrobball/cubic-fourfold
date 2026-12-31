module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_projection_maps

/-! The value of a projection of an element of the source filtration, as one named function of the
projection maps, the map to the completion, the degree and the element. -/

public noncomputable section

namespace HodgeAtoms

variable {V VT VB VZ : Type*}
  [AddCommGroup V] [Module ℂ V] [AddCommMonoid VT] [Module ℂ VT]
  [AddCommMonoid VB] [Module ℂ VB] [AddCommMonoid VZ] [Module ℂ VZ]
  {G : Σ' (carrier : ℤ → Submodule ℂ V) (levels : ∀ w, ℕ → Submodule ℂ (carrier w)),
    ∀ w, Antitone (levels w)}
  {XT : ℤ → Submodule ℂ VT} {XB : ℤ → Submodule ℂ VB} {ZB : ℤ → Submodule ℂ VZ} {r : ℕ}

/-- The value of the blowup projection at an element of the source filtration. -/
def blowupColumn (maps : FourierProjectionMaps G XT XB ZB r)
    (embed : ∀ w : ℤ, (G.1 w) →ₗ[ℂ]
      (TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)).lim)
    (w : ℤ) (x : G.1 w) : VT := (maps.blowup w (embed w x)).val

/-- The value of the base projection at an element of the source filtration. -/
def baseColumn (maps : FourierProjectionMaps G XT XB ZB r)
    (embed : ∀ w : ℤ, (G.1 w) →ₗ[ℂ]
      (TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)).lim)
    (w : ℤ) (x : G.1 w) : VB := (maps.base w (embed w x)).val

/-- The value of one of the center projections at an element of the source filtration. -/
def centerColumn (maps : FourierProjectionMaps G XT XB ZB r)
    (embed : ∀ w : ℤ, (G.1 w) →ₗ[ℂ]
      (TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)).lim)
    (j : Fin (r - 1)) (w : ℤ) (x : G.1 w) : VZ := (maps.center j w (embed w x)).val

theorem blowupColumn_def (maps : FourierProjectionMaps G XT XB ZB r)
    (embed : ∀ w : ℤ, (G.1 w) →ₗ[ℂ]
      (TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)).lim)
    (w : ℤ) (x : G.1 w) : blowupColumn maps embed w x = (maps.blowup w (embed w x)).val := by
  rfl

theorem baseColumn_def (maps : FourierProjectionMaps G XT XB ZB r)
    (embed : ∀ w : ℤ, (G.1 w) →ₗ[ℂ]
      (TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)).lim)
    (w : ℤ) (x : G.1 w) : baseColumn maps embed w x = (maps.base w (embed w x)).val := by
  rfl

theorem centerColumn_def (maps : FourierProjectionMaps G XT XB ZB r)
    (embed : ∀ w : ℤ, (G.1 w) →ₗ[ℂ]
      (TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)).lim)
    (j : Fin (r - 1)) (w : ℤ) (x : G.1 w) :
    centerColumn maps embed j w x = (maps.center j w (embed w x)).val := by
  rfl

end HodgeAtoms
