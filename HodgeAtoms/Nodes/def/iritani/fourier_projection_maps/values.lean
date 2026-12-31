module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_projection_maps

public section

namespace HodgeAtoms

namespace FourierProjectionMaps

variable {V VT VB VZ : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommMonoid VT] [Module ℂ VT]
    [AddCommMonoid VB] [Module ℂ VB] [AddCommMonoid VZ] [Module ℂ VZ]
    {G : Σ' (carrier : ℤ → Submodule ℂ V) (levels : ∀ w, ℕ → Submodule ℂ (carrier w)),
      ∀ w, Antitone (levels w)}
    {XT : ℤ → Submodule ℂ VT} {XB : ℤ → Submodule ℂ VB} {ZB : ℤ → Submodule ℂ VZ} {r : ℕ}
    (maps : FourierProjectionMaps G XT XB ZB r)

/-- The value of the blowup projection at the class of an element of the source of weight `w`. -/
noncomputable def blowupValue (w : ℤ) (t : G.1 w) : VT :=
  (maps.blowup w
    (TauCeti.ModuleTower.toLimQuotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w) t)).val

/-- The blowup projection at the class of an element is its named value. -/
theorem blowup_eq_blowupValue (w : ℤ) (t : G.1 w) :
    (maps.blowup w
      (TauCeti.ModuleTower.toLimQuotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w) t)).val =
      maps.blowupValue w t := by
  rfl

/-- The value of the blowup projection lies in the target of its weight. -/
theorem blowupValue_mem (w : ℤ) (t : G.1 w) : maps.blowupValue w t ∈ XT w :=
  (maps.blowup w _).2

/-- The value of the blowup projection depends only on the element, not on the way its weight is
written. -/
theorem blowupValue_congr {w w' : ℤ} (hw : w' = w) (u : G.1 w') (t : G.1 w) (h : u.val = t.val) :
    maps.blowupValue w' u = maps.blowupValue w t := by
  subst hw
  rw [Subtype.ext h]

/-- The value of the base projection at the class of an element of the source of weight `w`. -/
noncomputable def baseValue (w : ℤ) (t : G.1 w) : VB :=
  (maps.base w
    (TauCeti.ModuleTower.toLimQuotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w) t)).val

/-- The base projection at the class of an element is its named value. -/
theorem base_eq_baseValue (w : ℤ) (t : G.1 w) :
    (maps.base w
      (TauCeti.ModuleTower.toLimQuotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w) t)).val =
      maps.baseValue w t := by
  rfl

/-- The value of the base projection lies in the target of its weight. -/
theorem baseValue_mem (w : ℤ) (t : G.1 w) : maps.baseValue w t ∈ XB w :=
  (maps.base w _).2

/-- The value of the base projection depends only on the element, not on the way its weight is
written. -/
theorem baseValue_congr {w w' : ℤ} (hw : w' = w) (u : G.1 w') (t : G.1 w) (h : u.val = t.val) :
    maps.baseValue w' u = maps.baseValue w t := by
  subst hw
  rw [Subtype.ext h]

/-- The value of the center projection at the class of an element of the source of weight `w`. -/
noncomputable def centerValue (j : Fin (r - 1)) (w : ℤ) (t : G.1 w) : VZ :=
  (maps.center j w
    (TauCeti.ModuleTower.toLimQuotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w) t)).val

/-- The center projection at the class of an element is its named value. -/
theorem center_eq_centerValue (j : Fin (r - 1)) (w : ℤ) (t : G.1 w) :
    (maps.center j w
      (TauCeti.ModuleTower.toLimQuotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w) t)).val =
      maps.centerValue j w t := by
  rfl

/-- The value of the center projection lies in the target of its weight. -/
theorem centerValue_mem (j : Fin (r - 1)) (w : ℤ) (t : G.1 w) : maps.centerValue j w t ∈ ZB (w - r) :=
  (maps.center j w _).2

/-- The value of the center projection depends only on the element, not on the way its weight is
written. -/
theorem centerValue_congr (j : Fin (r - 1)) {w w' : ℤ} (hw : w' = w) (u : G.1 w') (t : G.1 w) (h : u.val = t.val) :
    maps.centerValue j w' u = maps.centerValue j w t := by
  subst hw
  rw [Subtype.ext h]

end FourierProjectionMaps

end HodgeAtoms
