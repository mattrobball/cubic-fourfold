module
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian

public noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms

/-- Lift a cotangent eigenvector through a quotient whose kernel carries
a distinct scalar. The difference with that scalar factors through the
quotient and supplies the lift after rescaling. -/
theorem seidelCotangentEigenLift {X : Scheme.{0}} {P M Q K : X.Modules}
    (z : P ⟶ M) (q : M ⟶ Q) (hz : z ≫ q = 0)
    (hex : (ShortComplex.mk z q hz).Exact) [Epi q]
    (a : M ⟶ M) (b : Q ⟶ Q) (ha : a ≫ q = q ≫ b)
    (x y : Γ(X, ⊤)) (hxy : IsUnit (x - y))
    (hy : z ≫ a = globalSectionsSmul P y ≫ z)
    (l : K ⟶ Q) (hl : l ≫ b = globalSectionsSmul K x ≫ l) :
    ∃ m : K ⟶ M, m ≫ q = l ∧ m ≫ a = globalSectionsSmul K x ≫ m := by
  have h : z ≫ (a - globalSectionsSmul M y) = 0 := by
    rw [Preadditive.comp_sub, hy, globalSectionsSmul_naturality, sub_self]
  obtain ⟨d, hd⟩ := hex.desc' (a - globalSectionsSmul M y) h
  change Q ⟶ M at d
  change q ≫ d = a - globalSectionsSmul M y at hd
  have hdq : d ≫ q = b - globalSectionsSmul Q y := by
    rw [← cancel_epi q, ← Category.assoc, hd, Preadditive.sub_comp, ha,
      globalSectionsSmul_naturality, Preadditive.comp_sub]
  have hda : d ≫ a = b ≫ d := by
    rw [← cancel_epi q, ← Category.assoc, hd, ← Category.assoc q b, ← ha,
      Category.assoc, hd, Preadditive.sub_comp, Preadditive.comp_sub,
      globalSectionsSmul_naturality]
  have hsub : globalSectionsSmul K x - globalSectionsSmul K y =
      globalSectionsSmul K (x - y) := by
    rw [sub_eq_iff_eq_add, ← globalSectionsSmul_add, sub_add_cancel]
  have hi : IsIso (globalSectionsSmul K (x - y)) :=
    isIso_globalSectionsSmul_units _ hxy.unit
  refine ⟨inv (globalSectionsSmul K (x - y)) ≫ l ≫ d, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, hdq, Preadditive.comp_sub, hl,
      ← globalSectionsSmul_naturality, ← Preadditive.sub_comp, hsub, IsIso.inv_hom_id_assoc]
  · rw [Category.assoc, Category.assoc, hda, ← Category.assoc l, hl, Category.assoc,
      globalSectionsSmul_naturality_assoc (inv (globalSectionsSmul K (x - y))) x]

end HodgeAtoms
