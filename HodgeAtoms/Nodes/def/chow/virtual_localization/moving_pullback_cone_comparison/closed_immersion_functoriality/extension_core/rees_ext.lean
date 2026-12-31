module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.nested_rees
public import HodgeAtoms.Nodes.«def».chow.deformation_space.affine_chart
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

public section
open CategoryTheory AlgebraicGeometry Ideal.extendedReesAlgebra LaurentPolynomial
namespace HodgeAtoms.Stack

/-- Two maps from an extended Rees ring coincide if they agree on constants, the parameter and the degree one classes of ideal generators. -/
theorem coneSpecialization_reesExt {R A : Type} [CommRing R] [CommRing A]
    (I : Ideal R) (G : Set R) (e : I = Ideal.span G)
    (p q : I.extendedReesAlgebra →+* A)
    (hc : ∀ r, p (algebraMap R _ r) = q (algebraMap R _ r))
    (ht : p (tInv I) = q (tInv I))
    (h : ∀ a ∈ G, ∀ x, tInv I * x = algebraMap R I.extendedReesAlgebra a → p x = q x) :
    p = q := by
  subst I
  let I := Ideal.span G
  let : Algebra R A := (p.comp (algebraMap R I.extendedReesAlgebra)).toAlgebra
  let f : I.extendedReesAlgebra →ₐ[R] A := { p with commutes' := fun _ => rfl }
  let g : I.extendedReesAlgebra →ₐ[R] A := { q with commutes' := fun r => (hc r).symm }
  let U := (AlgHom.equalizer f g).map I.extendedReesAlgebra.val
  have gen (a : R) (ha : a ∈ G) : C a * T 1 ∈ U := by
    have ha' : a ∈ I := Ideal.subset_span ha
    let y : I.extendedReesAlgebra :=
      ⟨C a * T 1, Ideal.C_mul_T_mem_extendedReesAlgebra_iff.mpr (by simpa using ha')⟩
    refine Subalgebra.mem_map.mpr ⟨y, (AlgHom.mem_equalizer _ _ _).mpr (h a ha y ?_), rfl⟩
    apply Subtype.ext
    rw [Subalgebra.coe_mul, coe_tInv, Subalgebra.coe_algebraMap, ← C_eq_algebraMap]
    change T (-1) * (C a * T 1) = C a
    rw [mul_left_comm, ← T_add, neg_add_cancel, T_zero, mul_one]
  apply RingHom.ext
  intro a
  have ha : (a : LaurentPolynomial R) ∈ U :=
    rees_mem_of_generators G (RingHom.id _) U.toSubring
      (fun r => by change C r ∈ U; rw [C_eq_algebraMap]; exact U.algebraMap_mem r)
      (Subalgebra.mem_map.mpr ⟨tInv I, (AlgHom.mem_equalizer _ _ _).mpr ht, coe_tInv I⟩)
      gen a.property
  obtain ⟨b, hb, hba⟩ := Subalgebra.mem_map.mp ha
  have eq : b = a := Subtype.ext hba
  exact eq ▸ (AlgHom.mem_equalizer f g b).mp hb

end HodgeAtoms.Stack
