module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.RingTheory.ReesAlgebra.Extended
import Mathlib.RingTheory.Flat.Localization

public section
universe u
namespace HodgeAtoms
open AlgebraicGeometry CategoryTheory Limits Opposite Ideal.extendedReesAlgebra
open scoped TensorProduct

/-- A flat morphism pulls a global section with regular germs back to one with regular germs. -/
theorem isSMulRegular_germ_of_flat {T' T : Scheme.{u}} (f : T' ⟶ T) [Flat f] (s : Γ(T, ⊤))
    (h : ∀ x : T, IsSMulRegular (T.presheaf.stalk x) (T.presheaf.germ ⊤ x trivial s)) (x : T') :
    IsSMulRegular (T'.presheaf.stalk x) (T'.presheaf.germ ⊤ x trivial (f.appTop s)) := by
  let : Algebra (T.presheaf.stalk (f x)) (T'.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
  have : Module.Flat (T.presheaf.stalk (f x)) (T'.presheaf.stalk x) := Flat.stalkMap f x
  have h1 := (h (f x)).of_flat (S := T'.presheaf.stalk x)
  have e := Scheme.Hom.germ_stalkMap_apply f ⊤ x trivial s
  exact (congrArg (IsSMulRegular (T'.presheaf.stalk x)) e).mp h1

/-- A regular element of a ring has regular germs on the spectrum. -/
theorem isSMulRegular_germ_Spec {A : CommRingCat.{u}} (a : A) (h : IsSMulRegular A a)
    (x : Spec A) :
    IsSMulRegular ((Spec A).presheaf.stalk x)
      ((Spec A).presheaf.germ ⊤ x trivial ((Scheme.ΓSpecIso A).inv a)) := by
  let : Algebra A ((Spec A).presheaf.stalk x) :=
    ((Scheme.ΓSpecIso A).inv ≫ (Spec A).presheaf.germ ⊤ x trivial).hom.toAlgebra
  have hx : x.asIdeal.IsPrime := PrimeSpectrum.isPrime x
  have : IsLocalization.AtPrime ((Spec A).presheaf.stalk x) x.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk A x
  have : Module.Flat A ((Spec A).presheaf.stalk x) :=
    IsLocalization.flat _ x.asIdeal.primeCompl
  exact h.of_flat (S := (Spec A).presheaf.stalk x)

/-- A global section with regular germs is regular. -/
theorem isSMulRegular_of_germ {T : Scheme.{u}} (s : Γ(T, ⊤))
    (h : ∀ x : T, IsSMulRegular (T.presheaf.stalk x) (T.presheaf.germ ⊤ x trivial s)) :
    IsSMulRegular Γ(T, ⊤) s := by
  intro a b hab
  refine TopCat.Presheaf.section_ext T.sheaf ⊤ a b fun x hx => h x ?_
  have := congrArg (T.presheaf.germ ⊤ x trivial) hab
  simp only [smul_eq_mul, map_mul] at this ⊢
  exact this

/-- The parameter of the extended Rees algebra is regular. -/
theorem isSMulRegular_tInv {R : Type u} [CommRing R] (I : Ideal R) :
    IsSMulRegular ↥I.extendedReesAlgebra (tInv I) := by
  intro a b h
  apply Subtype.ext
  have h1 : LaurentPolynomial.T (-1) * (a : LaurentPolynomial R) =
      LaurentPolynomial.T (-1) * (b : LaurentPolynomial R) := by
    have := congrArg (Subtype.val) h
    simpa only [smul_eq_mul, Subalgebra.coe_mul, coe_tInv] using this
  have h2 := congrArg (LaurentPolynomial.T 1 * ·) h1
  simpa only [← mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero,
    one_mul] using h2

end HodgeAtoms
