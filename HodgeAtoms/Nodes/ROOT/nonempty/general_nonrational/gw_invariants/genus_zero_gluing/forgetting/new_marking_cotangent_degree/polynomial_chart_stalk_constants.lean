module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.CohenMacaulaySlice.GivenSectionsSlice
import StacksFrontier.AlgebraicGeometry.Picard.SymmetricPower.ChartMap

public section

open AlgebraicGeometry CategoryTheory Polynomial

namespace HodgeAtoms.Stack

/-- At a closed point on an affine line chart, the base field embeds in the
base stalk compatibly with both evaluation and restriction to the chart. -/
@[blueprint "HodgeAtoms.Stack.polynomialChartStalkConstants"]
theorem polynomialChartStalkConstants {K : Type u} [Field K] [IsAlgClosed K]
    {B Z : Scheme.{u}} (f : B ⟶ Spec (.of K)) (π : Z ⟶ B) [LocallyOfFiniteType (π ≫ f)]
    (j : Spec (.of K[X]) ⟶ Z)
    (hj : j ≫ π ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K K[X])))
    (t : Spec (.of K[X])) (hz : IsClosed ({j t} : Set Z)) :
    ∃ (i : K →+* B.presheaf.stalk (π (j t))) (ε : Z.presheaf.stalk (j t) →+* K)
      (_ : IsLocalHom ε), (ε.comp (π.stalkMap (j t)).hom).comp i = RingHom.id K ∧
      ∀ a : K, (j.stalkMap t).hom ((π.stalkMap (j t)).hom (i a)) =
        (Spec (.of K[X])).presheaf.germ ⊤ t trivial ((Scheme.ΓSpecIso (.of K[X])).inv (C a)) := by
  let k := CommRingCat.of K
  let l := (Scheme.ΓSpecIso k).inv ≫ f.appTop
  let i (z : Z) := (l ≫ B.presheaf.germ ⊤ (π z) trivial).hom
  have he (z : Z) (hc : IsClosed ({z} : Set Z)) :
      ∃ ε : Z.presheaf.stalk z →+* K, IsLocalHom ε ∧
        (ε.comp (π.stalkMap z).hom).comp (i z) = RingHom.id K := by
    obtain ⟨s, hs, hsz⟩ := hc.isLocallyClosed.exists_rationalPoint_mem (π ≫ f) ⟨z, rfl⟩
    change s (IsLocalRing.closedPoint K) = z at hsz
    subst z
    let ε := (s.stalkMap (IsLocalRing.closedPoint K) ≫ (stalkClosedPointIso k).hom).hom
    refine ⟨ε, ?_, ?_⟩
    · exact Scheme.isLocalHom_stalkClosedPointTo' s
    · ext a
      change (stalkClosedPointIso k).hom ((s.stalkMap _) ((π.stalkMap _)
        (B.presheaf.germ ⊤ _ trivial (f.appTop ((Scheme.ΓSpecIso k).inv a)))) ) = a
      erw [← Stacks.AlgebraicGeometry.germ_appTop_eq_stalkMap_germ π,
        ← Stacks.AlgebraicGeometry.germ_appTop_eq_stalkMap_germ s]
      have e := congrArg Scheme.Hom.appTop hs
      rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop] at e
      have ea := ConcreteCategory.congr_hom e ((Scheme.ΓSpecIso k).inv a)
      simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at ea
      rw [ea]
      exact (ConcreteCategory.congr_hom (germ_stalkClosedPointIso_hom k)
        ((Scheme.ΓSpecIso k).inv a)).trans ((Scheme.ΓSpecIso k).inv_hom_id_apply a)
  obtain ⟨ε, hε, e⟩ := he (j t) hz
  refine ⟨i (j t), ε, hε, e, ?_⟩
  intro a
  change (j.stalkMap t) ((π.stalkMap _) (B.presheaf.germ ⊤ _ trivial
    (f.appTop ((Scheme.ΓSpecIso k).inv a)))) = _
  rw [← Stacks.AlgebraicGeometry.germ_appTop_eq_stalkMap_germ,
    ← Stacks.AlgebraicGeometry.germ_appTop_eq_stalkMap_germ]
  have eq := congrArg Scheme.Hom.appTop hj
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at eq
  have ea := ConcreteCategory.congr_hom eq ((Scheme.ΓSpecIso k).inv a)
  simp only [ConcreteCategory.comp_apply] at ea
  rw [ea, Stacks.Hilbert.Chart.SpecMap_appTop_apply]
  rfl

end HodgeAtoms.Stack
