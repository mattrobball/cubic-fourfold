module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cech_to_sheaf_cohomology_comparison.child2
import all HodgeAtoms.Nodes.«def».cech_to_sheaf_cohomology_comparison.child2

public section

open CategoryTheory TopologicalSpace Limits HomologicalComplex

namespace HodgeAtoms

/-- The forward map of `cechToSheafCohomologyComparison_globalSections_homology_iso` sends
the class of a natural-number-indexed global-sections cycle `y` in degree `n` to the class
of any integer-indexed cycle `c` whose underlying element is the image of that of `y` under
global sections of the inverse term identification `R.cochainComplexXIso n n rfl`. -/
theorem cechToSheafCohomologyComparison_globalSections_homology_iso_hom_homologyπ
    (X : TopCat.{0})
    {F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}}
    (R : CategoryTheory.InjectiveResolution F) (n : ℕ)
    (y : ((((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj R.cocomplex).cycles n : Type))
    (c : ((TopCat.Sheaf.globalSectionsComplexInt X R.cochainComplex).cycles (n : ℤ) : Type))
    (hc : ConcreteCategory.hom
        ((TopCat.Sheaf.globalSectionsComplexInt X R.cochainComplex).iCycles (n : ℤ)) c =
      ConcreteCategory.hom
        ((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X).map
          (R.cochainComplexXIso (n : ℤ) n rfl).inv)
        (ConcreteCategory.hom
          ((((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X).mapHomologicalComplex
            (ComplexShape.up ℕ)).obj R.cocomplex).iCycles n) y)) :
    ConcreteCategory.hom (cechToSheafCohomologyComparison_globalSections_homology_iso X R n).hom
        (ConcreteCategory.hom
          ((((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X).mapHomologicalComplex
            (ComplexShape.up ℕ)).obj R.cocomplex).homologyπ n) y) =
      ConcreteCategory.hom
        ((TopCat.Sheaf.globalSectionsComplexInt X R.cochainComplex).homologyπ (n : ℤ)) c := by
  let Γ := TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
  let K_ℕ := (Γ.mapHomologicalComplex (ComplexShape.up ℕ)).obj R.cocomplex
  let K_ℤ := TopCat.Sheaf.globalSectionsComplexInt X R.cochainComplex
  let e : K_ℕ.extend ComplexShape.embeddingUpNat ⟶ K_ℤ :=
    (HomologicalComplex.mapExtendCanonicalIso Γ R.cocomplex ComplexShape.embeddingUpNat).inv
  let c' : (K_ℤ.cycles (n : ℤ) : Type) :=
    ConcreteCategory.hom (HomologicalComplex.cyclesMap e (n : ℤ))
      (ConcreteCategory.hom
        (K_ℕ.extendCyclesIso ComplexShape.embeddingUpNat (j := n) (j' := (n : ℤ)) rfl).inv y)
  have hcc : c' = c := by
    apply (AddCommGrpCat.mono_iff_injective (K_ℤ.iCycles (n : ℤ))).1 inferInstance
    rw [hc]
    simp only [c']
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      HomologicalComplex.cyclesMap_i, ← Category.assoc,
      HomologicalComplex.extendCyclesIso_inv_iCycles, Category.assoc, ConcreteCategory.comp_apply]
    have h := HomologicalComplex.mapExtendCanonicalIso_hom_f Γ R.cocomplex
      ComplexShape.embeddingUpNat (i := n) (j := (n : ℤ)) rfl
    have h3 : (((Γ.mapHomologicalComplex (ComplexShape.up ℕ)).obj R.cocomplex).extendXIso
        ComplexShape.embeddingUpNat (i := n) (i' := (n : ℤ)) rfl).inv =
        Γ.map (R.cocomplex.extendXIso ComplexShape.embeddingUpNat (i := n) (i' := (n : ℤ)) rfl).inv ≫
          (HomologicalComplex.mapExtendCanonicalIso Γ R.cocomplex
            ComplexShape.embeddingUpNat).hom.f (n : ℤ) := by
      rw [h, ← Category.assoc, ← Γ.map_comp, Iso.inv_hom_id, Γ.map_id, Category.id_comp]
    have hinv : (HomologicalComplex.mapExtendCanonicalIso Γ R.cocomplex
          ComplexShape.embeddingUpNat).hom.f (n : ℤ) ≫
        (HomologicalComplex.mapExtendCanonicalIso Γ R.cocomplex
          ComplexShape.embeddingUpNat).inv.f (n : ℤ) = 𝟙 _ := by
      rw [← HomologicalComplex.comp_f, Iso.hom_inv_id, HomologicalComplex.id_f]
    simp only [K_ℕ, e]
    rw [h3, Category.assoc]
    erw [hinv, Category.comp_id]
    rfl
  rw [← hcc]
  simp only [c']
  change ConcreteCategory.hom
      ((K_ℕ.extendHomologyIso ComplexShape.embeddingUpNat (j := n) (j' := (n : ℤ)) rfl).inv ≫
        HomologicalComplex.homologyMap e (n : ℤ))
      (ConcreteCategory.hom (K_ℕ.homologyπ n) y) = _
  rw [← ConcreteCategory.comp_apply, ← Category.assoc,
    HomologicalComplex.homologyπ_extendHomologyIso_inv, Category.assoc,
    HomologicalComplex.homologyπ_naturality, ← Category.assoc, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply]

end HodgeAtoms
