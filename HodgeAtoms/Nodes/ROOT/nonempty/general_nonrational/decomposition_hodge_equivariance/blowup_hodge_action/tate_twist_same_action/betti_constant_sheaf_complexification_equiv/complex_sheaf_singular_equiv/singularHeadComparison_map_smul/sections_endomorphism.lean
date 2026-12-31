module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.Cohomology.SupportHypercohomology
import Other.AlgebraicGeometry.Cohomology.HypercohomologyNaturality
import TauCeti.Algebra.Homology.DerivedCategory.KInjective
import StacksFrontier.Algebra.Homology.DerivedCategory.KInjectiveHomotopy

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint

namespace HodgeAtoms.TwistInvariance

/-- The chosen flasque global-sections comparison is natural for maps between bounded-below,
termwise flasque complexes of analytic abelian sheaves. -/
@[blueprint "singular_head_sections_endomorphism"]
theorem complexSingularHypercohomology_globalSections_endomorphism
    (X : Over (Spec (CommRingCat.of ℂ)))
    (K L : CochainComplex (AnalyticAdditiveSheaf X) ℤ) (N M : ℤ)
    [K.IsStrictlyGE N] [L.IsStrictlyGE M]
    (hK : ∀ j, (K.X j).IsFlasque) (hL : ∀ j, (L.X j).IsFlasque)
    (f : K ⟶ L) (n : ℤ) (x : Hypercohomology X K n) :
    let T := TopCat.of (ComplexPoint X)
    let G := TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor T
    letI : G.Additive :=
      (fun (Y : TopCat.{0}) => (inferInstance :
        (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y).Additive)) T
    hypercohomologyAddEquivGlobalSections X L M hL n (hypercohomologyMap X f n x) =
      HomologicalComplex.homologyMap ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map f) n
        (hypercohomologyAddEquivGlobalSections X K N hK n x) := by
  intro T G
  let : G.Additive :=
    (fun (Y : TopCat.{0}) => (inferInstance :
      (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y).Additive)) T
  let F := G.mapHomologicalComplex (ComplexShape.up ℤ)
  -- Composing with the map to the resolution cancels the final inverse in the comparison.
  have compare (A I : CochainComplex (AnalyticAdditiveSheaf X) ℤ)
      [I.IsKInjective] (i : A ⟶ I) [QuasiIso i] [QuasiIso (F.map i)]
      (y : Hypercohomology X A n) :
      HomologicalComplex.homologyMap (F.map i) n
        (hypercohomologyAddEquivGlobalSectionsOfResolution X A I i n y) =
      hypercohomologyAddEquivGlobalSectionsKInjective X I n (hypercohomologyMap X i n y) := by
    rw [hypercohomologyAddEquivGlobalSectionsOfResolution.eq_def,
      hypercohomologyAddEquivGlobalSectionsKInjective.eq_def,
      TopCat.Sheaf.derivedHomAddEquivGlobalSectionsKInjective.eq_def]
    simp only [AddEquiv.trans_apply]
    rw [hypercohomologyAddEquivDerived_naturality]
    simp only [isoHomCongrAddEquiv_apply, Iso.refl_inv, Category.id_comp,
      Functor.mapIso_hom, asIso_hom]
    exact IsIso.inv_hom_id_apply (HomologicalComplex.homologyMap (F.map i) n) _
  suffices transfer : ∀ (I J : CochainComplex (AnalyticAdditiveSheaf X) ℤ)
      [I.IsKInjective] [J.IsKInjective] (i : K ⟶ I) (j : L ⟶ J)
      [QuasiIso i] [QuasiIso j] [QuasiIso (F.map i)] [QuasiIso (F.map j)],
      hypercohomologyAddEquivGlobalSectionsOfResolution X L J j n (hypercohomologyMap X f n x) =
      HomologicalComplex.homologyMap (F.map f) n
        (hypercohomologyAddEquivGlobalSectionsOfResolution X K I i n x) by
    simp only [hypercohomologyAddEquivGlobalSections.eq_def]
    refine @transfer _ _ ?_ ?_ _ _ ?_ ?_ ?_ ?_
  intro I J hI hJ i j hi hj hi' hj'
  let := HasDerivedCategory.standard (AnalyticAdditiveSheaf X)
  -- The derived lift commutes up to homotopy, which survives application of global sections.
  obtain ⟨g, hg⟩ := CochainComplex.IsKInjective.Q_map_surjective I J
    (inv (DerivedCategory.Q.map i) ≫ DerivedCategory.Q.map (f ≫ j))
  have comm : DerivedCategory.Q.map (i ≫ g) = DerivedCategory.Q.map (f ≫ j) := by
    rw [Functor.map_comp, hg, IsIso.hom_inv_id_assoc]
  have hh : hypercohomologyMap X j n (hypercohomologyMap X f n x) =
      hypercohomologyMap X g n (hypercohomologyMap X i n x) := by
    rw [← hypercohomologyMap_comp_apply, ← hypercohomologyMap_comp_apply]
    apply (hypercohomologyAddEquivDerived X J n).injective
    rw [hypercohomologyAddEquivDerived_naturality, hypercohomologyAddEquivDerived_naturality, comm]
  have hs : HomologicalComplex.homologyMap (F.map (i ≫ g)) n =
      HomologicalComplex.homologyMap (F.map (f ≫ j)) n :=
    (G.mapHomotopy (Stacks.CochainComplex.homotopyOfQMapEq comm)).homologyMap_eq n
  rw [F.map_comp, F.map_comp, HomologicalComplex.homologyMap_comp,
    HomologicalComplex.homologyMap_comp] at hs
  have cj := compare L J j (hypercohomologyMap X f n x)
  have ci := compare K I i x
  apply (asIso (HomologicalComplex.homologyMap (F.map j) n)).addCommGroupIsoToAddEquiv.injective
  change HomologicalComplex.homologyMap (F.map j) n _ = HomologicalComplex.homologyMap (F.map j) n _
  rw [cj, hh, hypercohomologyAddEquivGlobalSectionsKInjective_naturality, ← ci]
  exact ConcreteCategory.congr_hom hs _

end HodgeAtoms.TwistInvariance

end
