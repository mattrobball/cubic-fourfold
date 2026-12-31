module

public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.sheaf_cohomology_derived_sections.comparison_components
import all HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.sheaf_cohomology_derived_sections.comparison_components

public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace HodgeAtoms

/-- The comparison components are, for every degree and sheaf, the chosen comparison from the
sheaf-cohomology witness followed by the bridge from sections homology to global-sections
homology and the inverse of the injective-resolution identification with the right-derived
functor. The witness comparison and its natural isomorphism are characterized by the evaluation
and transport properties from that witness. -/
theorem sheafCohomologyComparisonComponents_eq (X : TopCat.{u})
    [instΓ : (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}).Additive] :
    ∃ comp : ∀ (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
        (R : InjectiveResolution F) (j : ℕ),
        Sheaf.H F j ≃+
          ↥((((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
            (op (⊤ : Opens X))).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj R.cochainComplex |>.homology (j : ℤ)),
      (∃ η : preadditiveCoyoneda.obj (op ((constantSheaf (Opens.grothendieckTopology X)
            AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ)))) ≅
          (sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (op (⊤ : Opens X)),
        (∀ (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
          (φ : (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
            (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶ F),
          η.hom.app F φ =
            ConcreteCategory.hom
              ((constantSheafAdj (Opens.grothendieckTopology X) AddCommGrpCat.{u}
                Limits.isTerminalTop).homEquiv
                (AddCommGrpCat.of (ULift.{u} ℤ)) F φ) (ULift.up 1)) ∧
        ∀ (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
          (R : InjectiveResolution F) (j : ℕ),
          comp F R j =
            R.extAddEquivCohomologyClass.trans
              ((CochainComplex.HomComplex.homologyAddEquiv
                ((CochainComplex.singleFunctor _ 0).obj
                  ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
                    (AddCommGrpCat.of (ULift.{u} ℤ)))) R.cochainComplex (j : ℤ)).symm.trans
                ((HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.up ℤ)
                    (j : ℤ)).mapIso
                  ((CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda
                      ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
                        (AddCommGrpCat.of (ULift.{u} ℤ))) R.cochainComplex) ≪≫
                    (NatIso.mapHomologicalComplex η (ComplexShape.up ℤ)).app
                      R.cochainComplex)).addCommGroupIsoToAddEquiv)) ∧
      ∀ (q : ℕ) (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}),
        sheafCohomologyComparisonComponents X q F =
          (comp F (injectiveResolution F) q).toAddCommGrpIso ≪≫
            ((HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.up ℤ) (q : ℤ)).mapIso
                (((NatIso.mapHomologicalComplex
                    (Sheaf.ΓNatIsoSheafSections (Opens.grothendieckTopology X)
                      AddCommGrpCat.{u} Limits.isTerminalTop)
                    (ComplexShape.up ℤ)).app
                  (injectiveResolution F).cochainComplex).symm) ≪≫
              (HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.up ℤ) (q : ℤ)).mapIso
                (HomologicalComplex.mapExtendCanonicalIso
                  (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u})
                  (injectiveResolution F).cocomplex ComplexShape.embeddingUpNat) ≪≫
              (((Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}).mapHomologicalComplex
                  (ComplexShape.up ℕ)).obj
                  (injectiveResolution F).cocomplex).extendHomologyIso
                ComplexShape.embeddingUpNat rfl) ≪≫
            ((injectiveResolution F).isoRightDerivedObj
              (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}) q).symm := by
  refine ⟨_, (Classical.choose_spec (mathlib_sheaf_h_derived_sections
    (J := Opens.grothendieckTopology X) (hT := Limits.isTerminalTop))).1, ?_⟩
  intro q F
  rfl

end HodgeAtoms
