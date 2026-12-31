module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.curve_line_bundle_euler_degree.zariski_coherent_cohomology.mathlib_sheaf_h_derived_sections.global_sections_corepresented
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.curve_line_bundle_euler_degree.zariski_coherent_cohomology.mathlib_sheaf_h_derived_sections.cohomology_transfer
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.CategoryTheory.Abelian.Injective.Ext
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.curve_line_bundle_euler_degree.zariski_coherent_cohomology.mathlib_sheaf_h_derived_sections
public import HodgeConjecture.Mathlib.Algebra.Homology.HomComplexSingle
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.Order.Int.ConditionallyCompleteOrder

public section

universe w' v u

open CategoryTheory CategoryTheory.Limits Opposite


@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.curve_line_bundle_euler_degree.zariski_coherent_cohomology.mathlib_sheaf_h_derived_sections"]
theorem mathlib_sheaf_h_derived_sections
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{max u v}]
    [HasExt.{w'} (Sheaf J AddCommGrpCat.{max u v})]
    {T : C} (hT : IsTerminal T) :
    ∃ comp : ∀ (F : Sheaf J AddCommGrpCat.{max u v}) (R : InjectiveResolution F) (j : ℕ),
        Sheaf.H F j ≃+
          ↥((((sheafSections J AddCommGrpCat.{max u v}).obj (op T)).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj R.cochainComplex |>.homology (j : ℤ)),
      -- construction: Ext to Hom-complex cohomology, then the transfer along `η`
      (∃ η : preadditiveCoyoneda.obj (op ((constantSheaf J AddCommGrpCat.{max u v}).obj
            (AddCommGrpCat.of (ULift.{max u v} ℤ)))) ≅
          (sheafSections J AddCommGrpCat.{max u v}).obj (op T),
        (∀ (F : Sheaf J AddCommGrpCat.{max u v})
          (φ : (constantSheaf J AddCommGrpCat.{max u v}).obj
            (AddCommGrpCat.of (ULift.{max u v} ℤ)) ⟶ F),
          η.hom.app F φ =
            ConcreteCategory.hom
              ((constantSheafAdj J AddCommGrpCat.{max u v} hT).homEquiv
                (AddCommGrpCat.of (ULift.{max u v} ℤ)) F φ) (ULift.up 1)) ∧
        ∀ (F : Sheaf J AddCommGrpCat.{max u v}) (R : InjectiveResolution F) (j : ℕ),
          comp F R j =
            R.extAddEquivCohomologyClass.trans
              ((CochainComplex.HomComplex.homologyAddEquiv
                ((CochainComplex.singleFunctor _ 0).obj
                  ((constantSheaf J AddCommGrpCat.{max u v}).obj
                    (AddCommGrpCat.of (ULift.{max u v} ℤ)))) R.cochainComplex (j : ℤ)).symm.trans
                ((HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.up ℤ)
                    (j : ℤ)).mapIso
                  ((CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda
                      _ R.cochainComplex) ≪≫
                    (NatIso.mapHomologicalComplex η (ComplexShape.up ℤ)).app
                      R.cochainComplex)).addCommGroupIsoToAddEquiv)) ∧
      -- naturality in `F`, against any morphism of resolutions over `f`
      (∀ (F G : Sheaf J AddCommGrpCat.{max u v}) (f : F ⟶ G)
        (R : InjectiveResolution F) (S : InjectiveResolution G)
        (φ : InjectiveResolution.Hom R S f) (j : ℕ) (x : Sheaf.H F j),
        HomologicalComplex.homologyMap
            ((((sheafSections J AddCommGrpCat.{max u v}).obj (op T)).mapHomologicalComplex
              (ComplexShape.up ℤ)).map φ.hom') (j : ℤ) (comp F R j x) =
          comp G S j (Sheaf.H.map f j x)) ∧
      -- independence of the resolution: the transition is induced by any comparison
      (∀ (F : Sheaf J AddCommGrpCat.{max u v}) (R S : InjectiveResolution F)
        (φ : InjectiveResolution.Hom R S (𝟙 F)) (j : ℕ)
        (y : ↥((((sheafSections J AddCommGrpCat.{max u v}).obj (op T)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj R.cochainComplex |>.homology (j : ℤ))),
        comp F S j ((comp F R j).symm y) =
          HomologicalComplex.homologyMap
            ((((sheafSections J AddCommGrpCat.{max u v}).obj (op T)).mapHomologicalComplex
              (ComplexShape.up ℤ)).map φ.hom') (j : ℤ) y) ∧
      -- an isomorphism of sheaves induces additive equivalences on both sides
      (∀ (F G : Sheaf J AddCommGrpCat.{max u v}) (e : F ≅ G)
        (R : InjectiveResolution F) (S : InjectiveResolution G)
        (φ : InjectiveResolution.Hom R S e.hom) (j : ℕ),
        (∃ ε : Sheaf.H F j ≃+ Sheaf.H G j, ∀ x, ε x = Sheaf.H.map e.hom j x) ∧
        ∃ ε' : ↥((((sheafSections J AddCommGrpCat.{max u v}).obj (op T)).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj R.cochainComplex |>.homology (j : ℤ)) ≃+
            ↥((((sheafSections J AddCommGrpCat.{max u v}).obj (op T)).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj S.cochainComplex |>.homology (j : ℤ)),
          ∀ y, ε' y = HomologicalComplex.homologyMap
            ((((sheafSections J AddCommGrpCat.{max u v}).obj (op T)).mapHomologicalComplex
              (ComplexShape.up ℤ)).map φ.hom') (j : ℤ) y) := by
  classical
  have hH : ∀ (F G : Sheaf J AddCommGrpCat.{max u v}) (ι : F ≅ G) (j : ℕ),
      ∃ ε : Sheaf.H F j ≃+ Sheaf.H G j, ∀ x, ε x = Sheaf.H.map ι.hom j x := by
    intro F G ι j
    have hl : ∀ x : Sheaf.H F j, Sheaf.H.map ι.inv j (Sheaf.H.map ι.hom j x) = x := fun x =>
      (Sheaf.H.map_comp_apply ι.hom ι.inv x).symm.trans
        ((congrArg (fun k => Sheaf.H.map k j x) ι.hom_inv_id).trans (Sheaf.H.map_id_apply x))
    have hr : ∀ x : Sheaf.H G j, Sheaf.H.map ι.hom j (Sheaf.H.map ι.inv j x) = x := fun x =>
      (Sheaf.H.map_comp_apply ι.inv ι.hom x).symm.trans
        ((congrArg (fun k => Sheaf.H.map k j x) ι.inv_hom_id).trans (Sheaf.H.map_id_apply x))
    exact ⟨AddMonoidHom.toAddEquiv (Sheaf.H.map ι.hom j) (Sheaf.H.map ι.inv j)
      (AddMonoidHom.ext hl) (AddMonoidHom.ext hr), fun x => rfl⟩
  have : ((sheafSections J AddCommGrpCat.{max u v}).obj (op T)).Additive :=
    Functor.additive_of_iso (sheafSectionsNatIsoEvaluation (J := J)
      (A := AddCommGrpCat.{max u v}) (X := T)).symm
  obtain ⟨e, he⟩ := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.curve_line_bundle_euler_degree.zariski_coherent_cohomology.mathlib_sheaf_h_derived_sections.global_sections_corepresented.globalSectionsCorepresented J hT
  choose α hαdef hαnat _ _ using fun n : ℕ =>
    cohomology_transfer ((constantSheaf J AddCommGrpCat.{max u v}).obj
      (AddCommGrpCat.of (ULift.{max u v} ℤ)))
      ((sheafSections J AddCommGrpCat.{max u v}).obj (op T)) e n
  have hnat : ∀ (F G : Sheaf J AddCommGrpCat.{max u v}) (f : F ⟶ G)
      (R : InjectiveResolution F) (S : InjectiveResolution G)
      (φ : InjectiveResolution.Hom R S f) (j : ℕ) (x : Sheaf.H F j),
      HomologicalComplex.homologyMap
          ((((sheafSections J AddCommGrpCat.{max u v}).obj (op T)).mapHomologicalComplex
            (ComplexShape.up ℤ)).map φ.hom') (j : ℤ)
          (α j R.cochainComplex (R.extAddEquivCohomologyClass x)) =
        α j S.cochainComplex (S.extAddEquivCohomologyClass (Sheaf.H.map f j x)) := by
    intro F G f R S φ j x
    have h1 := ext_map_resolution_hom J R S φ j x
    have key := hαnat j R.cochainComplex S.cochainComplex φ.hom'
      (R.extEquivCohomologyClass x)
    exact key.symm.trans (congrArg (α j S.cochainComplex) h1.symm)
  refine ⟨fun F R j => R.extAddEquivCohomologyClass.trans (α j R.cochainComplex),
    ⟨e, he, fun F R j => ?_⟩, ?_, ?_, ?_⟩
  · exact congrArg _ (hαdef j R.cochainComplex)
  · intro F G f R S φ j x
    exact hnat F G f R S φ j x
  · intro F R S φ j y
    obtain ⟨x, rfl⟩ := (R.extAddEquivCohomologyClass.trans (α j R.cochainComplex)).surjective y
    have h := hnat F F (𝟙 F) R S φ j x
    rw [Sheaf.H.map_id_apply] at h
    simp only [AddEquiv.symm_apply_apply]
    exact h.symm
  · intro F G ι R S φ j
    refine ⟨hH F G ι j, ?_⟩
    obtain ⟨ε, hε⟩ := hH F G ι j
    refine ⟨(R.extAddEquivCohomologyClass.trans (α j R.cochainComplex)).symm.trans
      (ε.trans (S.extAddEquivCohomologyClass.trans (α j S.cochainComplex))), fun y => ?_⟩
    obtain ⟨x, rfl⟩ := (R.extAddEquivCohomologyClass.trans (α j R.cochainComplex)).surjective y
    rw [AddEquiv.trans_apply, AddEquiv.trans_apply, AddEquiv.symm_apply_apply, hε]
    exact (hnat F G ι.hom R S φ j x).symm
