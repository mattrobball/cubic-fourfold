module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.site_global_sections_homology_iso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.site_global_sections_homology_iso

public section

open CategoryTheory Opposite HomologicalComplex

namespace HodgeAtoms

universe w v u

/-- Generic naturality for the composite identification used in
`siteGlobalSectionsHomologyIso`: for additive functors `F` into integer modules
and `G` into abelian groups, identified after forgetting scalars by `e`, the
composite of the inverse homology comparison for `e` with the
forget-scalars homology comparison is natural in the complex. -/
theorem siteGlobalSectionsHomologyIso_naturality_generic
    {A : Type u} [Category.{v} A] [Limits.HasZeroMorphisms A] [Preadditive A]
    {F : A ⥤ ModuleCat.{w} ℤ} [F.Additive] [F.PreservesZeroMorphisms]
    {G : A ⥤ AddCommGrpCat.{w}} [G.Additive] [G.PreservesZeroMorphisms]
    (e : F ⋙ forget₂ (ModuleCat.{w} ℤ) AddCommGrpCat.{w} ≅ G)
    {K L : CochainComplex A ℕ} (f : K ⟶ L) (n : ℕ) :
    homologyMap ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map f) n ≫
        (((homologyFunctor _ _ n).mapIso
          ((NatIso.mapHomologicalComplex e (ComplexShape.up ℕ)).app L)).symm ≪≫
          ((((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj L).sc n).mapHomologyIso
            (forget₂ (ModuleCat.{w} ℤ) AddCommGrpCat.{w}))).hom =
      (((homologyFunctor _ _ n).mapIso
          ((NatIso.mapHomologicalComplex e (ComplexShape.up ℕ)).app K)).symm ≪≫
          ((((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).sc n).mapHomologyIso
            (forget₂ (ModuleCat.{w} ℤ) AddCommGrpCat.{w}))).hom ≫
        (forget₂ (ModuleCat.{w} ℤ) AddCommGrpCat.{w}).map
          (homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map f) n) := by
  have he : homologyMap (((F ⋙ forget₂ (ModuleCat.{w} ℤ) AddCommGrpCat.{w}).mapHomologicalComplex (ComplexShape.up ℕ)).map f) n ≫
        ((homologyFunctor _ _ n).mapIso
          ((NatIso.mapHomologicalComplex e (ComplexShape.up ℕ)).app L)).hom =
      ((homologyFunctor _ _ n).mapIso
          ((NatIso.mapHomologicalComplex e (ComplexShape.up ℕ)).app K)).hom ≫
        homologyMap ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map f) n := by
    have hnat := (NatIso.mapHomologicalComplex e (ComplexShape.up ℕ)).hom.naturality f
    have h := congrArg (fun m => homologyMap m n) hnat
    rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at h
    exact h
  have heinv : homologyMap ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map f) n ≫
        ((homologyFunctor _ _ n).mapIso
          ((NatIso.mapHomologicalComplex e (ComplexShape.up ℕ)).app L)).inv =
      ((homologyFunctor _ _ n).mapIso
          ((NatIso.mapHomologicalComplex e (ComplexShape.up ℕ)).app K)).inv ≫
        homologyMap (((F ⋙ forget₂ (ModuleCat.{w} ℤ) AddCommGrpCat.{w}).mapHomologicalComplex (ComplexShape.up ℕ)).map f) n := by
    rw [Iso.comp_inv_eq, Category.assoc, he, ← Category.assoc, Iso.inv_hom_id,
      Category.id_comp]
  have hsc : homologyMap (((F ⋙ forget₂ (ModuleCat.{w} ℤ) AddCommGrpCat.{w}).mapHomologicalComplex (ComplexShape.up ℕ)).map f) n ≫
        ((((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj L).sc n).mapHomologyIso
          (forget₂ (ModuleCat.{w} ℤ) AddCommGrpCat.{w})).hom =
      ((((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).sc n).mapHomologyIso
          (forget₂ (ModuleCat.{w} ℤ) AddCommGrpCat.{w})).hom ≫
        (forget₂ (ModuleCat.{w} ℤ) AddCommGrpCat.{w}).map
          (homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map f) n) :=
    ShortComplex.mapHomologyIso_hom_naturality
      ((shortComplexFunctor (ModuleCat.{w} ℤ) (ComplexShape.up ℕ) n).map
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map f))
      (forget₂ (ModuleCat.{w} ℤ) AddCommGrpCat.{w})
  simp only [Iso.trans_hom, Iso.symm_hom]
  rw [← Category.assoc, heinv, Category.assoc, hsc, ← Category.assoc]

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

variable [HasWeakSheafify J AddCommGrpCat.{max u v w}]
  [HasGlobalSectionsFunctor J AddCommGrpCat.{max u v w}]

/-- The global-sections homology comparisons are the components of a natural
isomorphism in the sheaf complex. -/
theorem siteGlobalSectionsHomologyIso_naturality (n : ℕ) :
    let F := (linearCoyoneda ℤ (Sheaf J AddCommGrpCat.{max u v w})).obj
      (op ((constantSheaf J AddCommGrpCat.{max u v w}).obj
        (AddCommGrpCat.of (ULift.{max u v w} ℤ))))
    let U := forget₂ (ModuleCat.{max u v w} ℤ) AddCommGrpCat.{max u v w}
    let c := ComplexShape.up ℕ
    let H := (Sheaf.Γ J AddCommGrpCat.{max u v w}).mapHomologicalComplex c ⋙
      homologyFunctor _ c n
    let D := F.mapHomologicalComplex c ⋙ homologyFunctor _ c n ⋙ U
    ∃ e : H ≅ D, ∀ K, e.app K = siteGlobalSectionsHomologyIso K n := by
  intro F U c H D
  unfold siteGlobalSectionsHomologyIso
  extract_lets
  exact ⟨_, fun _ => rfl⟩

end HodgeAtoms
