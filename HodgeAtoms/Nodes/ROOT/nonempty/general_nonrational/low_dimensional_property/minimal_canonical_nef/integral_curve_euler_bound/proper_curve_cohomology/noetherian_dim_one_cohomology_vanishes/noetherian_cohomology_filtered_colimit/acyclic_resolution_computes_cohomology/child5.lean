module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Abelian.RightDerived
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.noetherian_cohomology_filtered_colimit.acyclic_resolution_computes_cohomology.child2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.noetherian_cohomology_filtered_colimit.acyclic_resolution_computes_cohomology.child4

@[expose] public section

open CategoryTheory TopCat TopologicalSpace

universe u

/-- For acyclic resolutions `0 → F → L⁰ → L¹ → ⋯` of abelian sheaves (augmentation `ι` a
monomorphism with `F → L⁰ → L¹` exact, `L` exact in every degree `n + 1`, and every `Lʲ` with
vanishing positive-degree Ext cohomology), the positive-degree Ext cohomology of `F` is
isomorphic to the homology of the global-sections complex of `L`, naturally in compatible
morphisms of resolutions. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.noetherian_cohomology_filtered_colimit.acyclic_resolution_computes_cohomology.child5"]
theorem acyclic_resolution_positive_comparison_natural (X : TopCat.{u}) :
    ∃ c : ∀ (F : Sheaf AddCommGrpCat.{u} X) (L : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℕ)
        (ι : F ⟶ L.X 0) [Mono ι] (hι : ι ≫ L.d 0 1 = 0)
        (_ : (ShortComplex.mk ι (L.d 0 1) hι).Exact) (_ : ∀ j, L.ExactAt (j + 1))
        (_ : ∀ j k, Subsingleton (CategoryTheory.Sheaf.H.{u} (L.X j) (k + 1))) (n : ℕ),
        CategoryTheory.Sheaf.H.{u} F (n + 1) ≃+
          (((Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}).mapHomologicalComplex
            (ComplexShape.up ℕ)).obj L).homology (n + 1),
      ∀ (F : Sheaf AddCommGrpCat.{u} X) (L : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℕ)
        (ι : F ⟶ L.X 0) [Mono ι] (hι : ι ≫ L.d 0 1 = 0)
        (hex : (ShortComplex.mk ι (L.d 0 1) hι).Exact) (hL : ∀ j, L.ExactAt (j + 1))
        (hLa : ∀ j k, Subsingleton (CategoryTheory.Sheaf.H.{u} (L.X j) (k + 1)))
        (F' : Sheaf AddCommGrpCat.{u} X) (L' : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℕ)
        (ι' : F' ⟶ L'.X 0) [Mono ι'] (hι' : ι' ≫ L'.d 0 1 = 0)
        (hex' : (ShortComplex.mk ι' (L'.d 0 1) hι').Exact) (hL' : ∀ j, L'.ExactAt (j + 1))
        (hLa' : ∀ j k, Subsingleton (CategoryTheory.Sheaf.H.{u} (L'.X j) (k + 1)))
        (f : F ⟶ F') (g : L ⟶ L') (_ : ι ≫ g.f 0 = f ≫ ι')
        (n : ℕ) (x : CategoryTheory.Sheaf.H.{u} F (n + 1)),
        (HomologicalComplex.homologyMap
          (((Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}).mapHomologicalComplex
            (ComplexShape.up ℕ)).map g) (n + 1)).hom (c F L ι hι hex hL hLa n x) =
          c F' L' ι' hι' hex' hL' hLa' n (CategoryTheory.Sheaf.H.map f (n + 1) x) := by
  obtain ⟨d, hd⟩ := acyclic_resolution_dimension_shifting X
  obtain ⟨κ, hκ⟩ := acyclic_resolution_positive_homology X
  refine ⟨fun F L ι _ hι hex hL hLa n =>
    (d F L ι hι hex hL hLa n).trans (κ L hL hLa n).symm.addCommGroupIsoToAddEquiv, ?_⟩
  intro F L ι hm hι hex hL hLa F' L' ι' hm' hι' hex' hL' hLa' f g h n x
  classical
  let : HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u} := inferInstance
  let : Abelian (Sheaf AddCommGrpCat.{u} X) := inferInstance
  let : HasExt.{u} (Sheaf AddCommGrpCat.{u} X) := inferInstance
  let : ∀ (F : Sheaf AddCommGrpCat.{u} X) (p : ℕ), AddCommGroup (CategoryTheory.Sheaf.H.{u} F p) :=
    fun _ _ => Abelian.Ext.instAddCommGroup
  let H0 : Sheaf AddCommGrpCat.{u} X ⥤ AddCommGrpCat.{u} :=
    CategoryTheory.Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}
  let k (L : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℕ) (hL : ∀ j, L.ExactAt (j + 1))
      (hLa : ∀ j k, Subsingleton (CategoryTheory.Sheaf.H.{u} (L.X j) (k + 1))) :=
    (κ L hL hLa n).addCommGroupIsoToAddEquiv
  apply (k L' hL' hLa').injective
  change k L' hL' hLa'
      ((HomologicalComplex.homologyMap
        ((H0.mapHomologicalComplex (ComplexShape.up ℕ)).map g) (n + 1)).hom
          ((k L hL hLa).symm (d F L ι hι hex hL hLa n x))) =
    k L' hL' hLa' ((k L' hL' hLa').symm (d F' L' ι' hι' hex' hL' hLa' n (CategoryTheory.Sheaf.H.map f (n + 1) x)))
  rw [AddEquiv.apply_symm_apply]
  refine Eq.trans ?_ (hd F L ι hι hex hL hLa F' L' ι' hι' hex' hL' hLa' f g h n x).symm
  have hk := ConcreteCategory.congr_hom (hκ L hL hLa L' hL' hLa' g n)
    ((k L hL hLa).symm (d F L ι hι hex hL hLa n x))
  change k L' hL' hLa'
      ((HomologicalComplex.homologyMap
        ((H0.mapHomologicalComplex (ComplexShape.up ℕ)).map g) (n + 1)).hom
          ((k L hL hLa).symm (d F L ι hι hex hL hLa n x))) =
    CategoryTheory.Sheaf.H.map (HomologicalComplex.cyclesMap g n) 1
      (k L hL hLa ((k L hL hLa).symm (d F L ι hι hex hL hLa n x))) at hk
  simpa only [AddEquiv.apply_symm_apply] using hk
