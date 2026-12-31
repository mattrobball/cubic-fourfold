module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Abelian.Injective.Extend
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
public import HodgeConjecture.Mathlib.Algebra.Homology.MapExtend
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.curve_line_bundle_euler_degree.zariski_coherent_cohomology.mathlib_sheaf_h_derived_sections_public.mathlib_sheaf_h_derived_sections
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Algebra.Category.Grp.AB

@[expose] public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace HodgeAtoms

/-- The objectwise comparison between Ext-defined sheaf cohomology and the right-derived
global-sections functors, built using an injective resolution. -/
@[blueprint "sheaf_cohomology_derived_sections.comparison_components"]
noncomputable def sheafCohomologyComparisonComponents (X : TopCat.{u})
    [instΓ : (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}).Additive] :
    ∀ (q : ℕ) (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}),
      (Sheaf.functorH (Opens.grothendieckTopology X) q).obj F ≅
        ((Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}).rightDerived q).obj F := by
  classical
  let J := Opens.grothendieckTopology X
  let Γf := Sheaf.Γ J AddCommGrpCat.{u}
  letI : HasSheafify J AddCommGrpCat.{u} := inferInstance
  letI : Abelian (Sheaf J AddCommGrpCat.{u}) := inferInstance
  letI : HasExt.{u} (Sheaf J AddCommGrpCat.{u}) := inferInstance
  letI : Γf.Additive := instΓ
  letI : HasInjectiveResolutions (Sheaf J AddCommGrpCat.{u}) := inferInstance
  let Sh := Sheaf J AddCommGrpCat.{u}
  let hT : IsTerminal (⊤ : Opens X) := isTerminalTop
  let sections := (sheafSections J AddCommGrpCat.{u}).obj (op (⊤ : Opens X))
  let comp := Classical.choose (mathlib_sheaf_h_derived_sections (J := J) (hT := hT))
  let aug (F : Sh) : InjectiveResolution F := injectiveResolution F
  let bridge (q : ℕ) (F : Sh) :
      (((sections.mapHomologicalComplex (ComplexShape.up ℤ)).obj (aug F).cochainComplex).homology
          (q : ℤ)) ≅
        ((Γf.mapHomologicalComplex (ComplexShape.up ℕ)).obj (aug F).cocomplex).homology q := by
    let eEmb := ComplexShape.embeddingUpNat
    let L := (aug F).cocomplex
    let γNat : Γf ≅ sections := Sheaf.ΓNatIsoSheafSections J AddCommGrpCat.{u} hT
    exact (HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.up ℤ) (q : ℤ)).mapIso
        (((NatIso.mapHomologicalComplex γNat (ComplexShape.up ℤ)).app (L.extend eEmb)).symm) ≪≫
      (HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.up ℤ) (q : ℤ)).mapIso
        (HomologicalComplex.mapExtendCanonicalIso Γf L eEmb) ≪≫
      ((Γf.mapHomologicalComplex (ComplexShape.up ℕ)).obj L).extendHomologyIso eEmb rfl
  exact fun q F =>
    (comp F (aug F) q).toAddCommGrpIso ≪≫ bridge q F ≪≫
      ((aug F).isoRightDerivedObj Γf q).symm

end HodgeAtoms
