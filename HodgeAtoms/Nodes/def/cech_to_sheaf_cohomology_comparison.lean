module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cech_to_sheaf_cohomology_comparison.restriction_augmentation_quasi_isomorphism
public import HodgeAtoms.Nodes.«def».cech_to_sheaf_cohomology_comparison.child1
public import HodgeAtoms.Nodes.«def».cech_to_sheaf_cohomology_comparison.child2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.curve_line_bundle_euler_degree.zariski_coherent_cohomology.mathlib_sheaf_h_derived_sections_public.mathlib_sheaf_h_derived_sections
public import HodgeAtoms.Nodes.«def».cech_resolution_augmentation_public.cechResolutionAugmentation

@[expose] public section

noncomputable section

open CategoryTheory TopologicalSpace Limits HomologicalComplex

namespace HodgeAtoms

/-- For a topological space $X$, an open cover $\mathcal{U} = \{U_\alpha\}_{\alpha \in A}$ of $X$,
an abelian sheaf $\mathcal{F}$ on $X$, and any $n \ge 0$, define the canonical comparison
homomorphism
$$\operatorname{cechToSheafCohomologyComparison}(X,\mathcal{U},\mathcal{F},n) : \check{H}^n(\mathcal{U},\mathcal{F}) \longrightarrow H^n(X,\mathcal{F})$$
as the composite
$$\kappa_n^{-1} \circ (H^n(a))^{-1} \circ H^n(b),$$
obtained by choosing an injective resolution $\mathcal{F} \to I^\bullet$, taking the induced maps
$b : \check{C}^\bullet(\mathcal{U},\mathcal{F}) \to \operatorname{Tot}^{\oplus}(\check{C}^\bullet(\mathcal{U},I^\bullet))$
and $a : \Gamma(X,I^\bullet) \to \operatorname{Tot}^{\oplus}(\check{C}^\bullet(\mathcal{U},I^\bullet))$
from the two augmentations of the Čech-resolution bicomplex, inverting $H^n(a)$ using the
restriction-augmentation quasi-isomorphism, and composing with the inverse of the canonical
injective-resolution identification $\kappa_n : H^n(X,\mathcal{F}) \xrightarrow{\sim} H^n(\Gamma(X,I^\bullet))$.
This composite is independent of the choice of injective resolution $I^\bullet$, so the resolution
is not additional data of the comparison map.
Universe specialization: `X`, `A`, and the values of `F` are in universe 0, as in
`cechResolutionAugmentation` and the child constructions on which this definition is built; no
statement for larger universes is made here. The library candidate
`TopCat.Sheaf.cechHomologyToH` is universe-general in the cover index but gives only degree 1
(and uses Oka's own Čech complex and sheaf cohomology), so it does not provide this
arbitrary-degree comparison. -/
@[blueprint "def.cech_to_sheaf_cohomology_comparison"]
noncomputable def cechToSheafCohomologyComparison
    (X : TopCat.{0}) (A : Type) (U : A → TopologicalSpace.Opens X)
    (hU : TopologicalSpace.IsOpenCover U)
    (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) (n : ℕ) :
    (((CategoryTheory.cechComplexFunctor
        (C := TopologicalSpace.Opens X) (A := AddCommGrpCat.{0}) U).obj
        ((CategoryTheory.sheafToPresheaf
          (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj F)).homology n : Type) →+
      CategoryTheory.Sheaf.H F n :=
  (fun R : CategoryTheory.InjectiveResolution F =>
    let C_ℕ :=
      CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} ⋙
        CategoryTheory.cechComplexFunctor (C := TopologicalSpace.Opens X)
          (A := AddCommGrpCat.{0}) U
    let Hb :=
      ((C_ℕ.obj F).extendHomologyIso ComplexShape.embeddingUpNat (j := n) (j' := (n : ℤ)) rfl).inv ≫
        HomologicalComplex.homologyMap (cechResolutionAugmentation A U F R) (n : ℤ) ≫
        (cechToSheafCohomologyComparison_total_homology_iso X A U R n).hom
    letI : CategoryTheory.IsIso
        (HomologicalComplex.homologyMap (restrictionAugmentation X A U R.cocomplex) n) :=
      restrictionAugmentationQuasiIsomorphism X A U hU F R n
    let Ha_inv :=
      (asIso (HomologicalComplex.homologyMap (restrictionAugmentation X A U R.cocomplex) n)).inv
    let h_comp :=
      Hb ≫ Ha_inv ≫ (cechToSheafCohomologyComparison_globalSections_homology_iso X R n).hom
    ((Classical.choose
      (mathlib_sheaf_h_derived_sections
        (Opens.grothendieckTopology X) CategoryTheory.Limits.isTerminalTop) F R n).symm.toAddMonoidHom).comp
      h_comp.hom)
    (CategoryTheory.injectiveResolution F)

end HodgeAtoms

end
