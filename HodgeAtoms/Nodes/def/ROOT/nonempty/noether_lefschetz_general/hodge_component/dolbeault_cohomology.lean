module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.smooth_form_acyclicity
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.local_dolbeault_exactness
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_top_sections_comparison
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.sheaf_cohomology_derived_sections
public import TauCeti.Algebra.Homology.Ext.AcyclicResolution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.curve_line_bundle_euler_degree.zariski_coherent_cohomology.mathlib_sheaf_h_derived_sections.global_sections_corepresented
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import TauCeti.Topology.Sheaves.Cohomology.Instances
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Complex
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Oka.Topology.Sheaves.Cohomology.Basic

/-!
# The Dolbeault comparison

The holomorphic-form Dolbeault resolution compares the sheaf cohomology of
holomorphic forms with the cohomology of Tau Ceti's smooth Dolbeault complex.
-/

public section

open CategoryTheory TopologicalSpace Opposite Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.curve_line_bundle_euler_degree.zariski_coherent_cohomology.mathlib_sheaf_h_derived_sections.global_sections_corepresented (globalSectionsCorepresented)
open scoped Manifold ContDiff

set_option maxHeartbeats 1500000 in
/-- The Dolbeault theorem: the `q`-th sheaf cohomology of `Y` with coefficients in the sheaf `Ω^p_Y`
of holomorphic `p`-forms is isomorphic to the `q`-th cohomology of the Dolbeault complex of smooth
forms of type `(p,r)` with differential `∂̄`.

The left-hand side is the value at `Ω^p_Y` of the `q`-th right derived functor of the global
sections functor on sheaves of abelian groups on `Y`; the right-hand side is the underlying
abelian group of the complex vector space of the `q`-th cohomology of the Dolbeault complex. -/
@[blueprint "HodgeAtoms.dolbeaultCohomology_canonicalIsomorphism"]
noncomputable def HodgeAtoms.dolbeaultCohomology_canonicalIsomorphism
    (n p q : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace (Fin n → ℂ) Y] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y]
    [instΓ : (Sheaf.Γ (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat.{0}).Additive] :
    ((Sheaf.Γ (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat.{0}).rightDerived q).obj
        ((SheafOfModules.toSheaf _).obj (HodgeAtoms.holomorphicFormSheaf n p Y))
      ≃+ (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0}).obj
        ((TauCeti.dolbeaultComplex (Fin n → ℂ) Y ℂ p).homology q) := by
  let J := Opens.grothendieckTopology (TopCat.of Y)
  let eval := (sheafSections J AddCommGrpCat.{0}).obj (op (⊤ : Opens Y))
  let F := (SheafOfModules.toSheaf _).obj (HodgeAtoms.holomorphicFormSheaf n p Y)
  let forgetScalars := forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0}
  letI : (sheafCompose J forgetScalars).PreservesZeroMorphisms := ⟨fun _ _ => by ext; rfl⟩
  let L := ((sheafCompose J forgetScalars).mapHomologicalComplex (ComplexShape.up ℕ)).obj
    (HodgeAtoms.dolbeaultSheafComplex (E := Fin n → ℂ) Y p)
  let exactness := HodgeAtoms.localDolbeaultExactness n p Y
  let e : F ⟶ L.X 0 := exactness.choose
  have he := exactness.choose_spec
  letI : Mono e := he.2.1
  let h := he.2.2.1.choose
  let P := (constantSheaf J AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ULift.{0} ℤ))
  let eSections := (globalSectionsCorepresented J
    (T := (⊤ : Opens Y)) isTerminalTop).choose
  letI : eval.Additive := Functor.additive_of_iso eSections
  let corep : (eval ⋙ forget AddCommGrpCat).CorepresentableBy P :=
    (Functor.CorepresentableBy.coyoneda (op P)).ofIso
      (Functor.isoWhiskerRight eSections (forget AddCommGrpCat))
  have hex0 : (ShortComplex.mk e (L.d 0 1) h).Exact := he.2.2.1.choose_spec
  have hex : ∀ j, L.ExactAt (j + 1) := he.2.2.2.2.2.1
  let eResolution := CochainComplex.extAddEquivHomologyOfResolution
    (K := L) (P := P) e h hex0 hex
    (fun j k => HodgeAtoms.dolbeaultSheafComplex_smoothFormAcyclicity Y p j (k + 1)
      (Nat.succ_le_succ (Nat.zero_le k)))
    eval corep q
  let eDerived := ((sheaf_cohomology_derived_sections (TopCat.of Y)).choose q).app F
  let eExt : (Sheaf.functorH J q).obj F ≃+ Sheaf.H.{0} F q := by
    have hF := Sheaf.functorH_obj_coe J q F
    cases hF
    exact AddEquiv.refl _
  let eForms := (HodgeAtoms.dolbeaultTopSectionsComparison (E := Fin n → ℂ) Y p).choose
  let K := TauCeti.dolbeaultComplex (Fin n → ℂ) Y ℂ p
  let eForget : ((forgetScalars.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).homology q ≅
      forgetScalars.obj (K.homology q) := (K.sc q).mapHomologyIso forgetScalars
  exact eDerived.symm.addCommGroupIsoToAddEquiv.trans (eExt.trans
    (eResolution.trans
      ((HomologicalComplex.homologyMapIso eForms q ≪≫ eForget).addCommGroupIsoToAddEquiv)))
