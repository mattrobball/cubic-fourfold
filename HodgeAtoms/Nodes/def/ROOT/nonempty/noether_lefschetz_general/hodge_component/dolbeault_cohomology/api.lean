module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology
import all HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.smooth_form_acyclicity
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.sheaf_cohomology_derived_sections
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_top_sections_comparison

public section

open CategoryTheory TopologicalSpace Opposite Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.curve_line_bundle_euler_degree.zariski_coherent_cohomology.mathlib_sheaf_h_derived_sections.global_sections_corepresented (globalSectionsCorepresented)
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The canonical Dolbeault isomorphism, read through the inverse of its last leg:
composing `dolbeaultCohomology_canonicalIsomorphism` with the inverse of the
terminal-sections comparison followed by the homology-forgetting isomorphism leaves
the acyclic-resolution equivalence applied after the derived-functor and Ext
identifications. -/
theorem dolbeaultCohomology_canonicalIsomorphism_apply
    (n p q : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace (Fin n → ℂ) Y] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y]
    [instΓ : (Sheaf.Γ (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat.{0}).Additive] :
    let J := Opens.grothendieckTopology (TopCat.of Y)
    let eval := (sheafSections J AddCommGrpCat.{0}).obj (op (⊤ : Opens Y))
    let F := (SheafOfModules.toSheaf _).obj (HodgeAtoms.holomorphicFormSheaf n p Y)
    let forgetScalars := forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0}
    letI : (sheafCompose J forgetScalars).PreservesZeroMorphisms := ⟨fun _ _ => by ext; rfl⟩
    let L := ((sheafCompose J forgetScalars).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (HodgeAtoms.dolbeaultSheafComplex (E := Fin n → ℂ) Y p)
    let exactness := HodgeAtoms.localDolbeaultExactness n p Y
    let e := exactness.choose
    let he := exactness.choose_spec
    letI : Mono e := he.2.1
    let h := he.2.2.1.choose
    let P := (constantSheaf J AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ULift.{0} ℤ))
    let eSections := (globalSectionsCorepresented J (T := (⊤ : Opens Y)) isTerminalTop).choose
    letI : eval.Additive := Functor.additive_of_iso eSections
    let corep : (eval ⋙ forget AddCommGrpCat).CorepresentableBy P :=
      (Functor.CorepresentableBy.coyoneda (op P)).ofIso
        (Functor.isoWhiskerRight eSections (forget AddCommGrpCat))
    let hex0 : (ShortComplex.mk e (L.d 0 1) h).Exact := he.2.2.1.choose_spec
    let hex : ∀ j, L.ExactAt (j + 1) := he.2.2.2.2.2.1
    let eResolution := CochainComplex.extAddEquivHomologyOfResolution
      (K := L) (P := P) e h hex0 hex
      (fun j k => HodgeAtoms.dolbeaultSheafComplex_smoothFormAcyclicity Y p j (k + 1)
        (Nat.succ_le_succ (Nat.zero_le k)))
      eval corep q
    let eDerived := ((sheaf_cohomology_derived_sections (TopCat.of Y)).choose q).app F
    let eExt : ((Sheaf.functorH J q).obj F) ≃+ Sheaf.H.{0} F q := by
      have hF := Sheaf.functorH_obj_coe J q F
      cases hF
      exact AddEquiv.refl _
    let eForms := (HodgeAtoms.dolbeaultTopSectionsComparison (E := Fin n → ℂ) Y p).choose
    let K := TauCeti.dolbeaultComplex (Fin n → ℂ) Y ℂ p
    let eForget : ((forgetScalars.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).homology q ≅
        forgetScalars.obj (K.homology q) := (K.sc q).mapHomologyIso forgetScalars
    let toDolbeault :=
      (HomologicalComplex.homologyMapIso eForms q ≪≫ eForget).addCommGroupIsoToAddEquiv
    ∀ z, toDolbeault.symm ((dolbeaultCohomology_canonicalIsomorphism n p q Y) z) =
      eResolution (eExt (eDerived.symm.addCommGroupIsoToAddEquiv z)) := by
  intro J eval F forgetScalars L exactness e he h P eSections corep hex0 hex eResolution
    eDerived eExt eForms K eForget toDolbeault z
  change toDolbeault.symm (toDolbeault
      (eResolution (eExt (eDerived.symm.addCommGroupIsoToAddEquiv z)))) =
    eResolution (eExt (eDerived.symm.addCommGroupIsoToAddEquiv z))
  exact AddEquiv.symm_apply_apply _ _

end HodgeAtoms
