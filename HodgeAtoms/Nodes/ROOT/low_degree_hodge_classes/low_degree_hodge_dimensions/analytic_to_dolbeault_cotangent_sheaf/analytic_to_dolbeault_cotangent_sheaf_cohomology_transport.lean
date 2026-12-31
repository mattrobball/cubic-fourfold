module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.scheme_lft_of_over_complex
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import TauCeti.Topology.Sheaves.Cohomology.Instances
public import Oka.AnalyticSpace.CohomologyModule
public import Oka.Analytification.GAGA.SheafAnalytification
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.twist_comparison.scalar_sheaf_endomorphism
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.analytic_to_dolbeault_cotangent_sheaf.analytic_to_dolbeault_cotangent_sheaf_ext_transport
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.sheaf_cohomology_derived_sections
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.holomorphic_form_sheaf_public.holomorphicFormSheaf
public import Mathlib.CategoryTheory.FintypeCat

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Scalar-compatible comparison between cohomology of the Oka analytification of relative
differentials and cohomology of the holomorphic one-form sheaf on the same complex points. -/
@[blueprint "analytic_to_dolbeault_cotangent_sheaf_cohomology_transport"]
theorem analyticToDolbeaultCotangentSheaf_cohomologyTransport
    (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω (ComplexPoint X)]
    (hLFT : LocallyOfFiniteType X.hom) (q : ℕ) :
    letI : SecondCountableTopology (ComplexPoint X) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin d → ℂ) (ComplexPoint X)
    let Ω := holomorphicFormSheaf d 1 (ComplexPoint X)
    let F := (SheafOfModules.toSheaf _).obj Ω
    let J := Opens.grothendieckTopology (TopCat.of (ComplexPoint X))
    let Γ := Sheaf.Γ J AddCommGrpCat.{0}
    letI : Γ.Additive := (constantSheafΓAdj J AddCommGrpCat.{0}).right_adjoint_additive
    let H := Γ.rightDerived q
    let A := LocallyRingedSpace.H ((ComplexAnalytic.analytificationModules
      (schemeLFTOfOverComplex X hLFT)).obj (X.left.relativeDifferentials ℂ)) q
    let R := TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint X)
    let RR := (sheafCompose (Opens.grothendieckTopology (TopCat.of (ComplexPoint X))) (forget₂ CommRingCat RingCat)).obj R
    let iTop : ∀ U : (Opens (TopCat.of (ComplexPoint X)))ᵒᵖ, op (⊤ : Opens (TopCat.of (ComplexPoint X))) ⟶ U :=
      fun U => (homOfLE le_top : unop U ⟶ (⊤ : Opens (TopCat.of (ComplexPoint X)))).op
    let scalar (c : ℂ) : F ⟶ F :=
      scalarSheafEndomorphism (TopCat.of (ComplexPoint X)) RR (op (⊤ : Opens (TopCat.of (ComplexPoint X)))) iTop
        (algebraMap ℂ (R.obj.obj (op (⊤ : Opens (TopCat.of (ComplexPoint X)))))) Ω c
    ∃ e : A ≃+ H.obj F, ∀ (c : ℂ) (x : A), e (c • x) = (H.map (scalar c)).hom (e x) := by
  extract_lets Ω F J Γ H A R RR iTop scalar
  let instΓ : Γ.Additive :=
    (constantSheafΓAdj J AddCommGrpCat.{0}).right_adjoint_additive
  obtain ⟨e0, he0⟩ :=
    analyticToDolbeaultCotangentSheaf_extTransport X d hLFT q scalar (fun _ => rfl)
  obtain ⟨eH, _, _, _⟩ :=
    sheaf_cohomology_derived_sections (TopCat.of (ComplexPoint X)) (instΓ := instΓ)
  let eApp : (Sheaf.functorH J q).obj F ≅ H.obj F := (eH q).app F
  let fwd : (Sheaf.functorH J q).obj F →+ H.obj F := eApp.hom.hom
  have hbij : Function.Bijective fwd := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      have hx := Iso.hom_inv_id_apply eApp x
      have hy := Iso.hom_inv_id_apply eApp y
      have hxy' := congrArg eApp.inv.hom hxy
      exact hx.symm.trans (hxy'.trans hy)
    · intro z
      exact ⟨eApp.inv.hom z, Iso.inv_hom_id_apply eApp z⟩
  let e1 : (Sheaf.functorH J q).obj F ≃+ H.obj F := AddEquiv.ofBijective fwd hbij
  refine ⟨e0.trans e1, ?_⟩
  intro c x
  dsimp only [H, Γ, J]
  rw [AddEquiv.trans_apply, he0 c x, AddEquiv.trans_apply, AddEquiv.ofBijective_apply]
  exact NatTrans.naturality_apply (eH q).hom (scalar c) (e0 x)

end HodgeAtoms
