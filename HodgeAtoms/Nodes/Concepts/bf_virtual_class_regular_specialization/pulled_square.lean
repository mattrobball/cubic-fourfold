module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.point_arrow
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chart_evaluation
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.term_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

set_option quotPrecheck false in
local notation "TopChart" S =>
  (zariskiRestrictionSiteFunctor (schemeStack S).toSchPseudofunctor S
    ((schemeEtaleComparisonFunctor S).obj (Scheme.Etale.mk (𝟙 S))).object.v
    ((schemeEtaleComparisonFunctor S).obj (Scheme.Etale.mk (𝟙 S))).object.isEtale).obj ⊤

open HomologicalComplex
set_option backward.isDefEq.respectTransparency false in
/-- On an affine chart one system of scalars works for the bundle
evaluation and the comparison of both pulled terms on sections.
The section pullbacks commute with every differential. -/
theorem regularSpecialization_pulledSquare
    {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (hX : IsDeligneMumford X) (c : RelativeConeEmbeddingChart p)
    [IsAffine c.U] :
    let R := structureSheafCommRing X.toSchPseudofunctor
    let Z := (normalSheafChartEtaleObject c).object
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.U)
    let η := inducedEtaleRingedToposMorphism c.toSource hX hU
    let P := Sheaf.modulePullback R (structureSheafCommRing (schemeStack c.U).toSchPseudofunctor) η
    ∀ (pt : (sectionPairPresheaf c.toSource Z hX hU).obj (op (TopChart c.U))),
      pt.1 = EtaleSiteHom.φ ((sliceChartFunctor hX Z).obj (TopChart c.U)).hom →
    let s := fun W => etaleSectionPullbackPub c.toSource hX hU W Z (TopChart c.U) pt
    ∃ k : R.obj.obj (op Z) ≃+* Γ(c.U, ⊤),
      (∀ L : StackFiniteLocallyFreeModule X,
      let M := (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
        (stackFiniteLocallyFree_toEtale L)
      ∃ e : M.val.obj (op Z) ≃+ L.carrier.val.obj (op c.point),
        (∀ (r : R.obj.obj (op Z)) x, e (r • x) = k r • e x) ∧
        ∀ t : ModuleCat.sectionsSubmodule (etaleSectionsFunctor L.carrier Z),
          e (stackFiniteLocallyFree_toEtaleSection L (op Z) t) =
            t.1 (Functor.elementsMk Z.V.obj (op c.U) (𝟙 c.U))) ∧
      (∀ (W : DifferentialStackModules X), SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) W →
        (P.obj W).IsQuasicoherent ∧ ∃ V₁ : c.U.Modules,
        Scheme.Modules.isFiniteLocallyFree c.U V₁ ∧ Module.Finite Γ(c.U, ⊤) Γ(V₁, ⊤) ∧
        Module.Projective Γ(c.U, ⊤) Γ(V₁, ⊤) ∧
        Nonempty (uliftModulePresheaf.{1} c.U.ringCatSheaf.obj V₁.val ≅ schemeEtaleZariskiModulePresheaf c.U (P.obj W))) ∧
      (∀ (W : DifferentialStackModules X) (V₁ : c.U.Modules)
        (bV : uliftModulePresheaf.{1} c.U.ringCatSheaf.obj V₁.val ≅ schemeEtaleZariskiModulePresheaf c.U (P.obj W)),
        ∃ l : W.val.obj (op Z) ≃+ Γ(V₁, ⊤),
          (∀ (r : R.obj.obj (op Z)) x, l (r • x) = k r • l x) ∧
          ∀ x, cast (etaleZariskiDirectImage_obj_eq_top c.U (P.obj W) ⊤)
            (bV.hom.app (op ⊤) (ULift.up (l x))) = s W x) ∧
      ∀ (Y Y₀ : DifferentialStackModules X) (d : Y ⟶ Y₀) x,
        s Y₀ (d.val.app (op Z) x) = (P.map d).val.app (op (TopChart c.U)) (s Y x) := by
  intro R Z hU η P pt hp s
  obtain ⟨k, hk, he⟩ := regularSpecialization_chartSectionEval hX c
  exact ⟨k, he, fun W hW => regularSpecialization_termModel hX W hW c.U c.toSource,
    fun W => regularSpecialization_markedCoordinates hX c W k hk pt hp,
    fun _ _ d => etaleSectionPullbackPub_naturality_pub c.toSource hX hU d Z (TopChart c.U) pt⟩

end HodgeAtoms.Stack
