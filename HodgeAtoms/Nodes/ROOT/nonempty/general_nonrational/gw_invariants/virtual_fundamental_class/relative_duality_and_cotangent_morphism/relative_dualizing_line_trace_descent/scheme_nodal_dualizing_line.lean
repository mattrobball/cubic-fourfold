module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.nodal_morphism_syntomicChild2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_locus_identity_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_determinant_line.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line_public.schemeNodalDualizingDescent
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.concept_local_complete_intersection_morphism

public section

open CategoryTheory AlgebraicGeometry Opposite
open Pseudofunctor.LocallyDiscreteOpToCat
open scoped MonoidalCategory

namespace HodgeAtoms

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line

open etale_invertible_sheaf_effective_descent (invertibleSheafPseudofunctor effectiveDescent)


local notation "Comparison[" f ", " A ", " B ", " r ", " h "]" =>
  Exists.choose (ExistsUnique.exists (local_orientation_comparison_exists f A B r h))

variable {B S C : Scheme.{u}}
  (sS : S ⟶ B) (sC : C ⟶ B)
  (f : C ⟶ S) (hf_comm : f ≫ sS = sC) [TauCeti.AlgebraicGeometry.PrestableFamily f]



/-- A morphism that is at worst nodal of relative dimension one is lci and syntomic of relative
dimension one. -/
theorem schemeNodalDualizingLine_isLCI {X Y : Scheme.{u}} (g : X ⟶ Y)
    (hg : TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne g) :
    isLocalCompleteIntersectionMorphism g ∧
      TauCeti.AlgebraicGeometry.SyntomicOfRelativeDimension 1 g :=
  haveI : TauCeti.AlgebraicGeometry.SyntomicOfRelativeDimension 1 g := hg.syntomic
  ⟨syntomic_implies_localCompleteIntersection g, this⟩



/-- The chart isomorphisms intertwine every normalized transition map. -/
theorem schemeNodalDualizingLine_chartIso_natural
    (A B : LCICurveChart f) (r : B.W ⟶ A.W) [Etale r] (hr : r ≫ A.e = B.e) :
    let L := schemeNodalDualizingLine sS sC f hf_comm
    (Scheme.Modules.pullback r).mapIso (schemeNodalDualizingLine_chartIso sS sC f hf_comm A) ≪≫
      Comparison[f, A, B, r, hr] =
      (Scheme.Modules.pullbackComp r A.e).app L ≪≫
        (Scheme.Modules.pullbackCongr hr).app L ≪≫
        schemeNodalDualizingLine_chartIso sS sC f hf_comm B :=
  (schemeNodalDualizingDescent sS sC f hf_comm).2.2 A B r hr

/-- On the relative smooth locus, use the identity ambient chart. Its rank-zero conormal
determinant is the unit and its degree-one determinant is the sheaf of relative differentials. -/
noncomputable def schemeNodalDualizingLine_smoothLocusIso :
    let V := f.smoothLocus
    let g := V.ι ≫ f
    let α := ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat g.base).homEquiv
      S.sheaf V.toScheme.sheaf).symm ⟨g.c⟩
    (Scheme.Modules.pullback V.ι).obj (schemeNodalDualizingLine sS sC f hf_comm) ≅
      (PresheafOfModules.sheafification (𝟙 V.toScheme.ringCatSheaf.obj)).obj
        (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' α.hom) := by
  intro V g α
  let Ω : V.toScheme.Modules :=
    (PresheafOfModules.sheafification (𝟙 V.toScheme.ringCatSheaf.obj)).obj
      (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' α.hom)
  let h := private_decl% (smoothLocus_identityChartData f)
  let hi := h.2.choose
  let A : LCICurveChart f :=
    { W := V.toScheme
      e := V.ι
      etale := inferInstance
      P := V.toScheme
      p := g
      d := 1
      positive := le_rfl
      smooth := h.1
      i := 𝟙 V.toScheme
      regular := hi
      comm := Category.id_comp g
      conormalRank := h.2.choose_spec }
  letI : IsClosedImmersion (𝟙 V.toScheme) := hi.1
  let F := Scheme.Modules.pullback (𝟙 V.toScheme)
  let e₀ := (SheafOfModules.exteriorPowerZeroIso V.toScheme.sheaf).app
    (Scheme.Hom.conormal (𝟙 V.toScheme)).obj
  let e₁ := (SheafOfModules.exteriorPowerOneIso V.toScheme.sheaf).app (F.obj Ω) ≪≫
    (Scheme.Modules.pullbackId V.toScheme).app Ω
  let eDual := (MonoidalClosed.internalHom.mapIso e₀.symm.op).app (𝟙_ V.toScheme.Modules) ≪≫
    (MonoidalClosed.unitNatIso.app (𝟙_ V.toScheme.Modules)).symm
  exact schemeNodalDualizingLine_chartIso sS sC f hf_comm A ≪≫
    eqToIso (HodgeAtoms.localDeterminantLine_eq A.p A.i A.d A.smooth A.positive A.regular A.conormalRank) ≪≫
    MonoidalCategory.tensorIso e₁ eDual ≪≫ (MonoidalCategory.rightUnitor Ω)

end HodgeAtoms
