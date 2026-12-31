module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeAtoms.Nodes.change.stack_section_cotangent_module
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».etale_chart_slice
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
import HodgeAtoms.Nodes.Concepts.GwMarkedSectionCotangentLine
import HodgeAtoms.Nodes.Concepts.GwMarkedSectionCotangentLine.api
import StacksFrontier.Topology.Sheaves.Modules.Differentials
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.OpenImmersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_determinant_line_invertible.relative_cotangent_determinant_invertible
import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Basic
import HodgeAtoms.Nodes.change.stack_section_cotangent_module.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.marked_section_cotangent_line.marked_section_smooth_chart_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.marked_section_cotangent_line.etale_module_realization_invertible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.marked_section_cotangent_line.module_pullback_invertible_of_chart_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.marked_section_cotangent_line.chart_restriction_invertible_of_etale_cover
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_comparison_exists
import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.proper_pushforward_compat.module_pullback_square_iso
import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.sheaf_of_modules_is_invertible_module_pullback

public section

open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack

universe u

namespace HodgeAtoms

/-- On a scheme open neighbourhood along which the projection is smooth of relative
dimension one, the marked-section cotangent line of any morphism into the open is
invertible: it is the first exterior power of the pullback of the relative differentials. -/
private theorem gwMarkedSectionCotangentLine_isInvertible_of_smoothOpenRestrict
    {T A Z : Scheme.{u}} (q : A ⟶ T) (Uw : A.Opens)
    [SmoothOfRelativeDimension 1 (Uw.ι ≫ q)] (s : Z ⟶ Uw) :
    TauCeti.SheafOfModules.IsInvertible.{u, u, u}
      (HodgeAtoms.Nodes.Concepts.gwMarkedSectionCotangentLine.{u} (Uw.ι ≫ q) s) := by
  have hRaw := relativeCotangentDeterminant_invertible (p := Uw.ι ≫ q) (i := s) (d := 1)
  rw [HodgeAtoms.Nodes.Concepts.gwMarkedSectionCotangentLine_eq (Uw.ι ≫ q) s]
  exact (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Z).prop_of_iso
    (SheafOfModules.exteriorPowerOneIso Z.sheaf |>.app _) hRaw

/-- A scheme morphism into a scheme whose points all land in an open neighbourhood along
which the projection is smooth of relative dimension one has invertible marked-section
cotangent line: the morphism lifts through the open immersion, and the cotangent line only
sees the restricted family. -/
private theorem gwMarkedSectionCotangentLine_isInvertible_of_forall_mem_smoothOpen
    {T A Z : Scheme.{u}} (q : A ⟶ T) (Uw : A.Opens)
    (hsmooth : SmoothOfRelativeDimension 1 (Uw.ι ≫ q)) (s : Z ⟶ A)
    (hs : ∀ z : Z, s.base z ∈ (Uw : Set A)) :
    TauCeti.SheafOfModules.IsInvertible.{u, u, u}
      (HodgeAtoms.Nodes.Concepts.gwMarkedSectionCotangentLine.{u} q s) := by
  have hrange : Set.range s.base ⊆ (Uw : Set A) := by
    rintro _ ⟨z, rfl⟩
    exact hs z
  obtain ⟨s', hs'⟩ : ∃ s' : Z ⟶ Uw, s' ≫ Uw.ι = s :=
    ⟨IsOpenImmersion.lift Uw.ι s (by simpa using hrange),
      IsOpenImmersion.lift_fac Uw.ι s (by simpa using hrange)⟩
  subst hs'
  have := hsmooth
  have hdet := gwMarkedSectionCotangentLine_isInvertible_of_smoothOpenRestrict q Uw s'
  -- The cotangent line only sees the open neighbourhood: pullback along `s' ≫ Uw.ι` of the
  -- differentials of `q` is the pullback along `s'` of those of `Uw.ι ≫ q`.
  let απ : (TopCat.Sheaf.pullback CommRingCat q.base).obj T.sheaf ⟶ A.sheaf :=
    ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat q.base).homEquiv
      T.sheaf A.sheaf).symm ⟨q.c⟩
  let αp : (TopCat.Sheaf.pullback CommRingCat (Uw.ι ≫ q).base).obj T.sheaf ⟶ (Uw : Scheme.{u}).sheaf :=
    ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat (Uw.ι ≫ q).base).homEquiv
      T.sheaf (Uw : Scheme.{u}).sheaf).symm ⟨(Uw.ι ≫ q).c⟩
  let Ωπ : A.Modules :=
    (PresheafOfModules.sheafification (𝟙 A.ringCatSheaf.obj)).obj
      (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' απ.hom)
  let Ωp : (Uw : Scheme.{u}).Modules :=
    (PresheafOfModules.sheafification (𝟙 (Uw : Scheme.{u}).ringCatSheaf.obj)).obj
      (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' αp.hom)
  have hL : HodgeAtoms.Nodes.Concepts.gwMarkedSectionCotangentLine.{u} q (s' ≫ Uw.ι) =
      (Scheme.Modules.pullback (s' ≫ Uw.ι)).obj Ωπ :=
    HodgeAtoms.Nodes.Concepts.gwMarkedSectionCotangentLine_eq q (s' ≫ Uw.ι)
  have hR : HodgeAtoms.Nodes.Concepts.gwMarkedSectionCotangentLine.{u} (Uw.ι ≫ q) s' =
      (Scheme.Modules.pullback s').obj Ωp :=
    HodgeAtoms.Nodes.Concepts.gwMarkedSectionCotangentLine_eq (Uw.ι ≫ q) s'
  have hcore : Nonempty ((Ωπ).restrict Uw.ι ≅ Ωp) := by
    let eπ : (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials q) ≅ Ωπ :=
      Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentialsIsoSectionwise
        (Stacks.AlgebraicGeometry.inverseImageStructureMap q)
    let ep : (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials (Uw.ι ≫ q)) ≅ Ωp :=
      Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentialsIsoSectionwise
        (Stacks.AlgebraicGeometry.inverseImageStructureMap (Uw.ι ≫ q))
    let j : (Scheme.Modules.pullback Uw.ι).obj (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials q) ⟶
        Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials (Uw.ι ≫ q) :=
      Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap Uw.ι q (Uw.ι ≫ q) (𝟙 T) (Category.comp_id _).symm
    have hj : IsIso j :=
      Stacks.AlgebraicGeometry.Scheme.Hom.isIso_relativeDifferentialsMap_id_base Uw.ι q (Uw.ι ≫ q) (Category.comp_id _).symm
    exact ⟨(Scheme.Modules.restrictFunctor Uw.ι).mapIso eπ.symm ≪≫
      (Scheme.Modules.restrictFunctorIsoPullback Uw.ι).app (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials q) ≪≫
      asIso j ≪≫ ep⟩
  obtain ⟨e⟩ := hcore
  have eIso : HodgeAtoms.Nodes.Concepts.gwMarkedSectionCotangentLine.{u} q (s' ≫ Uw.ι) ≅
      HodgeAtoms.Nodes.Concepts.gwMarkedSectionCotangentLine.{u} (Uw.ι ≫ q) s' :=
    ⟨eqToHom hL ≫ (Scheme.Modules.pullbackComp s' Uw.ι).inv.app Ωπ ≫
      (Scheme.Modules.pullback s').map ((Scheme.Modules.restrictFunctorIsoPullback Uw.ι).inv.app Ωπ) ≫
      (Scheme.Modules.pullback s').map e.hom ≫ eqToHom hR.symm,
    eqToHom hR ≫ (Scheme.Modules.pullback s').map e.inv ≫
      (Scheme.Modules.pullback s').map ((Scheme.Modules.restrictFunctorIsoPullback Uw.ι).hom.app Ωπ) ≫
      (Scheme.Modules.pullbackComp s' Uw.ι).hom.app Ωπ ≫ eqToHom hL.symm,
      by simp [Category.assoc], by simp [Category.assoc]⟩
  have := hdet
  exact TauCeti.SheafOfModules.IsInvertible.of_iso (R := Z.ringCatSheaf) eIso.symm

/-- The section unit: the projection of the marked section of a point of `S` is that point
again, as an isomorphism. -/
private theorem nonempty_iso_app_section {S C : StackInGroupoids.{u}}
    (π : StackInGroupoids.Hom C S) (σ : StackInGroupoids.Hom S C)
    (_hsec :
      let σ' : S.toSchPseudofunctor ⟶ C.toSchPseudofunctor := σ
      let π' : C.toSchPseudofunctor ⟶ S.toSchPseudofunctor := π
      Nonempty (σ' ≫ π' ≅ 𝟙 S.toSchPseudofunctor))
    {W : Scheme.{u}} (s : (S.toSchPseudofunctor).obj ⟨Opposite.op W⟩) :
    Nonempty ((π.app ⟨Opposite.op W⟩).toFunctor.obj
      ((σ.app ⟨Opposite.op W⟩).toFunctor.obj s) ≅ s) := by
  obtain ⟨e⟩ := _hsec
  have h₁ : e.hom.as.app ⟨Opposite.op W⟩ ≫ e.inv.as.app ⟨Opposite.op W⟩ = 𝟙 _ :=
    congrArg (fun Γ => Γ.as.app ⟨Opposite.op W⟩) e.hom_inv_id
  have h₂ : e.inv.as.app ⟨Opposite.op W⟩ ≫ e.hom.as.app ⟨Opposite.op W⟩ = 𝟙 _ :=
    congrArg (fun Γ => Γ.as.app ⟨Opposite.op W⟩) e.inv_hom_id
  haveI : IsIso (e.hom.as.app ⟨Opposite.op W⟩) :=
    ⟨e.inv.as.app ⟨Opposite.op W⟩, h₁, h₂⟩
  exact ⟨(Cat.Hom.toNatIso (asIso (e.hom.as.app ⟨Opposite.op W⟩))).app s⟩

/-- Chartwise smoothness along the marked section gives local rank-one triviality of the
pulled-back relative differential module on each scheme chart of the base stack. -/
@[blueprint "stack_section_cotangent_is_invertible_on_chart"]
theorem stackSectionCotangent_isInvertible_onChart {S C : StackInGroupoids.{u}}
    (hS : IsDeligneMumford S) (hC : IsDeligneMumford C)
    (π : StackInGroupoids.Hom C S) (σ : StackInGroupoids.Hom S C)
    (_hsec :
      let σ' : S.toSchPseudofunctor ⟶ C.toSchPseudofunctor := σ
      let π' : C.toSchPseudofunctor ⟶ S.toSchPseudofunctor := π
      Nonempty (σ' ≫ π' ≅ 𝟙 S.toSchPseudofunctor))
    (_hfam : IsRepresentableWith (fun _ _ _ => True) π)
    (_hsmooth : ∀ (T : Scheme.{u})
      (t : (schemeStack T).toSchPseudofunctor.StrongTrans S.toSchPseudofunctor)
      (R : SpaceRep π t) (a : EtalePresentation R.space),
      let q : a.U ⟶ T := yoneda.preimage (a.a ≫ R.toBase)
      ∃ U : a.U.Opens,
        (∀ x : a.U,
          let W := Spec (a.U.residueField x)
          let z := (R.equiv (Opposite.op W)).obj
            ⟨⟨a.a.app (Opposite.op W) (a.U.fromSpecResidueField x)⟩⟩
          Nonempty (z.fst ≅ (σ.app ⟨Opposite.op W⟩).toFunctor.obj
            ((t.app ⟨Opposite.op W⟩).toFunctor.obj z.snd)) →
          x ∈ U) ∧
        SmoothOfRelativeDimension 1 (U.ι ≫ q))
    (c : SchemeChartEtaleObjectData S.toSchPseudofunctor) :
    TauCeti.SheafOfModules.IsInvertible.{u + 1, u + 1, u + 1}
      ((relativeChartRestriction c.object).obj
        (stackSectionCotangentModule.{u} hS hC π σ)) := by
  obtain ⟨Uw, u, hu, relChart, hsrc, hsmoothMap, Z, g, hgEt, hgSurj, h', hα⟩ :=
    exists_markedSection_smoothChart_and_cover hS hC π σ _hsec _hfam _hsmooth c
  haveI : Etale g := hgEt
  haveI : Surjective g := hgSurj
  obtain ⟨α⟩ := hα
  let Ω : DifferentialStackModules C :=
    (HodgeAtoms.sheafDifferentialPair
      (HodgeAtoms.Stack.inducedEtaleRingedToposMorphism π hS hC).structureMap).1
  obtain ⟨eDiff, _⟩ :=
    HodgeAtoms.Stack.etaleDifferentialPair_chartComparison_exists (f := π) (hX := hC) (hY := hS)
      relChart
  have hDiffInv : TauCeti.SheafOfModules.IsInvertible.{u + 1, u + 1, u + 1}
      relChart.ordinaryModule := by
    have hNinv : TauCeti.SheafOfModules.IsInvertible.{u, u, u}
        (HodgeAtoms.schemeDifferentialPair relChart.schemeMap).1 :=
      HodgeAtoms.schemeDifferentialPair_isInvertible_of_smoothOfRelativeDimension_one
        relChart.schemeMap
    exact HodgeAtoms.etaleModuleRealization_isInvertible_of_iso
      relChart.source.object.V relChart.source.U relChart.source.chart
      (HodgeAtoms.schemeDifferentialPair relChart.schemeMap).1
      (HodgeAtoms.schemeDifferentialPair_isQuasicoherent relChart.schemeMap)
  have hRelChartInv : TauCeti.SheafOfModules.IsInvertible.{u + 1, u + 1, u + 1}
      ((HodgeAtoms.Stack.relativeChartRestriction relChart.source.object).obj Ω) :=
    TauCeti.SheafOfModules.IsInvertible.of_iso (h := hDiffInv) eDiff.symm
  rw [hsrc] at hRelChartInv
  have huInv : TauCeti.SheafOfModules.IsInvertible.{u + 1, u + 1, u + 1}
      ((CategoryTheory.Sheaf.modulePullback
        (structureSheafCommRing C.toSchPseudofunctor)
        (structureSheafCommRing (schemeStack Uw).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism u hC (schemeStack_isDeligneMumford Uw))).obj Ω) :=
    HodgeAtoms.Stack.modulePullback_isInvertible_of_relativeChartRestriction hC Ω u hu hRelChartInv
  have hInvZ : TauCeti.SheafOfModules.IsInvertible.{u + 1, u + 1, u + 1}
      ((CategoryTheory.Sheaf.modulePullback
        (structureSheafCommRing (schemeStack Uw).toSchPseudofunctor)
        (structureSheafCommRing (schemeStack Z).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism (HodgeAtoms.schemeStackMap h')
          (schemeStack_isDeligneMumford Uw) (schemeStack_isDeligneMumford Z))).obj
        ((CategoryTheory.Sheaf.modulePullback
          (structureSheafCommRing C.toSchPseudofunctor)
          (structureSheafCommRing (schemeStack Uw).toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism u hC (schemeStack_isDeligneMumford Uw))).obj Ω)) :=
    HodgeAtoms.Stack.isInvertible_modulePullback
      (structureSheafCommRing (schemeStack Uw).toSchPseudofunctor)
      (structureSheafCommRing (schemeStack Z).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism (HodgeAtoms.schemeStackMap h')
        (schemeStack_isDeligneMumford Uw) (schemeStack_isDeligneMumford Z))
      ((CategoryTheory.Sheaf.modulePullback
        (structureSheafCommRing C.toSchPseudofunctor)
        (structureSheafCommRing (schemeStack Uw).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism u hC (schemeStack_isDeligneMumford Uw))).obj Ω)
      (hM := huInv)
  obtain ⟨eSqFun⟩ := HodgeAtoms.Stack.modulePullback_square_iso
    hS hC (schemeStack_isDeligneMumford Z) (schemeStack_isDeligneMumford Uw)
    σ ((HodgeAtoms.schemeStackMap g).vcomp c.toX) u (HodgeAtoms.schemeStackMap h') α
  have hSqInv : TauCeti.SheafOfModules.IsInvertible.{u + 1, u + 1, u + 1}
      ((CategoryTheory.Sheaf.modulePullback
        (structureSheafCommRing S.toSchPseudofunctor)
        (structureSheafCommRing (schemeStack Z).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism
          ((HodgeAtoms.schemeStackMap g).vcomp c.toX) hS
          (schemeStack_isDeligneMumford Z))).obj
        ((CategoryTheory.Sheaf.modulePullback
          (structureSheafCommRing C.toSchPseudofunctor)
          (structureSheafCommRing S.toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism σ hC hS)).obj Ω)) :=
    TauCeti.SheafOfModules.IsInvertible.of_iso (h := hInvZ) (eSqFun.app Ω)
  have hσEq : (CategoryTheory.Sheaf.modulePullback
        (structureSheafCommRing C.toSchPseudofunctor)
        (structureSheafCommRing S.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism σ hC hS)).obj Ω =
      stackSectionCotangentModule.{u} hS hC π σ := by
    rw [HodgeAtoms.Stack.stackSectionCotangentModule_eq hS hC π σ]
    unfold HodgeAtoms.dmModulePullback
    rfl
  rw [hσEq] at hSqInv
  exact HodgeAtoms.Stack.relativeChartRestriction_isInvertible_of_etaleCover_modulePullback
    hS (stackSectionCotangentModule.{u} hS hC π σ) c g hSqInv

end HodgeAtoms

