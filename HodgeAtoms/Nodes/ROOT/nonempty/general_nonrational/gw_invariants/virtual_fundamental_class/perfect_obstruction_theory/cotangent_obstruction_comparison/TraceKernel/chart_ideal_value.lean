module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_agreement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_models.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_ideal_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.ideal_difference
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_ring_difference
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.base_change_two_steps.agreement_top.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SubterminalSheaves
import HodgeAtoms.Nodes.«def».c.square_zero_thickening.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.realization.api
public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor

open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

set_option quotPrecheck false

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (Et X) RingCat)
set_option backward.isDefEq.respectTransparency true

attribute [local instance] HasDerivedCategory.standard

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false
open HodgeAtoms.SchemeEtaleZariski HodgeAtoms.Nodes.«def».c.square_zero_thickening
attribute [-instance] instHasWeakSheafifyAddCommGrpCat_hodgeAtoms
attribute [local instance high] CategoryTheory.Limits.hasFiniteLimits_of_hasCountableLimits
attribute [local irreducible] inducedEtaleRingedToposMorphism Sheaf.modulePullback

local notation "OpenAt" P:arg W:arg =>
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  (zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale).obj W

/-- Test a section of the pulled-back ideal by its kernel value on the top open. -/
theorem traceKernel_chart_ideal_value {Y T T' : Scheme.{0}} (i : T ⟶ T') (hi : IsSquareZeroThickening i)
    {P : StackInGroupoids.{0}} (hP : IsDeligneMumford P)
    (πP : StackInGroupoids.Hom P (schemeStack T))
    (X : AlgSpace.{0}) (r : StackInGroupoids.Hom (ofAlgSpace X) P)
    (π : X ⟶ AlgSpace.ofScheme.obj T)
    (eπ : Cell(ofAlgSpace X, schemeStack T; r.vcomp πP, algebraicSpaceStackMap π)) :
    let J := comparisonIdeal i
    let N := (Scheme.Modules.pullback i).obj i.ker.sheaf
    let hX := algebraicSpace_isDeligneMumford X
    let M := dmModulePullbackObj hP hX r (dmModulePullbackObj (SDM T) hP πP J)
    let hN := Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf
    ∀ (eJ : (restrictModuleToSchemeCharts X).obj M ≅ quasiCoherentPullback X T π N hN),
      isChartIdealRealization i hP πP X r π eπ eJ →
      ∀ (U : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
          (fun Q : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => Q.object)),
        let gU := schemeChartToBase U (algebraicSpaceStackMap π)
        ∀ {V : Scheme.{0}} (k : U.U ⟶ V) (b : V ⟶ T') [Flat b]
          (sq : IsPullback k gU b i) (hk : IsSquareZeroThickening k)
          (g l : V ⟶ Y) (W : Y.Opens) (hg : ⊤ ≤ g ⁻¹ᵁ W) (hl : ⊤ ≤ l ⁻¹ᵁ W)
          (x : Γ(Y,W)) (z : M.val.obj (op U.object)),
        let I := i.ker.comap b
        let a := ((Scheme.Modules.pullbackComp gU i).app i.ker.sheaf).hom ≫
          ((Scheme.Modules.pullbackCongr sq.w.symm).app i.ker.sheaf).hom ≫
          ((Scheme.Modules.pullbackComp k b).app i.ker.sheaf).inv ≫
          (Scheme.Modules.pullback k).map (i.ker.pullbackSheafHom b)
        ∀ (y : Γ(I.sheaf,⊤)),
        l.appLE W ⊤ hl x = g.appLE W ⊤ hg x + (show Γ(V,⊤) from I.sheafι.app ⊤ y) →
        let H := inducedEtaleRingedToposMorphism U.toX hX (SDM U.U)
        let K := inducedEtaleRingedToposMorphism (schemeStackMap k) (SDM V) (SDM U.U)
        let t := (sectionPairsToEtaleInverseImage hX (SDM U.U) U.toX U.object).hom.app
          (op (OpenAt U.U ⊤)) (chartTopSectionPair X U)
        let ρ := (Sheaf.moduleDirectImageRingMap (etaleZariskiRingedToposMorphism V)).hom.app
          (op (AsSmall.equiv.functor.obj (⊤ : V.Opens)))
        let j := (exists_chartPullbackPoint k ⊤).choose
        let inc := (cotangentSquareZeroKernel_existsUnique K.structureMap
          (squareZeroEtaleQuotient k hk).1 (squareZeroEtaleQuotient k hk).2).exists.choose
        (∀ (p : Cell(schemeStack U.U, schemeStack T;
            U.toX.vcomp (algebraicSpaceStackMap π), schemeStackMap gU)),
          let n := chartPullbackComparisonHom hP πP X r π eπ J U.toX gU p
          ∀ [_hn : IsIso n],
          inc.val.app (op (OpenAt U.U ⊤))
            ((inv n ≫ squareZeroEtaleCoefficientMap hi hk sq.w.symm).val.app (op (OpenAt U.U ⊤))
              (modulePullbackPointValue H M t z)) =
            cotangentPulledBackRingSections K.geometric (𝟙 _) j (ρ.hom (ULift.up (l.appLE W ⊤ hl x))) -
            cotangentPulledBackRingSections K.geometric (𝟙 _) j (ρ.hom (ULift.up (g.appLE W ⊤ hg x)))) →
        k.pullbackSections I.sheaf ⊤ y = a.app ⊤ (eJ.hom.val.app (op U) z).down := by
  intro J N hX M hN eJ hreal U gU V k b hflat sq hk g l W hg hl x z I a y hy H K t ρ j inc hval
  have hiC := ((isSquareZeroThickening_iff i).mp hi).1
  have hkC := ((isSquareZeroThickening_iff k).mp hk).1
  obtain ⟨model,c,s,hm,hs,hp⟩ := traceKernel_chart_ideal_model i hP πP X r π eπ eJ hreal U
  have hn := isIso_chartPullbackComparisonHom hP πP X r π eπ J U.toX gU c
  have ht := chartPullbackSectionAgreement_top X π N hN M eJ U s hs z
  rw [etaleSectionPullbackPub_eq_pointValue] at ht
  have hh := @hval c hn
  refine traceKernel_ideal_difference sq hi hk model hm _ s
    (chartPullbackComparisonHom hP πP X r π eπ J U.toX gU c) hp _ g l W hg hl x y hy ?_
  intro p r₀
  have value (f : V ⟶ Y) (hf : ⊤ ≤ f ⁻¹ᵁ W) :
      let G := inducedEtaleRingedToposMorphism (schemeStackMap f) (SDM Y) (SDM V)
      let b := (Sheaf.moduleDirectImageRingMap (etaleZariskiRingedToposMorphism Y)).hom.app
        (op (AsSmall.equiv.functor.obj W))
      ∀ p : (G.geometric.L.obj ((presheafToSheaf
          (etaleTopology (schemeStack Y).toSchPseudofunctor) (Type 1)).obj
          (yoneda.obj (OpenAt Y W)))).obj.obj (op (OpenAt V ⊤)),
        cotangentPulledBackRingSections G.geometric G.structureMap p (b.hom (ULift.up x)) =
          ρ.hom (ULift.up (f.appLE W ⊤ hf x)) := by
    intro G b p
    obtain ⟨p',hp'⟩ := traceKernel_chart_ring_top f W hf
    have he : p = p' := by
      have hs : IsSubterminal (yoneda.obj (OpenAt Y W)) := by
        intro T a b
        ext L y
        exact isSubterminal_chartOpen Y W (a.app L y) (b.app L y)
      let := G.geometric.preservesFiniteLimits
      let J₁ := etaleTopology (schemeStack Y).toSchPseudofunctor
      let J₂ := etaleTopology (schemeStack V).toSchPseudofunctor
      let T := presheafToSheaf J₁ (Type 1) ⋙ G.geometric.L
      apply yonedaEquiv.symm.injective
      apply ((sheafificationAdjunction J₂ (Type 1)).homEquiv _ _).symm.injective
      exact (Stacks.CategoryTheory.IsSubterminal.map_of_preservesFiniteLimits T hs) _ _
    subst p
    exact hp' x
  erw [value l hl r₀, value g hg p, ht, cast_cast, cast_eq]
  exact hh

end HodgeAtoms.Stack
