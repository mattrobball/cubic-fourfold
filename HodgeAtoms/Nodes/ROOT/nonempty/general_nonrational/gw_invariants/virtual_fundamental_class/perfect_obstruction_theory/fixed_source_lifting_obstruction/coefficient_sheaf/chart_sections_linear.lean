module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf
public import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Pullback
import TauCeti.AlgebraicGeometry.Sites.Big.SmallZariski
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.restriction.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.restriction_base_compatibility
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_realization.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.dm_etale_chart_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1_2
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_private.helpers_0
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_chart_map_composition
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.chart_sections_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.chart_sections_restrict

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u v

open Opposite MonoidalClosed

set_option quotPrecheck false

local notation "Charts" X => InducedCategory (AlgebraicSpaceEtaleObject
  (ofAlgSpace X).toSchPseudofunctor)
  (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)

variable {S Y T : Scheme.{u}} (q : Y ⟶ S) (b : T ⟶ S)
    (J : T.Modules) (hJ : J.IsQuasicoherent)
    (X : AlgSpace.{u}) (bX : X ⟶ AlgSpace.ofScheme.obj S)
    (π : X ⟶ AlgSpace.ofScheme.obj T) (hπ : π ≫ AlgSpace.ofScheme.map b = bX)
    (f : X ⟶ AlgSpace.ofScheme.obj Y) (hf : f ≫ AlgSpace.ofScheme.map q = bX)

/-- The map between the original chart fibres induced by a morphism
`m : M.over U ⟶ N.over U` is `Γ(W.left.U, ⊤)`-linear. -/
private theorem coefficientChartSection_linear (U : Charts X) :
    let Ω := (HodgeAtoms.schemeDifferentialPair q).1
    let fStrong := HodgeAtoms.Stack.ofPresheafHom f.hom
    let πStrong := HodgeAtoms.Stack.ofPresheafHom π.hom
    let M := quasiCoherentPullback X Y f Ω (HodgeAtoms.schemeDifferentialPair_isQuasicoherent q)
    let N := quasiCoherentPullback X T π J hJ
    ∀ (m : M.over U ⟶ N.over U) (W : Over U),
      ∃ l : Γ((Scheme.Modules.pullback (schemeChartToBase W.left fStrong)).obj Ω, ⊤) →ₗ[Γ(W.left.U, ⊤)]
          Γ((Scheme.Modules.pullback (schemeChartToBase W.left πStrong)).obj J, ⊤),
        ∀ x : Γ((Scheme.Modules.pullback (schemeChartToBase W.left fStrong)).obj Ω, ⊤),
          l x = ((m.val.app (op W)) (ULift.up x)).down := by
  intro Ω fStrong πStrong M N m W
  refine ⟨{ toFun := fun x => ((m.val.app (op W)) (ULift.up x)).down
            map_add' := ?_
            map_smul' := ?_ }, fun x => rfl⟩
  · intro x y
    exact congrArg ULift.down
      (map_add ((m.val.app (op W)).hom) (ULift.up x) (ULift.up y))
  · intro r x
    set s := globalFunctionsMap W.left.chart.hom.hom
      ((representedGlobalSectionsEvaluation W.left.U).symm r) with hsdef
    have hcomp : W.left.chart.inv.hom ≫ W.left.chart.hom.hom = 𝟙 _ := by
      have h := congrArg (fun g => g.hom) (Iso.inv_hom_id W.left.chart)
      exact h
    have hβ : ((representedGlobalSectionsEvaluation W.left.U).toRingHom.comp
        (globalFunctionsMap W.left.chart.inv.hom)) s = r := by
      rw [RingHom.comp_apply]
      erw [globalFunctionsMap_comp_apply, hcomp, globalFunctionsMap_id_apply]
      exact (representedGlobalSectionsEvaluation W.left.U).apply_symm_apply r
    have hsmul := congrArg ULift.down
      (((m.val.app (op W)).hom).map_smul' s (ULift.up x))
    refine Eq.trans (Eq.trans ?_ hsmul) ?_
    · apply congrArg ULift.down
      apply congrArg ((m.val.app (op W)).hom)
      apply ULift.ext
      show r • x = ((representedGlobalSectionsEvaluation W.left.U).toRingHom.comp
        (globalFunctionsMap W.left.chart.inv.hom)) s • x
      rw [hβ]
    · show ((representedGlobalSectionsEvaluation W.left.U).toRingHom.comp
        (globalFunctionsMap W.left.chart.inv.hom)) s •
          (show Γ((Scheme.Modules.pullback (schemeChartToBase W.left πStrong)).obj J, ⊤)
            from ((m.val.app (op W)) (ULift.up x)).down) =
        r • (show Γ((Scheme.Modules.pullback (schemeChartToBase W.left πStrong)).obj J, ⊤)
          from ((m.val.app (op W)) (ULift.up x)).down)
      rw [hβ]

/-- The coordinate equivalence from chart sections to sections of the iterated
pullback commutes with restriction along a chart arrow, for an arbitrary arrow
between the corresponding scheme charts over the chart scheme. -/
private theorem coefficientChartSection_coordinates_restrict (Z : Scheme.{u})
    (g : X ⟶ AlgSpace.ofScheme.obj Z) (P : Z.Modules) (hP : P.IsQuasicoherent)
    (U : Charts X) {W' W : Over U} (k : W' ⟶ W) :
    let M := quasiCoherentPullback X Z g P hP
    let gT : (ofAlgSpace X).toSchPseudofunctor.StrongTrans
        (schemeStack Z).toSchPseudofunctor := HodgeAtoms.Stack.ofPresheafHom g.hom
    let gU := schemeChartToBase U gT
    let D : Over U → Over U.U :=
      fun Wt => Over.mk (AlgSpace.ofScheme.preimage
        (Wt.left.chart.inv ≫ Wt.hom.hom.φ ≫ U.chart.hom))
    let E : ∀ Wt : Over U,
        Γ((Scheme.Modules.pullback (schemeChartToBase Wt.left gT)).obj P, ⊤)
          ≃ₗ[Γ(Wt.left.U, ⊤)]
          Γ((Scheme.Modules.pullback (D Wt).hom).obj
            ((Scheme.Modules.pullback gU).obj P), ⊤) :=
      fun Wt => (AlgebraicGeometry.Scheme.Modules.sectionsLinearEquiv
        ((Scheme.Modules.pullbackCongr
          (chartRealizationRestrictionBaseCompatibility _ Z (op U) (op Wt.left)
            Wt.hom.op gT)).app P).symm ⊤).trans
        (Scheme.Modules.bigSectionsPullbackEquiv gU P (D Wt))
    ∀ (a : D W' ⟶ D W),
      a.left = AlgSpace.ofScheme.preimage
        (W'.left.chart.inv ≫ k.left.hom.φ ≫ W.left.chart.hom) →
      ∀ x : (M.over U).val.obj (op W),
        E W' (((M.over U).val.map k.op x).down) =
          Scheme.Modules.bigSectionsRestrict ((Scheme.Modules.pullback gU).obj P) a
            (E W x.down) := by
  intro M gT gU D E a ha x
  have hW : ∀ Wt : Over U, (D Wt).hom ≫ gU = schemeChartToBase Wt.left gT :=
    fun Wt => chartRealizationRestrictionBaseCompatibility _ Z (op U) (op Wt.left)
      Wt.hom.op gT
  have hvZ : AlgSpace.ofScheme.preimage
        (W'.left.chart.inv ≫ k.left.hom.φ ≫ W.left.chart.hom) ≫
        schemeChartToBase W.left gT = schemeChartToBase W'.left gT :=
    chartRealizationRestrictionBaseCompatibility _ Z (op W.left) (op W'.left)
      k.left.op gT
  have hvD : AlgSpace.ofScheme.preimage
        (W'.left.chart.inv ≫ k.left.hom.φ ≫ W.left.chart.hom) ≫ (D W).hom =
      (D W').hom := by
    have hw := Over.w a
    rwa [ha] at hw
  have hchart := coefficientChartSection_of_hom_restrict X Z g P hP U k hvZ x
  have hE : ∀ (Wt : Over U)
      (y : Γ((Scheme.Modules.pullback (schemeChartToBase Wt.left gT)).obj P, ⊤)),
      E Wt y = Scheme.Modules.bigSectionsPullbackEquiv gU P (D Wt)
        (AlgebraicGeometry.Scheme.Modules.sectionsLinearEquiv
          ((Scheme.Modules.pullbackCongr (hW Wt)).app P).symm ⊤ y) :=
    fun Wt y => rfl
  have core : ∀ {Vc Wc Uc Zc : Scheme.{u}} {αW : Wc ⟶ Zc} {αW' : Vc ⟶ Zc}
      {wmap : Wc ⟶ Uc} {w' : Vc ⟶ Uc} {gUc : Uc ⟶ Zc} {v : Vc ⟶ Wc}
      (hWc : wmap ≫ gUc = αW) (hWc' : w' ≫ gUc = αW')
      (hvD' : v ≫ wmap = w') (hvZ' : v ≫ αW = αW')
      (Pc : Zc.Modules) (aD : Over.mk w' ⟶ Over.mk wmap) (haD : aD.left = v)
      (s : Γ((Scheme.Modules.pullback αW).obj Pc, ⊤)),
      Scheme.Modules.bigSectionsPullbackEquiv gUc Pc (Over.mk w')
        (AlgebraicGeometry.Scheme.Modules.sectionsLinearEquiv
          ((Scheme.Modules.pullbackCongr hWc').app Pc).symm ⊤
          (Scheme.Modules.bigSectionsRestrict Pc
            (Over.homMk v hvZ' : Over.mk αW' ⟶ Over.mk αW) s)) =
      Scheme.Modules.bigSectionsRestrict ((Scheme.Modules.pullback gUc).obj Pc) aD
        (Scheme.Modules.bigSectionsPullbackEquiv gUc Pc (Over.mk wmap)
          (AlgebraicGeometry.Scheme.Modules.sectionsLinearEquiv
            ((Scheme.Modules.pullbackCongr hWc).app Pc).symm ⊤ s)) := by
    intro Vc Wc Uc Zc αW αW' wmap w' gUc v hWc hWc' hvD' hvZ' Pc aD haD s
    subst hWc
    subst hWc'
    have harrow : (Over.homMk v hvZ' :
        Over.mk (w' ≫ gUc) ⟶ Over.mk (wmap ≫ gUc)) = (Over.map gUc).map aD := by
      apply Over.OverMorphism.ext
      show v = aD.left
      exact haD.symm
    rw [harrow]
    simp only [Scheme.Modules.pullbackCongr, eqToIso_refl,
      AlgebraicGeometry.Scheme.Modules.sectionsLinearEquiv_apply]
    exact Scheme.Modules.bigSectionsPullbackEquiv_bigSectionsRestrict gUc Pc aD s
  rw [hE W' (((M.over U).val.map k.op x).down), hE W x.down, hchart]
  exact core (hW W) (hW W') hvD hvZ P a ha x.down

/-- Naturality of the chart section maps: the `Γ`-linear maps induced by a
morphism of restricted sheaves are natural for restriction along scheme-chart
arrows, after transport by the coordinate equivalences. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.chart_sections.0.HodgeAtoms.Stack.coefficientChartSection_linear_naturality"]
theorem coefficientChartSection_linear_naturality (U : Charts X) :
    let Ω := (HodgeAtoms.schemeDifferentialPair q).1
    let fStrong := HodgeAtoms.Stack.ofPresheafHom f.hom
    let πStrong := HodgeAtoms.Stack.ofPresheafHom π.hom
    let M := quasiCoherentPullback X Y f Ω (HodgeAtoms.schemeDifferentialPair_isQuasicoherent q)
    let N := quasiCoherentPullback X T π J hJ
    let fU := schemeChartToBase U fStrong
    let πU := schemeChartToBase U πStrong
    let D : Over U → Over U.U :=
      fun Wt => Over.mk (AlgSpace.ofScheme.preimage
        (Wt.left.chart.inv ≫ Wt.hom.hom.φ ≫ U.chart.hom))
    let E : ∀ Wt : Over U,
        Γ((Scheme.Modules.pullback (schemeChartToBase Wt.left fStrong)).obj Ω, ⊤)
          ≃ₗ[Γ(Wt.left.U, ⊤)]
          Γ((Scheme.Modules.pullback (D Wt).hom).obj
            ((Scheme.Modules.pullback fU).obj Ω), ⊤) :=
      fun Wt => (AlgebraicGeometry.Scheme.Modules.sectionsLinearEquiv
        ((Scheme.Modules.pullbackCongr
          (chartRealizationRestrictionBaseCompatibility _ Y (op U) (op Wt.left)
            Wt.hom.op fStrong)).app Ω).symm ⊤).trans
        (Scheme.Modules.bigSectionsPullbackEquiv fU Ω (D Wt))
    let F : ∀ Wt : Over U,
        Γ((Scheme.Modules.pullback (schemeChartToBase Wt.left πStrong)).obj J, ⊤)
          ≃ₗ[Γ(Wt.left.U, ⊤)]
          Γ((Scheme.Modules.pullback (D Wt).hom).obj
            ((Scheme.Modules.pullback πU).obj J), ⊤) :=
      fun Wt => (AlgebraicGeometry.Scheme.Modules.sectionsLinearEquiv
        ((Scheme.Modules.pullbackCongr
          (chartRealizationRestrictionBaseCompatibility _ T (op U) (op Wt.left)
            Wt.hom.op πStrong)).app J).symm ⊤).trans
        (Scheme.Modules.bigSectionsPullbackEquiv πU J (D Wt))
    ∀ (m : M.over U ⟶ N.over U),
      ∃ l : ∀ W : Over U,
          Γ((Scheme.Modules.pullback (schemeChartToBase W.left fStrong)).obj Ω, ⊤)
            →ₗ[Γ(W.left.U, ⊤)]
            Γ((Scheme.Modules.pullback (schemeChartToBase W.left πStrong)).obj J, ⊤),
        (∀ (W : Over U)
          (x : Γ((Scheme.Modules.pullback (schemeChartToBase W.left fStrong)).obj Ω, ⊤)),
            l W x = ((m.val.app (op W)) (ULift.up x)).down) ∧
        ∀ {W' W : Over U} (a : D W' ⟶ D W)
          (y : Γ((Scheme.Modules.pullback (D W).hom).obj
            ((Scheme.Modules.pullback fU).obj Ω), ⊤)),
          F W' (l W' ((E W').symm
            (Scheme.Modules.bigSectionsRestrict ((Scheme.Modules.pullback fU).obj Ω) a y))) =
            Scheme.Modules.bigSectionsRestrict ((Scheme.Modules.pullback πU).obj J) a
              (F W (l W ((E W).symm y))) := by
  intro Ω fStrong πStrong M N fU πU D E F m
  have hl0 : ∀ W : Over U,
      ∃ l : Γ((Scheme.Modules.pullback (schemeChartToBase W.left fStrong)).obj Ω, ⊤)
          →ₗ[Γ(W.left.U, ⊤)]
          Γ((Scheme.Modules.pullback (schemeChartToBase W.left πStrong)).obj J, ⊤),
        ∀ x : Γ((Scheme.Modules.pullback (schemeChartToBase W.left fStrong)).obj Ω, ⊤),
          l x = ((m.val.app (op W)) (ULift.up x)).down :=
    fun W => coefficientChartSection_linear q J hJ X π f U m W
  choose l hl using hl0
  refine ⟨l, hl, ?_⟩
  intro W' W a y
  have hkcond : a.left ≫ dmEtaleChartMap (Z := ofAlgSpace X) W.hom.hom =
      dmEtaleChartMap (Z := ofAlgSpace X) W'.hom.hom := by
    simp only [dmEtaleChartMap_def]
    exact Over.w a
  obtain ⟨k, hkmap, -⟩ := coefficientChartOver_lift X U a.left hkcond
  have ha : a.left = AlgSpace.ofScheme.preimage
      (W'.left.chart.inv ≫ k.left.hom.φ ≫ W.left.chart.hom) := by
    rw [← hkmap]
    exact dmEtaleChartMap_def k.left.hom
  have hsrc : E W' (((M.over U).val.map k.op (ULift.up ((E W).symm y))).down) =
      Scheme.Modules.bigSectionsRestrict ((Scheme.Modules.pullback fU).obj Ω) a y := by
    have h := coefficientChartSection_coordinates_restrict X Y f Ω
      (HodgeAtoms.schemeDifferentialPair_isQuasicoherent q) U k a ha
      (ULift.up ((E W).symm y))
    refine h.trans ?_
    congr 1
    exact LinearEquiv.apply_symm_apply (E W) y
  have htgt : F W' (((N.over U).val.map k.op
        ((m.val.app (op W)) (ULift.up ((E W).symm y)))).down) =
      Scheme.Modules.bigSectionsRestrict ((Scheme.Modules.pullback πU).obj J) a
        (F W (((m.val.app (op W)) (ULift.up ((E W).symm y))).down)) :=
    coefficientChartSection_coordinates_restrict X T π J hJ U k a ha
      ((m.val.app (op W)) (ULift.up ((E W).symm y)))
  have hnatx := ConcreteCategory.congr_hom (m.val.naturality k.op)
    (ULift.up ((E W).symm y))
  change ((m.val.app (op W')) ((M.over U).val.map k.op
      (ULift.up ((E W).symm y)))) =
    ((N.over U).val.map k.op ((m.val.app (op W)) (ULift.up ((E W).symm y)))) at hnatx
  have hnatdown := congrArg ULift.down hnatx
  have hsrcsymm : (E W').symm
        (Scheme.Modules.bigSectionsRestrict ((Scheme.Modules.pullback fU).obj Ω) a y) =
      (((M.over U).val.map k.op (ULift.up ((E W).symm y))).down) := by
    apply (E W').injective
    rw [LinearEquiv.apply_symm_apply]
    exact hsrc.symm
  calc F W' (l W' ((E W').symm
          (Scheme.Modules.bigSectionsRestrict ((Scheme.Modules.pullback fU).obj Ω) a y)))
      = F W' (l W' (((M.over U).val.map k.op (ULift.up ((E W).symm y))).down)) := by
        rw [hsrcsymm]
    _ = F W' (((m.val.app (op W')) ((M.over U).val.map k.op
          (ULift.up ((E W).symm y)))).down) :=
        congrArg (F W') (hl W' (((M.over U).val.map k.op
          (ULift.up ((E W).symm y))).down))
    _ = F W' (((N.over U).val.map k.op
          ((m.val.app (op W)) (ULift.up ((E W).symm y)))).down) :=
        congrArg _ hnatdown
    _ = Scheme.Modules.bigSectionsRestrict ((Scheme.Modules.pullback πU).obj J) a
          (F W (((m.val.app (op W)) (ULift.up ((E W).symm y))).down)) := htgt
    _ = Scheme.Modules.bigSectionsRestrict ((Scheme.Modules.pullback πU).obj J) a
          (F W (l W ((E W).symm y))) :=
        congrArg (fun t => Scheme.Modules.bigSectionsRestrict
          ((Scheme.Modules.pullback πU).obj J) a (F W t)) (hl W ((E W).symm y)).symm

end HodgeAtoms.Stack
