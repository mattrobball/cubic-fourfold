module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.right_class
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.chart_kernel
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.chart_arrow.api
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.regular_flat
public section
open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
theorem coneSpecialization_chartClass {F X S : StackInGroupoids.{0}}
    {i : StackInGroupoids.Hom F X} {p : StackInGroupoids.Hom X S} {q : StackInGroupoids.Hom F S}
    {e : i ≫ p ≅ q ≫ 𝟙 S.toSchPseudofunctor}
    {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}
    {N : StackFiniteLocallyFreeModule F} (Q : StackConormalSurjection i N)
    {P : DifferentialStackModules F}
    (ε : (SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N)) ≅ P)
    (l : P ⟶ dmConormalModule i hX hF)
    (hp : ConormalSurjectionPresents Q ((ε ≪≫ (⟨-𝟙 P, -𝟙 P, by simp, by simp⟩ : P ≅ P)).hom ≫ l))
    {W : RelativeConeEmbeddingChart p} {V : RelativeConeEmbeddingChart q} [IsAffine W.U]
    (sq : EmbeddingChartMorphism (g := i) (i := 𝟙 S.toSchPseudofunctor) e W V)
    (cart : IsTwoCartesianWithCell i W.toSource V.toSource (schemeStackMap sq.h) sq.c₁)
    (hc : AlgebraicGeometry.IsClosedImmersion sq.pointMap.base)
    (ht : Nonempty (IsTerminal (CostructuredArrow.mk sq.pointMap))) :
    let U := normalSheafChartEtaleObject V
    let T := normalSheafChartEtaleObject W
    let B : ClosedBaseChangeChart i := ⟨W.U,W.toSource,V.point,sq.pointMap,hc,ht⟩
    let sm := isRepresentableWith_smooth_of_etale W.etale
    let D := stackFiniteLocallyFree_dual N
    let pt := Functor.elementsMk U.object.V.obj (op V.U) (𝟙 V.U)
    let a : ((sectionPairFunctor i hX hF).obj T.object).obj.obj (op U.object) :=
      ⟨AlgSpace.ofScheme.map sq.h, Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
        (eqToIso (schemeStackMap_def sq.h).symm) W.toSource ≪≫ sq.c₁.symm⟩
    relativeChartMap i hF hX U T a = sq.pointMap.base ∧
      ∀ (v : P.val.obj (op U.object)) (θ : Γ((N.pullback V.point).dual.obj, ⊤))
        (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor D.carrier U.object)),
        ε.inv.val.app (op U.object) v = stackFiniteLocallyFree_toEtaleSection D (op U.object) s →
        ((D.pullbackIso V.point).hom.app (op (Over.mk (𝟙 V.point)))).hom (s.1 pt) =
          Scheme.Hom.pullbackSections (𝟙 V.point.base) (N.pullback V.point).dual.obj ⊤ θ →
        ∃ (σ : Γ(B.immersion.ker.sheaf, ⊤)) (w : (cotangentKernelInSourceRing.{1}
            (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.obj (op U.object)),
          (Q.map B sm).app ⊤ θ = -(Scheme.Modules.Hom.app B.immersion.conormalObjIsoPullbackKer.inv ⊤
            (B.immersion.pullbackSections B.immersion.ker.sheaf ⊤ σ)) ∧
          dmConormalKernelInclusion i hX hF U.object w =
            dmConormalPulledBackFunction i hX hF (dmSectionPairPoint i hX hF a)
              (dmChartFunction T (B.immersion.ker.sheafι.app ⊤ σ)) ∧
          l.val.app (op U.object) v = dmConormalClass i hX hF U.object w := by
  intro U T B sm D pt a
  obtain ⟨ha,he,β,hβ,hab⟩ := coneSpecialization_chartPair hF hX sq cart
  refine ⟨he,?_⟩
  intro v θ s hs hθ
  let c : RelativeDifferentialChart (f := i) (hX := hF) (hY := hX) := ⟨U,T,a⟩
  let y : Pseudofunctor.CoGrothendieck (ofAlgSpace c.source.object.V).toSchPseudofunctor :=
    schemePointObject (T := c.source.U) (ofPresheafHom c.source.chart.inv.hom)
  let x := (Pseudofunctor.CoGrothendieck.map c.source.object.v).obj y
  let e₁ : x ⟶ B.u := 𝟙 B.u
  let e₂ := 𝟙 (schemePointObject B.t)
  let E : FiniteLocallyFreeSheaf c.source.U := N.pullback x
  let d := dualPullbackIsoOfIso (show c.source.U ⟶ B.u.base from e₁.base) (N.pullback B.u) E
    (stackFiniteLocallyFree_trans N e₁)
  have H : ∀ (j : V.U ⟶ W.U) [hj : AlgebraicGeometry.IsClosedImmersion j]
      (hj' : c.schemeMap = j) (r : E.dual.obj ⟶ j.conormal.obj),
      ∃ (σ : Γ(j.ker.sheaf, ⊤)) (w : (cotangentKernelInSourceRing.{1}
          (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.obj (op U.object)),
        r.app ⊤ θ = -(Scheme.Modules.Hom.app j.conormalObjIsoPullbackKer.inv ⊤
          (j.pullbackSections j.ker.sheaf ⊤ σ)) ∧
        dmConormalKernelInclusion i hX hF U.object w =
          dmConormalPulledBackFunction i hX hF (dmSectionPairPoint i hX hF a)
            (dmChartFunction T (j.ker.sheafι.app ⊤ σ)) ∧
        (∀ (pb : IsPullback j (show c.source.U ⟶ B.u.base from e₁.base) (show c.target.U ⟶ B.T from e₂.base) B.immersion),
          d.inv ≫ (Scheme.Modules.pullback (show c.source.U ⟶ B.u.base from e₁.base)).map (Q.map B sm) ≫
            @conormalCartesianMap B.u.base c.source.U B.T c.target.U B.immersion j e₁.base e₂.base B.closed hj pb = r →
          l.val.app (op U.object) v = dmConormalClass i hX hF U.object w) := by
    intro j hj hj' r
    subst j
    obtain ⟨σ,w,hσ,hw⟩ := coneSpecialization_chartKernel U T a c.schemeMap rfl (r.app ⊤ θ)
    refine ⟨σ,w,hσ,hw,?_⟩
    intro pb hr
    refine coneSpecialization_rightClass Q ε l hp c ha hj β hβ B sm e₁
      e₂ ?_ pb s θ σ w ?_ ?_ hw v hs
    · exact (congrArg (· ≫ B.arrow) ((CoGrothendieck.map i).map_id B.u)).trans
        ((Category.id_comp B.arrow).trans (hab.trans (congrArg (_ ≫ ·) (Category.comp_id _).symm)))
    · exact hθ
    · refine Eq.trans ?_ hσ
      refine congrArg (fun m : E.dual.obj ⟶ c.schemeMap.conormal.obj => m.app ⊤ θ) ?_
      exact hr
  obtain ⟨σ,w,hσ,hw,hl⟩ := H B.immersion he (Q.map B sm)
  have pb : IsPullback B.immersion (𝟙 V.U) (𝟙 W.U) B.immersion :=
    IsPullback.of_vert_isIso ⟨(Category.comp_id B.immersion).trans (Category.id_comp B.immersion).symm⟩
  refine ⟨σ,w,hσ,hw,hl pb ?_⟩
  have hn := Q.naturality B B sm sm (𝟙 B.u) (𝟙 (schemePointObject B.t)) (by simp) pb
  exact (congrArg (d.inv ≫ ·) hn).trans (d.inv_hom_id_assoc _)
end HodgeAtoms
