module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_presents
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.etale_normal_comparisons_hom_epi
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.terminal_chart_descent_hom_epi
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.terminal_etale_presentation.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.etale_chart_push.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.section_pair_point_square
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.stack_flf_chart_realization
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.etale_bundle_chart_transition
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.etale_realization_scheme_hom
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.smooth_chart_of_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.unique_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_etale_extension
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison_gen.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_converse
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_bundle_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.dm_etale_chart_map.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.marked_section_cotangent_line.etale_module_realization_invertible_aux
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.iso_isEtaleSpaceHom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso

import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.realization_section_eq
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.cartesian_terminal
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.conormal_pullback_change
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.section_pair_chart_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_presents.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.class_on_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change

import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_laws.api
/-!
# The conormal surjection of a map onto the conormal module
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option autoImplicit false

attribute [local instance] CategoryTheory.uliftCategory

open TauCeti.AlgebraicGeometry.Spaces
set_option backward.isDefEq.respectTransparency false

local notation3 (prettyPrint := false) "sp(" U "," p ")" =>
  (⟨_, show ULift (Discrete (_ ⟶ U)) from ⟨⟨p⟩⟩⟩ :
    (schemeStack U).toSchPseudofunctor.CoGrothendieck)
local notation3 (prettyPrint := false) "obj(" F "," U "," j "," h ")" =>
  (⟨AlgSpace.ofScheme.obj U, j, h⟩ : AlgebraicSpaceEtaleObject (F).toSchPseudofunctor)
local notation3 (prettyPrint := false) "evalInv(" X "," U "," s ")" =>
  (Pseudofunctor.CoGrothendieck.ι (X).toSchPseudofunctor U).map
    (((s).2.inv.as.app ⟨op U⟩).toNatTrans.app (ULift.up (Discrete.mk (𝟙 U))))
local notation3 (prettyPrint := false) "tot(" f ")" => Pseudofunctor.CoGrothendieck.map f


theorem exists_stackConormalSurjection_of_terminal_family {F X : StackInGroupoids.{u}}
    {i : StackInGroupoids.Hom F X} (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (hi : Stack.IsClosedImmersion i) (N : StackFiniteLocallyFreeModule F)
    (q : ∀ (c : RelativeDifferentialChart (f := i) (hX := hF) (hY := hX))
        (_ : IsDmCartesianChart c) [AlgebraicGeometry.IsClosedImmersion c.schemeMap],
        (N.pullback (etaleElemToCoGroth c.source.object (etaleChartInitElem c.source))).dual.obj ⟶
          c.schemeMap.conormal.obj)
    (hqepi : ∀ (c : RelativeDifferentialChart (f := i) (hX := hF) (hY := hX))
        (hc : IsDmCartesianChart c) [AlgebraicGeometry.IsClosedImmersion c.schemeMap],
        Epi (q c hc))
    (hqnat : ∀ (c' c : RelativeDifferentialChart (f := i) (hX := hF) (hY := hX))
      (hc' : IsDmCartesianChart c') (hc : IsDmCartesianChart c)
      [AlgebraicGeometry.IsClosedImmersion c'.schemeMap]
      [AlgebraicGeometry.IsClosedImmersion c.schemeMap]
      (f : c'.source.object ⟶ c.source.object) (r : c'.target.object ⟶ c.target.object)
      (_ : ((sectionPairFunctor i hX hF).map r).hom.app (op c'.source.object) c'.square =
        ((sectionPairFunctor i hX hF).obj c.target.object).obj.map f.op c.square)
      (a : etaleElemToCoGroth c'.source.object (etaleChartInitElem c'.source) ⟶
        etaleElemToCoGroth c.source.object (etaleChartInitElem c.source))
      (b : c'.target.U ⟶ c.target.U)
      (_ : etaleChartBaseArrow c'.source c.source f = a)
      (_ : dmEtaleChartMap (W := c.target) (W' := c'.target) r = b)
      (sq : IsPullback c'.schemeMap a.base b c.schemeMap),
      (Scheme.Modules.pullback a.base).map (q c hc) ≫ conormalCartesianMap sq =
        (dualPullbackIsoOfIso a.base _ _ (stackFiniteLocallyFree_trans N a)).hom ≫ (q c' hc')) :
    ∃ Q : StackConormalSurjection i N,
    ∀ (A : ClosedBaseChangeChart i) (ht : IsRepresentableWith (HoldsViaSome @Etale) A.t)
      (hs : IsRepresentableWith (HoldsViaSome @Smooth) A.t),
    ∃ (j : StackInGroupoids.Hom (schemeStack A.u.base) F)
      (hj : IsRepresentableWith (HoldsViaSome @Etale) j)
      (p : (sectionPairPresheaf i obj(X,A.T,A.t,ht) hX hF).obj (op obj(F,A.u.base,j,hj)))
      (k : sp(A.T, p.1.hom.app (op A.u.base) (𝟙 A.u.base)) ⟶ sp(A.T, 𝟙 A.T)),
      let c : RelativeDifferentialChart (f := i) (hX := hF) (hY := hX) :=
        ⟨⟨obj(F,A.u.base,j,hj), A.u.base, Iso.refl _⟩, ⟨obj(X,A.T,A.t,ht), A.T, Iso.refl _⟩, p⟩
      let δ : (tot(i)).obj (schemePointObject j) ⟶ schemePointObject A.t :=
        evalInv(X,A.u.base,p) ≫ (tot(A.t)).map k
      ∃ (hc : IsDmCartesianChart c) (_ : AlgebraicGeometry.IsClosedImmersion c.schemeMap)
        (m : A.u ⟶ schemePointObject j) (_ : (tot(i)).map m ≫ δ = A.arrow)
        (sm : IsPullback A.immersion m.base (𝟙 A.T) c.schemeMap),
        Q.map A hs = (dualPullbackIsoOfIso m.base _ _ (stackFiniteLocallyFree_trans N m)).inv ≫
          (Scheme.Modules.pullback m.base).map (q c hc) ≫ conormalCartesianMap sm := by
  -- Terminal étale presentations of all étale closed base changes.
  let I := {A : ClosedBaseChangeChart i // IsRepresentableWith (HoldsViaSome @Etale) A.t}
  have pres := fun A : I => exists_terminal_etale_presentation hF hX hi A.val A.property
  choose jA hjA pcA kA HA using pres
  let presc (A : I) : RelativeDifferentialChart (f := i) (hX := hF) (hY := hX) :=
    ⟨⟨⟨(TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme).obj A.val.u.base, jA A, hjA A⟩, A.val.u.base, Iso.refl _⟩,
      ⟨⟨(TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme).obj A.val.T, A.val.t, A.property⟩, A.val.T, Iso.refl _⟩, pcA A⟩
  let yA (A : I) := schemePointObject (jA A)
  let δA (A : I) : (Pseudofunctor.CoGrothendieck.map i).obj (yA A) ⟶ schemePointObject A.val.t :=
    (Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor A.val.u.base).map
      (((pcA A).2.inv.as.app ⟨op A.val.u.base⟩).toNatTrans.app
        (ULift.up (Discrete.mk (𝟙 A.val.u.base)))) ≫
      (Pseudofunctor.CoGrothendieck.map A.val.t).map (kA A)
  let hclA : ∀ A : I, AlgebraicGeometry.IsClosedImmersion (presc A).schemeMap := by
    intro A
    have hd : (presc A).schemeMap = A.val.immersion := (HA A).2.1
    rw [hd]
    infer_instance
  obtain ⟨Qdesc, hQnat, hQepi, hQform⟩ := descend_terminal_conormal_comparisons_hom_epi i N yA
    (fun A => (presc A).schemeMap) δA (fun A => (HA A).2.2.1) (fun A => (HA A).2.2.2)
    (fun A => q (presc A) (HA A).1) (fun A => hqepi (presc A) (HA A).1) (by
      intro B A a b comm sq
      obtain ⟨f, l, -, -, hf, hl⟩ :=
        exists_etaleChartBaseArrow_of_schemePoint (jA B) (jA A) (hjA B) (hjA A) a
      obtain ⟨r, m, -, hr, -, hm⟩ :=
        exists_etaleChartBaseArrow_of_schemePoint B.val.t A.val.t B.property A.property b
      refine hqnat (presc B) (presc A) (HA B).1 (HA A).1 f r ?_ a b.base hf hr sq
      refine sectionPair_square_of_point_arrows i hX hF (jA A) (jA B) A.val.t B.val.t
        (hjA A) (hjA B) A.property B.property (pcA A) (pcA B) (kA A) (kA B) f r l m ?_
      rw [hl, hm]
      exact comm)
  obtain ⟨Q, hQ⟩ := exists_stackConormalSurjection_of_etale hX hi N
    (fun A hA => Qdesc ⟨A, hA⟩) (fun A hA => hQepi ⟨A, hA⟩)
    (fun B A hB hA a b comm sq => hQnat ⟨B, hB⟩ ⟨A, hA⟩ a b comm sq)
  refine ⟨Q, ?_⟩
  intro B hBet hBs
  let C : I := ⟨B, hBet⟩
  obtain ⟨m, hm, -⟩ := (terminal_arrow_iff (δA C)).mp (HA C).2.2.2 B.u B.arrow
  have sm : IsPullback B.immersion m.base (𝟙 B.T) (presc C).schemeMap := by
    rw [← (HA C).2.2.1]
    exact (isPullback_of_terminal_arrows (δA C) (HA C).2.2.2 B.arrow B.cartesian
      (𝟙 _) m ((Category.comp_id _).trans hm.symm)).flip
  exact ⟨jA C, hjA C, pcA C, kA C, (HA C).1, hclA C, m, hm, sm,
    (hQ B hBet hBs).trans (hQform C m hm sm)⟩

theorem exists_stackConormalSurjection_of_chart_family {F X : StackInGroupoids.{u}}
    {i : StackInGroupoids.Hom F X} (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (hi : Stack.IsClosedImmersion i) (N : StackFiniteLocallyFreeModule F)
    (q : ∀ (c : RelativeDifferentialChart (f := i) (hX := hF) (hY := hX))
        (_ : IsDmCartesianChart c) [AlgebraicGeometry.IsClosedImmersion c.schemeMap],
        (N.pullback (etaleElemToCoGroth c.source.object (etaleChartInitElem c.source))).dual.obj ⟶
          c.schemeMap.conormal.obj)
    (hqepi : ∀ (c : RelativeDifferentialChart (f := i) (hX := hF) (hY := hX))
        (hc : IsDmCartesianChart c) [AlgebraicGeometry.IsClosedImmersion c.schemeMap],
        Epi (q c hc))
    (hqnat : ∀ (c' c : RelativeDifferentialChart (f := i) (hX := hF) (hY := hX))
      (hc' : IsDmCartesianChart c') (hc : IsDmCartesianChart c)
      [AlgebraicGeometry.IsClosedImmersion c'.schemeMap]
      [AlgebraicGeometry.IsClosedImmersion c.schemeMap]
      (f : c'.source.object ⟶ c.source.object) (r : c'.target.object ⟶ c.target.object)
      (_ : ((sectionPairFunctor i hX hF).map r).hom.app (op c'.source.object) c'.square =
        ((sectionPairFunctor i hX hF).obj c.target.object).obj.map f.op c.square)
      (a : etaleElemToCoGroth c'.source.object (etaleChartInitElem c'.source) ⟶
        etaleElemToCoGroth c.source.object (etaleChartInitElem c.source))
      (b : c'.target.U ⟶ c.target.U)
      (_ : etaleChartBaseArrow c'.source c.source f = a)
      (_ : dmEtaleChartMap (W := c.target) (W' := c'.target) r = b)
      (sq : IsPullback c'.schemeMap a.base b c.schemeMap),
      (Scheme.Modules.pullback a.base).map (q c hc) ≫ conormalCartesianMap sq =
        (dualPullbackIsoOfIso a.base _ _ (stackFiniteLocallyFree_trans N a)).hom ≫ (q c' hc')) :
    ∃ Q : StackConormalSurjection i N,
      ∀ (c : RelativeDifferentialChart (f := i) (hX := hF) (hY := hX)) (hc0 : IsDmCartesianChart c)
        (hc : AlgebraicGeometry.IsClosedImmersion c.schemeMap),
        let φ : StackInGroupoids.Hom (ofAlgSpace c.source.object.V) (ofAlgSpace c.target.object.V) :=
          HodgeAtoms.Stack.ofPresheafHom c.square.1.hom
        let y : Pseudofunctor.CoGrothendieck (ofAlgSpace c.source.object.V).toSchPseudofunctor :=
          schemePointObject (T := c.source.U) (ofPresheafHom c.source.chart.inv.hom)
        let y₂ : Pseudofunctor.CoGrothendieck (ofAlgSpace c.target.object.V).toSchPseudofunctor :=
          schemePointObject (T := c.target.U) (ofPresheafHom c.target.chart.inv.hom)
        let x := (Pseudofunctor.CoGrothendieck.map c.source.object.v).obj y
        ∀ (e : (Pseudofunctor.CoGrothendieck.map φ).obj y ⟶ y₂) (_ : e.base = c.schemeMap)
          (A : ClosedBaseChangeChart i) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t) (a : x ⟶ A.u)
          (b : (Pseudofunctor.CoGrothendieck.map c.target.object.v).obj (y₂) ⟶ schemePointObject A.t)
          (_ : (Pseudofunctor.CoGrothendieck.map i).map a ≫ A.arrow =
            squareCellComponent c.source.object.v i φ c.target.object.v c.square.2.symm y ≫
              (Pseudofunctor.CoGrothendieck.map c.target.object.v).map e ≫ b)
          (sq : IsPullback c.schemeMap (show c.source.U ⟶ A.u.base from a.base)
            (show c.target.U ⟶ A.T from b.base) A.immersion),
          let E : FiniteLocallyFreeSheaf c.source.U := N.pullback x
          let qc : E.dual.obj ⟶ c.schemeMap.conormal.obj :=
            (dualPullbackIsoOfIso (show c.source.U ⟶ A.u.base from a.base) (N.pullback A.u) E
              (stackFiniteLocallyFree_trans N a)).inv ≫
              (Scheme.Modules.pullback (show c.source.U ⟶ A.u.base from a.base)).map (Q.map A hA) ≫
              @conormalCartesianMap A.u.base c.source.U A.T c.target.U A.immersion c.schemeMap
                a.base b.base A.closed hc sq
          qc = q c hc0 := by
  obtain ⟨Q, hQ⟩ := exists_stackConormalSurjection_of_terminal_family hF hX hi N q hqepi hqnat
  refine ⟨Q, ?_⟩
  intro c0 hc0 hclosed φ y0 y2 x e he A hA a b hab sq E qc
  let t : StackInGroupoids.Hom (schemeStack c0.target.U) X :=
    (ofPresheafHom c0.target.chart.inv.hom).vcomp c0.target.object.v
  let δ : (Pseudofunctor.CoGrothendieck.map i).obj x ⟶ schemePointObject t :=
    squareCellComponent c0.source.object.v i φ c0.target.object.v c0.square.2.symm y0 ≫
      (Pseudofunctor.CoGrothendieck.map c0.target.object.v).map e
  have hd : δ.base = c0.schemeMap := by
    change 𝟙 c0.source.U ≫ (show c0.source.U ⟶ c0.target.U from e.base) = _
    exact (Category.id_comp _).trans he
  have sqB : IsPullback (show x.base ⟶ c0.target.U from δ.base) a.base b.base A.immersion := by
    rw [hd]
    exact sq
  have hcl : AlgebraicGeometry.IsClosedImmersion (show x.base ⟶ c0.target.U from δ.base) := by
    rw [hd]
    exact hclosed
  let B : ClosedBaseChangeChart i :=
    ⟨_, t, x, δ, hcl, isTerminal_of_cartesian_base hi δ A a b sqB⟩
  have hBet : IsRepresentableWith (HoldsViaSome @Etale) B.t :=
    compositionRepresentableEtale _ _
      ((isEtaleSpaceHom_iff _).mp (iso_isEtaleSpaceHom c0.target.chart.symm))
      c0.target.object.isEtale
  have hBs : IsRepresentableWith (HoldsViaSome @Smooth) B.t := by
    refine ⟨hBet.1, hBet.2.1, fun S u => ?_⟩
    obtain ⟨R, π, hπ⟩ := hBet.2.2 S u
    have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
    exact ⟨R, π, inferInstance⟩
  obtain ⟨j, hj, pc, k, hc, hclosedC, m, hm, sm, hval⟩ := hQ B hBet hBs
  let C : RelativeDifferentialChart (f := i) (hX := hF) (hY := hX) :=
    ⟨⟨obj(F,B.u.base,j,hj), B.u.base, Iso.refl _⟩, ⟨obj(X,B.T,B.t,hBet), B.T, Iso.refl _⟩, pc⟩
  have : AlgebraicGeometry.IsClosedImmersion C.schemeMap := hclosedC
  have hd' : B.immersion = c0.schemeMap := hd
  have sm' : IsPullback c0.schemeMap m.base (𝟙 B.T) C.schemeMap := by
    rw [← hd']
    exact sm
  have comm : (Pseudofunctor.CoGrothendieck.map i).map a ≫ A.arrow = B.arrow ≫ b :=
    hab.trans (Category.assoc _ _ _).symm
  have hsource : IsRepresentableWith (HoldsViaSome @Etale)
      ((ofPresheafHom c0.source.chart.inv.hom).vcomp c0.source.object.v) :=
    compositionRepresentableEtale _ _
      ((isEtaleSpaceHom_iff _).mp (iso_isEtaleSpaceHom c0.source.chart.symm))
      c0.source.object.isEtale
  obtain ⟨f, l, _, hf, hl⟩ := exists_etaleChartBaseArrow_of_chartPoint
    c0.source j hsource hj m
  obtain ⟨r, n, hr, _, hn⟩ := exists_etaleChartBaseArrow_of_chartPoint
    c0.target B.t hBet hBet (𝟙 (schemePointObject B.t))
  have hnq := hqnat c0 C hc0 hc f r (by
    refine sectionPair_square_of_chart_arrows i hX hF j c0.source B.t c0.target
      hj hsource hBet pc c0.square k e f r l n ?_
    rw [hl, hn]
    have cell : squareCellComponent c0.source.object.v i φ c0.target.object.v c0.square.2.symm y0 =
        (Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor y0.base).map
          ((c0.square.2.inv.as.app ⟨op y0.base⟩).toNatTrans.app y0.fiber) :=
      (Category.id_comp _).trans ((Category.comp_id _).trans
        (totalModificationComponent_hom c0.square.2.symm y0))
    have hh := hm.trans (Category.comp_id δ).symm
    unfold δ at hh
    rw [cell] at hh
    exact hh) m (𝟙 B.T) hf hr sm'
  exact (conormal_pullback_change Q B A hBs hA a b comm m (q C hc) sm
    hval hd' sq sm').trans
      ((Iso.inv_comp_eq _).mpr hnq)

/-- Every epimorphism from the étale module of the dual of a finite locally free module onto the conormal
module of a closed immersion of Deligne–Mumford stacks is presented by a conormal surjection. -/
theorem exists_conormalSurjection_presents {F X : StackInGroupoids.{u}}
    {i : StackInGroupoids.Hom F X} (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (hi : Stack.IsClosedImmersion i) (N : StackFiniteLocallyFreeModule F)
    (p : (SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N)) ⟶
        dmConormalModule i hX hF) (_ : Epi p) :
    ∃ Q : StackConormalSurjection i N, ConormalSurjectionPresents Q p := by
  simp only [conormalSurjectionPresents_iff]
  revert p
  rw [structureSheafComparison_eq_gen]
  intro p' hp'
  obtain ⟨q, hqepi, hqform, hqnat⟩ := exists_etale_normal_comparisons_hom_epi hF hX hi N p'
  obtain ⟨Q, hQ⟩ := exists_stackConormalSurjection_of_chart_family hF hX hi N q hqepi hqnat
  refine ⟨Q, ?_⟩
  intro c0 hc0 hclosed e he A hA a b hab sq s z σ w h1 h2 h3
  let D := stackFiniteLocallyFree_dual N
  have hqcEq := hQ c0 hc0 hclosed e he A hA a b hab sq
  let ec0 := (existsUnique_isDmConormalChartComparison hi c0 hc0).exists.choose
  have hec0 : IsDmConormalChartComparison c0 ec0 :=
    (existsUnique_isDmConormalChartComparison hi c0 hc0).exists.choose_spec
  refine stackFLF_chartRealizationIso_restriction_eq hF D c0.source c0.schemeMap.conormal.obj
    (conormalSheaf_isQuasicoherent c0.schemeMap) (dmConormalModule i hX hF) p' ec0 s
    (dmConormalClass i hX hF c0.source.object w) z h1 ?_
  let T := openChartObj c0.source.object.V c0.source.U c0.source.chart ⊤
  have heval := hec0.app_dmConormalClass c0 T σ w h3
  have hh := hqcEq.trans (hqform c0 hc0)
  exact heval.trans (congrArg (fun v => ULift.up ((dmChartMap c0 T).pullbackSections
    c0.schemeMap.conormal.obj ⊤ v))
    (h2.symm.trans (congrArg (fun ψ => Scheme.Modules.Hom.app ψ ⊤ z) hh)))

end HodgeAtoms
