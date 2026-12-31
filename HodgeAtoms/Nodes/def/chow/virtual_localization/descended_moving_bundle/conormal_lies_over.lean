module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_presents
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.dual_pullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmConormalDifferential
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.lies_over.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_presents.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_values
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.is_dm_conormal_differential.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.composition
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.chart_point_factor
import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.restriction.chart_exists
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.smooth_chart_of_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_module_cell_map
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_trans_pullback
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.RelativeDifferentialChart
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.schemeMap
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.lies_over_chart
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.lies_over_pullback
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.graph_zero
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module.api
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

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Pt[" k "]" => Spec (CommRingCat.of k)
local notation "Base[" k "]" => (⟨schemeStack Pt[k], 𝟙 (schemeStack Pt[k]).toSchPseudofunctor⟩ :
  StackOver Pt[k])
local notation "Triv[" T ", " F "]" => trivialCoherentAction (yonedaGrp.obj T) (F).val
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b


/-- On the identity object the chart restrictions of the dual of a pullback
and of the pullback of the dual have the same value. -/
theorem dualPullbackIso_identitySection {F F' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom F F') (N : StackFiniteLocallyFreeModule F')
    (x : F.toSchPseudofunctor.CoGrothendieck)
    (s : (stackFiniteLocallyFree_pullback g (stackFiniteLocallyFree_dual N)).carrier.val.obj (op x)) :
    ((stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback g N)).pullbackIso x).hom.app
      (op (Over.mk (𝟙 x))) s =
    ((stackFiniteLocallyFree_pullback g (stackFiniteLocallyFree_dual N)).pullbackIso x).hom.app
      (op (Over.mk (𝟙 x))) s := by
  let y := (CoGrothendieck.map g).obj x
  let k := (CoGrothendieck.map g).map (𝟙 x)
  change ((FiniteLocallyFreeSheaf.pullbackDualIso (𝟙 x.base)
        ((stackFiniteLocallyFree_pullback g N).pullback x) ≪≫
      (FiniteLocallyFreeSheaf.dualFunctor.mapIso
        (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_pullback g N) (𝟙 x)).op).symm).inv.hom ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 x.base)
        ((stackFiniteLocallyFree_pullback g N).pullback x).dual)).app ⊤ s =
    ((FiniteLocallyFreeSheaf.pullbackDualIso k.base (N.pullback y) ≪≫
      (FiniteLocallyFreeSheaf.dualFunctor.mapIso
        (stackFiniteLocallyFree_trans N k).op).symm).inv.hom ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj k.base (N.pullback y).dual)).app ⊤ s
  rw [stackFiniteLocallyFree_trans_pullback]
  rfl

/-- Applying the inverse étale comparison to the transported family of
sections recovers the original section before applying any module map. -/
theorem dualPullbackEtaleIso_cancel_section {F F' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom F F') (N : StackFiniteLocallyFreeModule F')
    (V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor)
    {P : DifferentialStackModules F}
    (p : (SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g
        (stackFiniteLocallyFree_dual N))) ⟶ P)
    (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor
      (stackFiniteLocallyFree_pullback g (stackFiniteLocallyFree_dual N)).carrier V)) :
    let s₀ := ((stackFiniteLocallyFree_toEtalePresheafMap (dualPullbackIso g N).hom).app (op V)).hom s
    p.val.app (op V) (stackFiniteLocallyFree_toEtaleSection
      (stackFiniteLocallyFree_pullback g (stackFiniteLocallyFree_dual N)) (op V) s) =
    ((dualPullbackEtaleIso g N).inv ≫ p).val.app (op V)
      (stackFiniteLocallyFree_toEtaleSection (stackFiniteLocallyFree_dual
        (stackFiniteLocallyFree_pullback g N)) (op V) s₀) := by
  intro s₀
  let D := stackFiniteLocallyFree_pullback g (stackFiniteLocallyFree_dual N)
  have hsec : (dualPullbackEtaleIso g N).hom.val.app (op V)
      (stackFiniteLocallyFree_toEtaleSection D (op V) s) =
      stackFiniteLocallyFree_toEtaleSection (stackFiniteLocallyFree_dual
        (stackFiniteLocallyFree_pullback g N)) (op V) s₀ := by
    rw [dualPullbackEtaleIso_hom]
    exact stackFiniteLocallyFree_toEtaleMap_section (dualPullbackIso g N).hom (op V) s s₀
      (fun j => (stackFiniteLocallyFree_toEtalePresheafMap_app_apply
        (dualPullbackIso g N).hom (op V) s j).symm)
  rw [← hsec]
  have h := (dualPullbackEtaleIso g N).hom_inv_id_assoc p
  exact (congrArg (fun k => k.val.app (op V) (stackFiniteLocallyFree_toEtaleSection D (op V) s)) h).symm

set_option maxRecDepth 8192 in
/-- Let `Q₀` present the map `ε ≫ q` onto the conormal module of `i` and let `Q` be a conormal surjection
of `f` whose pullback along the atlases is `Q₀`. Then `Q` lies over `q` followed by the conormal
differential. -/
theorem conormalSurjectionLiesOver_of_presents {F F' X X' : StackInGroupoids.{u}} {tF : StackInGroupoids.Hom F F'}
    {tX : StackInGroupoids.Hom X X'} {i : StackInGroupoids.Hom F X} {f : StackInGroupoids.Hom F' X'}
    {hF : IsDeligneMumford F} {hX : IsDeligneMumford X} (hi : Stack.IsClosedImmersion i)
    {S : Scheme.{u}} (toBaseX : StackInGroupoids.Hom X (schemeStack S)) (κ : Cell(F, X'; tF.vcomp f, i.vcomp tX))
    {N : StackFiniteLocallyFreeModule F'}
    {Q₀ : StackConormalSurjection i (stackFiniteLocallyFree_pullback tF N)}
    {Q : StackConormalSurjection f N} {M : DifferentialStackModules F}
    (ε : (SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
      (stackFiniteLocallyFree_toEtale
        (stackFiniteLocallyFree_pullback tF (stackFiniteLocallyFree_dual N))) ≅ M)
    (q : M ⟶ dmConormalModule i hX hF)
    (h₀ : ConormalSurjectionPresents (hF := hF) (hX := hX) Q₀
      ((dualPullbackEtaleIso tF N).inv ≫ ε.hom ≫ q))
    (smooth : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X), IsRepresentableWith (HoldsViaSome @Smooth) t →
      IsRepresentableWith (HoldsViaSome @Smooth) (t.vcomp tX))
    (h : ∀ (B : ClosedBaseChangeChart i) (hB : IsRepresentableWith (HoldsViaSome @Smooth) B.t)
        (A : ClosedBaseChangeChart f) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t)
        (a : (Pseudofunctor.CoGrothendieck.map tF).obj B.u ⟶ A.u)
        (b : (Pseudofunctor.CoGrothendieck.map tX).obj (schemePointObject B.t) ⟶ schemePointObject A.t)
        (_ : (Pseudofunctor.CoGrothendieck.map f).map a ≫ A.arrow =
          squareCellComponent tF f i tX κ B.u ≫ (Pseudofunctor.CoGrothendieck.map tX).map B.arrow ≫ b)
        (sq : IsPullback B.immersion (show B.u.base ⟶ A.u.base from a.base)
          (show B.T ⟶ A.T from b.base) A.immersion),
        Q₀.map B hB =
          (dualPullbackIsoOfIso (show B.u.base ⟶ A.u.base from a.base) (N.pullback A.u)
            ((stackFiniteLocallyFree_pullback tF N).pullback B.u)
            (stackFiniteLocallyFree_trans N a)).inv ≫
          (Scheme.Modules.pullback (show B.u.base ⟶ A.u.base from a.base)).map (Q.map A hA) ≫
            conormalCartesianMap sq) :
    ConormalSurjectionLiesOver (i := i) (hF := hF) (hX := hX) tF tX Q toBaseX ε
      (q ≫ dmConormalDifferential hF hX (schemeStack_isDeligneMumford S) i toBaseX) := by
  rw [conormalSurjectionPresents_iff] at h₀
  refine (conormalSurjectionLiesOver_iff Q toBaseX ε
    (q ≫ dmConormalDifferential hF hX (schemeStack_isDeligneMumford S) i toBaseX)).2
    ⟨κ, fun c hc_cart hc => ?_⟩
  intro φ₀ y₀ x₀ e he A hA a b hab sq D₀ E₀ qc₀ I₀ Ω₀ s z σ hs₁ hs₂
  obtain ⟨B, hB, a₀, b₀hom, inv, aB, bB, hcompat0, hsq0, hcompatB, hsqB, ha₀b₀, hh, hρeq⟩ :=
    conormalLiesOver_chartData hi κ c hc_cart hc e he A hA a b hab sq
  have hBval := h B hB A hA aB bB hcompatB hsqB
  -- The section `s₀` of the dual of the pullback corresponding to `s`.
  let δ := (dualPullbackIso tF N).hom
  let s₀ := ((stackFiniteLocallyFree_toEtalePresheafMap δ).app (op c.source.object)).hom s
  have hs₀ (j : c.source.object.V.obj.Elements) :
      (δ.val.app (op (etaleElemToCoGroth c.source.object j))).hom (s.1 j) = s₀.1 j :=
    (stackFiniteLocallyFree_toEtalePresheafMap_app_apply δ (op c.source.object) s j).symm
  have hs₀1 (j : c.source.object.V.obj.Elements) : s₀.1 j = s.1 j :=
    (hs₀ j).symm.trans (dualPullbackIso_hom_app tF N _ _)
  -- The kernel element attached to `σ`.
  obtain ⟨w, hw⟩ : ∃ w : (cotangentKernelInSourceRing.{u + 1}
        (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.obj
        (op c.source.object),
      dmConormalKernelInclusion i hX hF c.source.object w =
        dmConormalPulledBackFunction i hX hF (dmSectionPairPoint i hX hF c.square)
          (dmChartFunction c.target (c.schemeMap.ker.sheafι.app ⊤ σ)) := by
    have hz : c.schemeMap.appTop (c.schemeMap.ker.sheafι.app ⊤ σ) = 0 :=
      (Scheme.Hom.mem_ker_sections_iff c.schemeMap).mp (c.schemeMap.ker.sheafι_app_mem ⊤ σ)
    have hk := (dmConormalPulledBackFunction_mem_ker_iff (i := i) (hX := hX) (hF := hF)
      c.source c.target c.square (c.schemeMap.ker.sheafι.app ⊤ σ)).mpr hz
    obtain ⟨j,hj,hr⟩ := dmConormalKernelInclusion_spec i hX hF
    obtain ⟨w,hw⟩ := (hr (op c.source.object)).2.2 _ hk
    exact ⟨w,(hj _ _).symm.trans hw⟩
  have hpres := h₀ c hc_cart hc e he B hB a₀ b₀hom hcompat0 hsq0 s₀ z σ w
  have eq1 := dualPullbackIso_identitySection tF N x₀ (s.1 (Functor.elementsMk _ (op c.source.U) (c.source.chart.inv.hom.app (op c.source.U) (𝟙 c.source.U))))
  have eq2 := conormalLiesOver_qc_app (Q := Q) (Q₀ := Q₀) c hc B hB A hA a₀ aB bB hsqB
    hBval a b hh b₀hom.base hsq0 sq hρeq z σ
  have hPres := hpres (by rw [hs₀1]; exact eq1.trans hs₁) (eq2 hs₂) hw
  have hqeq : q.val.app (op c.source.object)
      (ε.hom.val.app (op c.source.object)
        (stackFiniteLocallyFree_toEtaleSection
          (stackFiniteLocallyFree_pullback tF (stackFiniteLocallyFree_dual N))
          (op c.source.object) s)) =
      dmConormalClass i hX hF c.source.object w := by
    have heq := dualPullbackEtaleIso_cancel_section tF N c.source.object (ε.hom ≫ q) s
    exact heq.trans hPres
  have hdiff := IsDmConormalDifferential.app_dmConormalClass
    (dmConormalDifferential_spec hF hX (schemeStack_isDeligneMumford S) i toBaseX)
    c.target.object c.source.object (dmSectionPairPoint i hX hF c.square)
    (dmChartFunction c.target (c.schemeMap.ker.sheafι.app ⊤ σ)) w hw
  have hcomp : (q ≫ dmConormalDifferential hF hX (schemeStack_isDeligneMumford S) i
        toBaseX).val.app (op c.source.object)
      (ε.hom.val.app (op c.source.object)
        (stackFiniteLocallyFree_toEtaleSection
          (stackFiniteLocallyFree_pullback tF (stackFiniteLocallyFree_dual N))
          (op c.source.object) s)) =
      (dmConormalDifferential hF hX (schemeStack_isDeligneMumford S) i toBaseX).val.app
        (op c.source.object)
        (q.val.app (op c.source.object)
          (ε.hom.val.app (op c.source.object)
            (stackFiniteLocallyFree_toEtaleSection
              (stackFiniteLocallyFree_pullback tF (stackFiniteLocallyFree_dual N))
              (op c.source.object) s))) := rfl
  rw [hcomp, hqeq]
  exact hdiff

end HodgeAtoms
