module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_charts_transition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_charts_transition_rest
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_charts_transition_delta
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_charts_transition_tail
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_charts.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_dual_real_isIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.realization_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.two_term_sheaf_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor_map_complex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_dual_of_bounded_finite_locally_free
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed_public.derivedSheafMonoidalClosed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma_generic
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Sites.CoversTop.Basic
import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.IteratedSlice
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.UnitFinitePresentationSite
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FiniteTypeKernel
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFreeOfCoversTop
import StacksFrontier.CategoryTheory.Sites.Cohomology.PseudoCoherent.LocalNature
import StacksFrontier.CategoryTheory.Sites.Cohomology.Localization.KInjectiveRestrictionAlongOverMap
import StacksFrontier.CategoryTheory.Sites.Modules.Colimits
import StacksFrontier.CategoryTheory.Sites.Localization.SheavesOverTerminal
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FinitePresentation
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Quasicoherent.FinitePresentationDescent
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Free
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocalOnCover.Quasicoherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_slice_free_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_ringed_scheme_site
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma.termwise_pullback

public noncomputable section


open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

/-- Component of the bridging isomorphism between the two internal-hom-into-
the-unit functors for two monoidal closed structures: the uniqueness
isomorphism of right adjoints to tensoring, evaluated at the unit. -/
def monoidalClosedIhomFlipUnitComponent {C : Type*} [Category* C] [MonoidalCategory C]
    (c₁ c₂ : MonoidalClosed C) (X : Cᵒᵖ) :
    ((@MonoidalClosed.internalHom C _ _ c₁).flip.obj (𝟙_ C)).obj X ≅
      ((@MonoidalClosed.internalHom C _ _ c₂).flip.obj (𝟙_ C)).obj X := by
  letI := c₁
  exact ((ihom.adjunction X.unop).rightAdjointUniq
    (letI := c₂; ihom.adjunction X.unop)).app (𝟙_ C)

/-- Naturality of the bridging components between two monoidal closed
structures on the same monoidal category. -/
@[blueprint "monoidal_closed_ihom_flip_unit_natural"]
theorem monoidalClosedIhomFlipUnitComponent_natural {C : Type*} [Category* C]
    [MonoidalCategory C] (c₁ c₂ : MonoidalClosed C) {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    ((@MonoidalClosed.internalHom C _ _ c₁).flip.obj (𝟙_ C)).map f ≫
        (monoidalClosedIhomFlipUnitComponent c₁ c₂ Y).hom =
      (monoidalClosedIhomFlipUnitComponent c₁ c₂ X).hom ≫
        ((@MonoidalClosed.internalHom C _ _ c₂).flip.obj (𝟙_ C)).map f :=
  bridge_abs f.unop
    ((@ihom.ev C _ _ X.unop (c₁.closed _)).app (𝟙_ C))
    ((@ihom.ev C _ _ Y.unop (c₁.closed _)).app (𝟙_ C))
    ((@ihom.ev C _ _ X.unop (c₂.closed _)).app (𝟙_ C))
    ((@ihom.ev C _ _ Y.unop (c₂.closed _)).app (𝟙_ C)) _ _ _ _
    (fun u v h => @ihom_ext C _ _ c₂ _ _ _ u v h)
    (@MonoidalClosed.id_tensor_pre_app_comp_ev C _ _ _ _ (c₁.closed _) (c₁.closed _) f.unop (𝟙_ C))
    (@MonoidalClosed.id_tensor_pre_app_comp_ev C _ _ _ _ (c₂.closed _) (c₂.closed _) f.unop (𝟙_ C))
    (Adjunction.rightAdjointUniq_hom_app_counit
      (@ihom.adjunction C _ _ X.unop (c₁.closed _)) (@ihom.adjunction C _ _ X.unop (c₂.closed _))
      (𝟙_ C))
    (Adjunction.rightAdjointUniq_hom_app_counit
      (@ihom.adjunction C _ _ Y.unop (c₁.closed _)) (@ihom.adjunction C _ _ Y.unop (c₂.closed _))
      (𝟙_ C))

/-- Bridging natural isomorphism between the internal-hom-into-the-unit
functors for two monoidal closed structures on the same monoidal category:
both are right adjoints to tensoring with the given object, hence canonically
isomorphic. -/
def monoidalClosedIhomFlipUnitIsoChange {C : Type*} [Category* C] [MonoidalCategory C]
    (c₁ c₂ : MonoidalClosed C) :
    (@MonoidalClosed.internalHom C _ _ c₁).flip.obj (𝟙_ C) ≅
      (@MonoidalClosed.internalHom C _ _ c₂).flip.obj (𝟙_ C) :=
  NatIso.ofComponents (monoidalClosedIhomFlipUnitComponent c₁ c₂)
    (fun f => monoidalClosedIhomFlipUnitComponent_natural c₁ c₂ f)

variable {S : Scheme.{0}} {F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1}}
  {hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)}
  {hStk : F.IsStack (Scheme.fppfTopology.over S)}
  {site : @StackBigFlatSite S F (fun T => hF (op T))}
  {hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X}

set_option backward.isDefEq.respectTransparency false in
/-- The flat realization of a finite locally free sheaf on a chart scheme is
finite locally free over the flat slice ring. -/
@[blueprint "realization_isFiniteLocallyFree"]
theorem realization_isFiniteLocallyFree (Z : thetaCharts (F := F))
    (M : FiniteLocallyFreeSheaf (thetaV Z)) :
    SheafOfModules.isFiniteLocallyFree (ringCatSheaf (thetaRFl (site := site) Z))
      ((thetaPFl (site := site) Z).obj M) := by
  let V0 := thetaV Z
  let U := (thetaQ (F := F)).obj Z
  let J0 := (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
    site.siteTopology
  let Tbase := ringCatSheaf (thetaT (F := F) (site := site))
  let Rring := ringCatSheaf (thetaRFl (site := site) Z)
  haveI : ∀ V' : AsSmall.{1} F.CoGrothendieck,
      HasSheafify (J0.over V') AddCommGrpCat.{1} :=
    fun V' => Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  haveI : ∀ (V' : AsSmall.{1} F.CoGrothendieck) (W' : Over V'),
      HasSheafify ((J0.over V').over W') AddCommGrpCat.{1} :=
    fun V' W' => Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  haveI : ∀ (V' : AsSmall.{1} F.CoGrothendieck) (W' : Over V') (Z' : Over W'),
      HasSheafify (((J0.over V').over W').over Z') AddCommGrpCat.{1} :=
    fun V' W' Z' => Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  -- A trivializing open and rank for each point of the chart scheme.
  have hdata : ∀ x : V0, ∃ (A : V0.Opens) (_ : x ∈ A) (n : ℕ),
      Nonempty ((FiniteLocallyFreeSheaf.pullback A.ι).obj M ≅
        (FiniteLocallyFreeSheaf.pullback A.ι).obj (FiniteLocallyFreeSheaf.free V0 (Fin n))) := by
    intro x
    obtain ⟨A, hxA, σ, hσπ, hσfin⟩ := FiniteLocallyFreeSheaf.exists_generatingSections M x
    haveI : IsIso σ.π := hσπ
    haveI : Finite σ.I := hσfin
    obtain ⟨n, ⟨en⟩⟩ := Finite.exists_equiv_fin σ.I
    let eOver : M.obj.over A ≅ SheafOfModules.free (Fin n) :=
      (asIso σ.π).symm ≪≫ SheafOfModules.freeCongr en
    let eRestrict := Scheme.Modules.restrictIsoFreeOfOverIsoFree M.obj A eOver
    let ePullA : (Scheme.Modules.pullback A.ι).obj M.obj ≅ SheafOfModules.free (Fin n) :=
      ((Scheme.Modules.restrictFunctorIsoPullback A.ι).app M.obj).symm ≪≫ eRestrict
    let eA : (FiniteLocallyFreeSheaf.pullback A.ι).obj M ≅
        FiniteLocallyFreeSheaf.free A.toScheme (Fin n) :=
      ObjectProperty.isoMk _
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj A.ι M) ≪≫ ePullA ≪≫
          eqToIso (FiniteLocallyFreeSheaf.free_obj A.toScheme (Fin n)).symm)
    exact ⟨A, hxA, n, ⟨eA ≪≫ (FiniteLocallyFreeSheaf.pullbackFreeIso A.ι (Fin n)).symm⟩⟩
  choose A hxA n e using hdata
  -- The cartesian lifts of the trivializing-open inclusions.
  let U₀ := (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).obj U
  let j : ∀ x : V0, Over.mk ((A x).ι ≫ U₀.base.hom) ⟶ U₀.base :=
    fun x => Over.homMk (A x).ι rfl
  let Zx : ∀ x : V0, AsSmall.{1} F.CoGrothendieck :=
    fun x => AsSmall.up.obj (Pseudofunctor.CoGrothendieck.domainCartesianLift U₀.fiber (j x))
  let c : ∀ x : V0, Zx x ⟶ U :=
    fun x => AsSmall.up.map (Pseudofunctor.CoGrothendieck.cartesianLift U₀.fiber (j x))
  have hcx_map : ∀ x : V0,
      ((((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
          Pseudofunctor.CoGrothendieck.forget F).map (c x)).left) = (A x).ι := by
    intro x
    dsimp only [c, j]
    simp only [Functor.comp_map, AsSmall.down_map, AsSmall.up_map_down,
      Pseudofunctor.CoGrothendieck.forget_map, Over.homMk_left]
  haveI : ∀ x : V0, Limits.HasFiniteBiproducts (SheafOfModules.{1}
      (ringCatSheaf ((thetaT (F := F) (site := site)).over (Zx x)))) :=
    fun _ => TauCeti.SheafOfModules.hasFiniteBiproducts _
  haveI : ∀ x : V0, Limits.HasFiniteBiproducts (SheafOfModules.{1}
      (Rring.over (Over.mk (c x)))) :=
    fun _ => TauCeti.SheafOfModules.hasFiniteBiproducts _
  -- Freeness of each member, via the restriction to an open of the chart scheme.
  have hlocal : ∀ x : V0, Nonempty
      ((SheafOfModules.overFunctor (ringCatSheaf (thetaRFl (site := site) Z))
          (Over.mk (c x))).obj ((thetaPFl (site := site) Z).obj M) ≅
        SheafOfModules.free
          (R := (ringCatSheaf (thetaRFl (site := site) Z)).over (Over.mk (c x)))
          (ULift.{1} (Fin (n x)))) := by
    intro x
    obtain ⟨e0⟩ := e x
    have e0' : (FiniteLocallyFreeSheaf.pullback
          ((((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
            Pseudofunctor.CoGrothendieck.forget F).map (c x)).left)).obj M ≅
        (FiniteLocallyFreeSheaf.pullback
          ((((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
            Pseudofunctor.CoGrothendieck.forget F).map (c x)).left)).obj
          (FiniteLocallyFreeSheaf.free V0 (Fin (n x))) := by
      rw [hcx_map x]
      exact e0
    have hmap_x : Nonempty
        ((SheafOfModules.overMap Tbase (c x)).obj
            ((thetaPFl (site := site) Z).obj M) ≅
          ⨁ fun _ : Fin (n x) => SheafOfModules.unit
            (ringCatSheaf ((thetaT (F := F) (site := site)).over (Zx x)))) := by
      obtain ⟨bc, -⟩ := flatSlice_vectorModuleBaseChange F site (c x)
      obtain ⟨eF⟩ := chartSlice_free_iso F site (U := Zx x) (n x)
      exact ⟨(bc.app M).symm ≪≫
        (FiniteLocallyFreeSheaf.toQuasicoherent
            ((((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
              Pseudofunctor.CoGrothendieck.forget F).obj (Zx x)).left) ⋙
          (flatSlice_vectorModuleRealizationBundle F site (Zx x)).functor).mapIso
          (e0' ≪≫ FiniteLocallyFreeSheaf.pullbackFreeIso _ _) ≪≫ eF⟩
    obtain ⟨e_flat⟩ := hmap_x
    let Fsl := Stacks.SheafOfModules.sliceBackward Tbase (c x)
    haveI : Fsl.Additive := Stacks.SheafOfModules.sliceBackward_additive Tbase (c x)
    haveI : Limits.PreservesFiniteBiproducts Fsl := Fsl.preservesFiniteBiproductsOfAdditive
    obtain ⟨eE⟩ : Nonempty
        (Fsl.obj (SheafOfModules.free
            (R := Rring.over (Over.mk (c x)))
            (ULift.{1} (Fin (n x)))) ≅
          ⨁ fun _ : Fin (n x) => SheafOfModules.unit
            (ringCatSheaf ((thetaT (F := F) (site := site)).over (Zx x)))) := by
      let hco := SheafOfModules.isColimitFreeCofan
        (R := Rring.over (Over.mk (c x))) (ULift.{1} (Fin (n x)))
      let hbi := Limits.biproduct.isColimit
        (fun _ : ULift.{1} (Fin (n x)) =>
          SheafOfModules.unit (R := Rring.over (Over.mk (c x))))
      exact ⟨Fsl.mapIso (hco.coconePointUniqueUpToIso hbi) ≪≫
        Fsl.mapBiproduct (fun _ : ULift.{1} (Fin (n x)) =>
          SheafOfModules.unit (R := Rring.over (Over.mk (c x)))) ≪≫
        Limits.biproduct.whiskerEquiv Equiv.ulift
          (fun _ : ULift.{1} (Fin (n x)) =>
            (Stacks.SheafOfModules.sliceBackwardUnitIso (R := Tbase) (c x)).symm)⟩
    exact ⟨(Stacks.Cohomology.Localization.iteratedSliceModulesEquivalence
      J0 Tbase (c x)).inverse.preimageIso
        ((Stacks.SheafOfModules.sliceBackwardIso Tbase (c x)).app
            ((thetaPFl (site := site) Z).obj M) ≪≫ e_flat ≪≫ eE.symm)⟩
  -- The chart-scheme opens cover, so the slice family covers the terminal slice object.
  have hcov : (J0.over U).CoversTop (fun x : V0 => Over.mk (c x)) := by
    set q : AsSmall.{1} F.CoGrothendieck ⥤ F.CoGrothendieck := AsSmall.down with hqdef
    set Q : AsSmall.{1} F.CoGrothendieck ⥤ Over S :=
      q ⋙ Pseudofunctor.CoGrothendieck.forget F with hQdef
    set V : Scheme.{0} := ((q.obj U).base).left with hVdef
    set p' : Over (q.obj U) ⥤ Over V :=
      Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙
        Over.iteratedSliceForward (q.obj U).base with hp'def
    set Φ : Over U ⥤ Over V := Over.post q ⋙ p' with hΦdef
    haveI : q.IsEquivalence := AsSmall.equiv.symm.isEquivalence_functor
    haveI : q.Full := inferInstanceAs (AsSmall.equiv.symm.functor.Full)
    haveI : q.Faithful := inferInstanceAs (AsSmall.equiv.symm.functor.Faithful)
    haveI : q.IsCoverDense site.siteTopology :=
      inferInstanceAs (AsSmall.equiv.symm.functor.IsCoverDense site.siteTopology)
    have hsite := flatSlice_ringedSchemeSite F site (q.obj U)
    haveI : p'.IsEquivalence := hsite.1
    haveI : p'.Full := inferInstanceAs (p'.asEquivalence.functor.Full)
    haveI : p'.Faithful := inferInstanceAs (p'.asEquivalence.functor.Faithful)
    haveI : p'.IsCoverDense (Scheme.fppfTopology.over V) :=
      inferInstanceAs (p'.asEquivalence.functor.IsCoverDense (Scheme.fppfTopology.over V))
    haveI : Φ.IsEquivalence :=
      ((Over.postEquiv (X := U) AsSmall.equiv.symm).trans
        p'.asEquivalence).isEquivalence_functor
    haveI : Φ.Faithful := inferInstanceAs (Φ.asEquivalence.functor.Faithful)
    have hΦobj : ∀ Y : Over U, Φ.obj Y = Over.mk ((Q.map Y.hom).left) := fun Y => rfl
    have hΦmap : ∀ {Y₁ Y₂ : Over U} (t : Y₁ ⟶ Y₂),
        (Φ.map t).left = (Q.map t.left).left := fun t => rfl
    have hsurjV : ∀ x : V,
        ∃ i, ∃ y, (Q.map (c i)).left y = x := by
      intro x
      refine ⟨x, ⟨x, hxA x⟩, ?_⟩
      rw [hcx_map x]
      exact Scheme.Opens.ι_apply (A x) ⟨x, hxA x⟩
    have hpre : Presieve.ofArrows (fun x : V0 => (Q.obj (Zx x)).left)
        (fun x : V0 => (Q.map (c x)).left) ∈ Scheme.zariskiPrecoverage V := by
      rw [Scheme.ofArrows_mem_precoverage_iff]
      refine ⟨fun x => ?_, fun x => ?_⟩
      · exact hsurjV x
      · rw [hcx_map x]; infer_instance
    have hmemV : Sieve.ofArrows (fun x : V0 => (Q.obj (Zx x)).left)
        (fun x : V0 => (Q.map (c x)).left) ∈ Scheme.fppfTopology V := by
      have hz : Sieve.ofArrows (fun x : V0 => (Q.obj (Zx x)).left)
          (fun x : V0 => (Q.map (c x)).left) ∈ Scheme.zariskiTopology V :=
        Precoverage.generate_mem_toGrothendieck hpre
      exact AlgebraicGeometry.Scheme.zariskiTopology_le_fppfTopology _ hz
    have hterm : Limits.IsTerminal (Over.mk (𝟙 U)) :=
      Limits.IsTerminal.ofUniqueHom (fun W => Over.homMk W.hom (by simp))
        (fun W m => Over.OverMorphism.ext (by simpa using Over.w m))
    rw [GrothendieckTopology.coversTop_iff_of_isTerminal _ _ hterm _,
      GrothendieckTopology.mem_over_iff,
      Functor.mem_inducedTopology_iff_of_isCoverDense]
    have hover : (Sieve.overEquiv (Over.mk (𝟙 U))
          (Sieve.ofObjects (fun x : V0 => Over.mk (c x)) (Over.mk (𝟙 U)))).functorPushforward q
        = Sieve.overEquiv ((Over.post q).obj (Over.mk (𝟙 U)))
          ((Sieve.ofObjects (fun x : V0 => Over.mk (c x)) (Over.mk (𝟙 U))).functorPushforward
            (Over.post q)) := by
      simp only [Sieve.overEquiv_apply, ← Sieve.functorPushforward_comp,
        Over.post_forget_eq_forget_comp]
    rw [hover]
    change Sieve.overEquiv ((Over.post q).obj (Over.mk (𝟙 U)))
        ((Sieve.ofObjects (fun x : V0 => Over.mk (c x)) (Over.mk (𝟙 U))).functorPushforward
          (Over.post q)) ∈
      site.siteTopology (((Over.post q).obj (Over.mk (𝟙 U))).left)
    rw [← GrothendieckTopology.mem_over_iff, ← hsite.2.1]
    change (Sieve.ofObjects (fun x : V0 => Over.mk (c x)) (Over.mk (𝟙 U))).functorPushforward
        (Over.post q) ∈ p'.inducedTopology (Scheme.fppfTopology.over V)
        ((Over.post q).obj (Over.mk (𝟙 U)))
    rw [Functor.mem_inducedTopology_iff_of_isCoverDense]
    have hcomp : ((Sieve.ofObjects (fun x : V0 => Over.mk (c x)) (Over.mk (𝟙 U))).functorPushforward
          (Over.post q)).functorPushforward p'
        = (Sieve.ofObjects (fun x : V0 => Over.mk (c x)) (Over.mk (𝟙 U))).functorPushforward Φ :=
      (Sieve.functorPushforward_comp (Over.post q) p' _).symm
    rw [hcomp, GrothendieckTopology.mem_over_iff]
    have hΦhom0 : (Φ.obj (Over.mk (𝟙 U))).hom = 𝟙 V :=
      (congrArg Over.Hom.left (Q.map_id U)).trans (Over.id_left (Q.obj U))
    change (Sieve.overEquiv (Φ.obj (Over.mk (𝟙 U)))
        ((Sieve.ofObjects (fun x : V0 => Over.mk (c x)) (Over.mk (𝟙 U))).functorPushforward Φ)) ∈
      Scheme.fppfTopology V
    refine Scheme.fppfTopology.superset_covering ?_ hmemV
    rintro Y h hh
    rw [Sieve.mem_ofArrows_iff] at hh
    obtain ⟨i, k, hk⟩ := hh
    rw [Sieve.overEquiv_iff]
    let hpremap : Over.mk (c i) ⟶ Over.mk (𝟙 U) := Over.homMk (c i) (by simp)
    let hlift : Over.mk (h ≫ (Φ.obj (Over.mk (𝟙 U))).hom) ⟶ Φ.obj (Over.mk (c i)) :=
      Over.homMk k (by
        show k ≫ (Φ.obj (Over.mk (c i))).hom = h ≫ (Φ.obj (Over.mk (𝟙 U))).hom
        have h1 : (Φ.obj (Over.mk (c i))).hom = (Q.map (c i)).left := rfl
        rw [h1, hk, hΦhom0, Category.comp_id])
    refine ⟨Over.mk (c i), hpremap, hlift, ?_, ?_⟩
    · exact (Sieve.mem_ofObjects_iff _ _).mpr ⟨i, ⟨𝟙 _⟩⟩
    · apply Over.OverMorphism.ext
      show h = k ≫ (Q.map (c i)).left
      exact hk
  -- Reindex to Type 1 for the finite presentation descent.
  have hsieve' : Sieve.ofObjects (fun x : ULift.{1} V0 => Over.mk (c x.down))
        (Over.mk (𝟙 U)) =
      Sieve.ofObjects (fun x : V0 => Over.mk (c x)) (Over.mk (𝟙 U)) := by
    apply Sieve.ext
    intro W g
    simp only [Sieve.mem_ofObjects_iff]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x.down, hx⟩
    · rintro ⟨x, hx⟩
      exact ⟨ULift.up x, hx⟩
  have hterm : IsTerminal (Over.mk (𝟙 U)) :=
    IsTerminal.ofUniqueHom (fun W => Over.homMk W.hom (by simp))
      (fun W m => Over.OverMorphism.ext (by simpa using Over.w m))
  have hcovU : (J0.over U).CoversTop (fun x : ULift.{1} V0 => Over.mk (c x.down)) := by
    have hmem : Sieve.ofObjects (fun x : ULift.{1} V0 => Over.mk (c x.down)) (Over.mk (𝟙 U)) ∈
        (J0.over U) (Over.mk (𝟙 U)) := by
      rw [hsieve']
      exact (GrothendieckTopology.coversTop_iff_of_isTerminal
        (J0.over U) (Over.mk (𝟙 U)) hterm _).mp hcov
    exact (GrothendieckTopology.coversTop_iff_of_isTerminal
      (J0.over U) (Over.mk (𝟙 U)) hterm _).mpr hmem
  -- Finite local freeness descends along the cover.
  have hflf : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree
      ((thetaPFl (site := site) Z).obj M) :=
    Stacks.AlgebraicGeometry.SheafOfModules.isFiniteLocallyFree_of_coversTop
      hcovU ((thetaPFl (site := site) Z).obj M) (fun x => by
        obtain ⟨e⟩ := hlocal x.down
        exact ⟨ULift.{1} (Fin (n x.down)), inferInstance, ⟨e.symm⟩⟩)
  obtain ⟨q, hqfree, hqfin⟩ := hflf.exists_isFiniteLocallyFreeData
  exact ⟨q.isLocallyFree, q.isFinitePresentation⟩

/-- The counit arrow at a chart: degreewise pullback along the chart morphism
of the etale realization arrow is the flat realization arrow, via the chart
counit on the two terms. -/
def thetaGammaCounitArrow
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) (Z : thetaCharts (F := F))
    (P : Arrow (FiniteLocallyFreeSheaf (thetaV Z))) :
    (Sheaf.modulePullback (thetaREt Z) (thetaRFl (site := site) Z)
        (thetaVZ (site := site) hStk hX Z)).mapArrow.obj
        ((thetaPEt (site := site) hStk hX Z).mapArrow.obj P) ≅
      (thetaPFl (site := site) Z).mapArrow.obj P := by
  exact arrowIsoOfCounit (thetaPEt_eq (site := site) hStk hX Z)
    (Sheaf.modulePullbackDirectImageCounit (thetaREt Z) (thetaRFl (site := site) Z)
      (thetaVZ (site := site) hStk hX Z)) P
    (thetaVZ_counit_isIso (site := site) hStk hX Z P.left)
    (thetaVZ_counit_isIso (site := site) hStk hX Z P.right)

/-- The transpose arrow at a chart: precomposition with the flat realization
of the presentation map, identified with the flat realization of the
transposed presentation map via the dual realization isomorphisms. -/
def thetaGammaTransposeArrow (Z : thetaCharts (F := F))
    (P : Arrow (FiniteLocallyFreeSheaf (thetaV Z))) :
    Arrow.mk ((MonoidalClosed.pre (((thetaPFl (site := site) Z).mapArrow.obj P).hom)).app
        (SheafOfModules.unit (ringCatSheaf (thetaRFl (site := site) Z)))) ≅
      (thetaPFl (site := site) Z).mapArrow.obj
        (Arrow.mk ((FiniteLocallyFreeSheaf.dualFunctor (X := thetaV Z)).map P.hom.op)) := by
  exact arrowIsoOfIsoSquare _ _
    (@asIso _ _ _ _ (realizationDualMap F site ((thetaQ (F := F)).obj Z) P.right)
      (thetaDualReal_isIso (site := site) Z P.right))
    (@asIso _ _ _ _ (realizationDualMap F site ((thetaQ (F := F)).obj Z) P.left)
      (thetaDualReal_isIso (site := site) Z P.left))
    (realizationDualMap_naturality F site ((thetaQ (F := F)).obj Z) P.hom)

/-- Derived pullback along a chart morphism of the etale two-term complex of
a presentation is the flat two-term complex: termwise pullback comparison
followed by the chart counit on the arrow. -/
def thetaGammaLv
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) (Z : thetaCharts (F := F))
    (P : Arrow (FiniteLocallyFreeSheaf (thetaV Z))) :
    letI := thetaLocEt Z
    letI := thetaLocFl (site := site) Z
    (Sheaf.ringedToposTotalLeftPullback (thetaREt Z) (thetaRFl (site := site) Z)
        (thetaVZ (site := site) hStk hX Z)).obj
        ((@DerivedCategory.Q _ _ _ (thetaLocEt Z)).obj
          (((thetaPEt (site := site) hStk hX Z).mapArrow ⋙
            cochainDoubleFunctor (thetaBEt Z) (-1)).obj P)) ≅
      (@DerivedCategory.Q _ _ _ (thetaLocFl (site := site) Z)).obj
        (((thetaPFl (site := site) Z).mapArrow ⋙
          cochainDoubleFunctor (thetaBFl (site := site) Z) (-1)).obj P) := by
  letI := thetaLocEt Z
  letI := thetaLocFl (site := site) Z
  letI : (Sheaf.modulePullback (thetaREt Z) (thetaRFl (site := site) Z)
      (thetaVZ (site := site) hStk hX Z)).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (thetaREt Z)
      (thetaRFl (site := site) Z) (thetaVZ (site := site) hStk hX Z)).choose
  haveI := thetaGamma_termwisePullback_isIso (site := site) hStk hX Z P
  exact asIso ((Sheaf.ringedToposPullbackCochainComparison (thetaREt Z) (thetaRFl (site := site) Z)
      (thetaVZ (site := site) hStk hX Z)).app
      (((thetaPEt (site := site) hStk hX Z).mapArrow ⋙
        cochainDoubleFunctor (thetaBEt Z) (-1)).obj P)) ≪≫
    (@DerivedCategory.Q _ _ _ (thetaLocFl (site := site) Z)).mapIso
      ((cochainDoubleFunctorMapComplexIso
          (Sheaf.modulePullback (thetaREt Z) (thetaRFl (site := site) Z)
            (thetaVZ (site := site) hStk hX Z)) (-1)).app
          ((thetaPEt (site := site) hStk hX Z).mapArrow.obj P)).symm ≪≫
        (@DerivedCategory.Q _ _ _ (thetaLocFl (site := site) Z)).mapIso
          ((cochainDoubleFunctor (thetaBFl (site := site) Z) (-1)).mapIso
            (thetaGammaCounitArrow (site := site) hStk hX Z P))

/-- The chartwise presentation dual `thetaGamma` at a chart: the slice
derived dual of the etale two-term complex of a presentation arrow is the
flat two-term complex of its transpose. Built by bridging the two derived
closed structures, computing the derived pullback termwise, computing the
derived dual by the signed termwise dual, and identifying the transpose via
the dual realization isomorphisms. -/
def thetaGamma
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) (Z : thetaCharts (F := F))
    (P : Arrow (FiniteLocallyFreeSheaf (thetaV Z))) :
    letI := thetaLocEt Z
    letI := thetaLocFl (site := site) Z
    (thetaDslice (site := site) hStk hX Z).obj
        (op ((@DerivedCategory.Q _ _ _ (thetaLocEt Z)).obj
          (((thetaPEt (site := site) hStk hX Z).mapArrow ⋙
            cochainDoubleFunctor (thetaBEt Z) (-1)).obj P))) ≅
      (@DerivedCategory.Q _ _ _ (thetaLocFl (site := site) Z)).obj
        (((thetaPFl (site := site) Z).mapArrow ⋙
          cochainDoubleFunctor (thetaBFl (site := site) Z) 0).obj
          (Arrow.mk ((FiniteLocallyFreeSheaf.dualFunctor (X := thetaV Z)).map P.hom.op))) := by
  letI := thetaLocEt Z
  letI := thetaLocFl (site := site) Z
  letI := derived_monoidal_structure (thetaRFl (site := site) Z)
  letI := (derivedSheafMonoidalClosed (thetaRFl (site := site) Z)).some
  have hbound : ∀ i : ℤ, i < -1 ∨ 0 < i →
      IsZero ((((thetaPFl (site := site) Z).mapArrow ⋙
        cochainDoubleFunctor (thetaBFl (site := site) Z) (-1)).obj P).X i) := by
    intro i hi
    exact HomologicalComplex.isZero_double_X _
      (show (ComplexShape.up ℤ).Rel (-1) (-1 + 1) from rfl) i (by omega) (by omega)
  have hvanish : ∀ i : ℤ, i ≠ -1 → i ≠ 0 →
      IsZero ((((thetaPFl (site := site) Z).mapArrow ⋙
        cochainDoubleFunctor (thetaBFl (site := site) Z) (-1)).obj P).X i) :=
    fun i h1 h2 => hbound i (by omega)
  have hfree : ∀ i : ℤ, -1 ≤ i → i ≤ 0 →
      SheafOfModules.isFiniteLocallyFree (ringCatSheaf (thetaRFl (site := site) Z))
        ((((thetaPFl (site := site) Z).mapArrow ⋙
          cochainDoubleFunctor (thetaBFl (site := site) Z) (-1)).obj P).X i) := by
    intro i hi1 hi2
    have hi : i = -1 ∨ i = 0 := by omega
    rcases hi with rfl | rfl
    · convert realization_isFiniteLocallyFree (site := site) Z P.left using 1
      exact cochainDoubleFunctor_obj_X_left (-1) ((thetaPFl (site := site) Z).mapArrow.obj P)
    · convert realization_isFiniteLocallyFree (site := site) Z P.right using 1
      exact cochainDoubleFunctor_obj_X_right (-1) ((thetaPFl (site := site) Z).mapArrow.obj P)
  exact eqToIso (thetaDslice_obj (site := site) hStk hX Z _) ≪≫
    (monoidalClosedIhomFlipUnitIsoChange
      ((derivedSheafMonoidalClosed (thetaRFl (site := site) Z)).some)
      (derivedSheafMonoidalClosedData (thetaRFl (site := site) Z))).app _ ≪≫
    (letI := derivedSheafMonoidalClosedData (thetaRFl (site := site) Z);
      ((MonoidalClosed.internalHom.flip).obj (𝟙_ _)).mapIso
        ((thetaGammaLv (site := site) hStk hX Z P).symm.op)) ≪≫
    derivedSheafDual_of_bounded_finite_locally_free (thetaRFl (site := site) Z)
      (((thetaPFl (site := site) Z).mapArrow ⋙
        cochainDoubleFunctor (thetaBFl (site:=site) Z) (-1)).obj P) (-1) 0 hbound hfree ≪≫
    (@DerivedCategory.Q _ _ _ (thetaLocFl (site := site) Z)).mapIso
      (sheafCochainDualArrowIso (thetaRFl (site := site) Z)
          ((thetaPFl (site := site) Z).mapArrow.obj P) hvanish ≪≫
        (cochainDoubleFunctor (thetaBFl (site := site) Z) 0).mapIso
          (thetaGammaTransposeArrow (site := site) Z P))

end HodgeAtoms.Stack
