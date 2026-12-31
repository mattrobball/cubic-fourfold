module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_charts_transition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.realization_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_charts.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_slice_free_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_ringed_scheme_site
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

public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

variable {S : Scheme.{0}} {F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1}}
  {hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)}
  {site : @StackBigFlatSite S F (fun T => hF (op T))}

/-- The local trivialization of the dual of a finite locally free sheaf induced by a
local trivialization of the sheaf itself on an open. -/
noncomputable def pullbackDualTrivialization {X : Scheme.{0}} (A : X.Opens)
    (M : FiniteLocallyFreeSheaf X) (n : ℕ)
    (e0 : (FiniteLocallyFreeSheaf.pullback A.ι).obj M ≅
      (FiniteLocallyFreeSheaf.pullback A.ι).obj (FiniteLocallyFreeSheaf.free X (Fin n))) :
    (FiniteLocallyFreeSheaf.pullback A.ι).obj (FiniteLocallyFreeSheaf.dual M) ≅
      (FiniteLocallyFreeSheaf.pullback A.ι).obj (FiniteLocallyFreeSheaf.free X (Fin n)) :=
  (FiniteLocallyFreeSheaf.pullbackDualIso A.ι M) ≪≫
    (FiniteLocallyFreeSheaf.dualIsoOfIso e0).symm ≪≫
    (FiniteLocallyFreeSheaf.pullbackDualIso A.ι
      (FiniteLocallyFreeSheaf.free X (Fin n))).symm ≪≫
    (FiniteLocallyFreeSheaf.pullback A.ι).mapIso
      (FiniteLocallyFreeSheaf.freeIsoDual X (Fin n)).symm

/-- The local trivialization of the dual of a finite locally free sheaf induced by a
local trivialization of the sheaf itself on an open. -/
theorem pullbackDual_trivialization {X : Scheme.{0}} (A : X.Opens)
    (M : FiniteLocallyFreeSheaf X) (n : ℕ)
    (e0 : (FiniteLocallyFreeSheaf.pullback A.ι).obj M ≅
      (FiniteLocallyFreeSheaf.pullback A.ι).obj (FiniteLocallyFreeSheaf.free X (Fin n))) :
    Nonempty ((FiniteLocallyFreeSheaf.pullback A.ι).obj (FiniteLocallyFreeSheaf.dual M) ≅
      (FiniteLocallyFreeSheaf.pullback A.ι).obj (FiniteLocallyFreeSheaf.free X (Fin n))) :=
  ⟨pullbackDualTrivialization A M n e0⟩

/-- Over a slice object of the big flat site coming from an open of the chart scheme, the
realization of a finite locally free sheaf that is trivial on that open is free on the same
finite index type. -/
theorem thetaPFl_over_free_of_localTrivialization
    (Z : thetaCharts (F := F)) (N : FiniteLocallyFreeSheaf (thetaV Z))
    {U' : AsSmall.{1} F.CoGrothendieck}
    (c : U' ⟶ (thetaQ (F := F)).obj Z)
    (n : ℕ)
    (e0 : (FiniteLocallyFreeSheaf.pullback
        ((((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
          Pseudofunctor.CoGrothendieck.forget F).map c).left)).obj N ≅
      (FiniteLocallyFreeSheaf.pullback
        ((((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
          Pseudofunctor.CoGrothendieck.forget F).map c).left)).obj
        (FiniteLocallyFreeSheaf.free (thetaV Z) (Fin n))) :
    Nonempty (SheafOfModules.free
        (R := ringCatSheaf ((thetaRFl (site := site) Z).over (Over.mk c)))
        (ULift.{1} (Fin n)) ≅
      (SheafOfModules.overFunctor (ringCatSheaf (thetaRFl (site := site) Z))
        (Over.mk c)).obj ((thetaPFl (site := site) Z).obj N)) := by
  let V0 := thetaV Z
  let U := (thetaQ (F := F)).obj Z
  let J0 := (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
    site.siteTopology
  let Tbase := ringCatSheaf (thetaT (F := F) (site := site))
  let Rring := ringCatSheaf (thetaRFl (site := site) Z)
  haveI : Limits.HasFiniteBiproducts (SheafOfModules.{1}
      (ringCatSheaf ((thetaT (F := F) (site := site)).over U'))) :=
    TauCeti.SheafOfModules.hasFiniteBiproducts _
  haveI : Limits.HasFiniteBiproducts (SheafOfModules.{1}
      (Rring.over (Over.mk c))) :=
    TauCeti.SheafOfModules.hasFiniteBiproducts _
  have e0' : (FiniteLocallyFreeSheaf.pullback
        ((((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
          Pseudofunctor.CoGrothendieck.forget F).map c).left)).obj N ≅
      (FiniteLocallyFreeSheaf.pullback
        ((((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
          Pseudofunctor.CoGrothendieck.forget F).map c).left)).obj
        (FiniteLocallyFreeSheaf.free V0 (Fin n)) := e0
  have hmap_x : Nonempty
      ((SheafOfModules.overMap Tbase c).obj ((thetaPFl (site := site) Z).obj N) ≅
        ⨁ fun _ : Fin n => SheafOfModules.unit
          (ringCatSheaf ((thetaT (F := F) (site := site)).over U'))) := by
    obtain ⟨bc, -⟩ := flatSlice_vectorModuleBaseChange F site c
    obtain ⟨eF⟩ := chartSlice_free_iso F site (U := U') n
    exact ⟨(bc.app N).symm ≪≫
      (FiniteLocallyFreeSheaf.toQuasicoherent
          ((((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
            Pseudofunctor.CoGrothendieck.forget F).obj U').left) ⋙
        (flatSlice_vectorModuleRealizationBundle F site U').functor).mapIso
        (e0' ≪≫ FiniteLocallyFreeSheaf.pullbackFreeIso _ _) ≪≫ eF⟩
  obtain ⟨e_flat⟩ := hmap_x
  let Fsl := Stacks.SheafOfModules.sliceBackward Tbase c
  haveI : Fsl.Additive := Stacks.SheafOfModules.sliceBackward_additive Tbase c
  haveI : Limits.PreservesFiniteBiproducts Fsl := Fsl.preservesFiniteBiproductsOfAdditive
  obtain ⟨eE⟩ : Nonempty
      (Fsl.obj (SheafOfModules.free
          (R := Rring.over (Over.mk c))
          (ULift.{1} (Fin n))) ≅
        ⨁ fun _ : Fin n => SheafOfModules.unit
          (ringCatSheaf ((thetaT (F := F) (site := site)).over U'))) := by
    let hco := SheafOfModules.isColimitFreeCofan
      (R := Rring.over (Over.mk c)) (ULift.{1} (Fin n))
    let hbi := Limits.biproduct.isColimit
      (fun _ : ULift.{1} (Fin n) =>
        SheafOfModules.unit (R := Rring.over (Over.mk c)))
    exact ⟨Fsl.mapIso (hco.coconePointUniqueUpToIso hbi) ≪≫
      Fsl.mapBiproduct (fun _ : ULift.{1} (Fin n) =>
        SheafOfModules.unit (R := Rring.over (Over.mk c))) ≪≫
      Limits.biproduct.whiskerEquiv Equiv.ulift
        (fun _ : ULift.{1} (Fin n) =>
          (Stacks.SheafOfModules.sliceBackwardUnitIso (R := Tbase) c).symm)⟩
  exact ⟨((Stacks.Cohomology.Localization.iteratedSliceModulesEquivalence
      J0 Tbase c).inverse.preimageIso
        ((Stacks.SheafOfModules.sliceBackwardIso Tbase c).app
            ((thetaPFl (site := site) Z).obj N) ≪≫ e_flat ≪≫ eE.symm)).symm⟩

/-- Local free frames for the flat realization of a finite locally free sheaf and of its
dual, over a cover of the chart slice ring. -/
structure ThetaDualFrameData
    (Z : thetaCharts (F := F)) (M : FiniteLocallyFreeSheaf (thetaV Z)) where
  A : thetaV Z → (thetaV Z).Opens
  hxA : ∀ x, x ∈ A x
  n : thetaV Z → ℕ
  U' : thetaV Z → AsSmall.{1} F.CoGrothendieck
  c : ∀ x, U' x ⟶ (thetaQ (F := F)).obj Z
  hdom : ∀ x, ((((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
      Pseudofunctor.CoGrothendieck.forget F).obj (U' x)).left) = (A x).toScheme
  hc : ∀ x, (hdom x ▸ ((((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
      Pseudofunctor.CoGrothendieck.forget F).map (c x)).left)) = (A x).ι
  φ : ∀ x, (FiniteLocallyFreeSheaf.pullback (A x).ι).obj M ≅
    (FiniteLocallyFreeSheaf.pullback (A x).ι).obj
      (FiniteLocallyFreeSheaf.free (thetaV Z) (Fin (n x)))
  ψ : ∀ x, (FiniteLocallyFreeSheaf.pullback (A x).ι).obj
        (FiniteLocallyFreeSheaf.dual M) ≅
    (FiniteLocallyFreeSheaf.pullback (A x).ι).obj
      (FiniteLocallyFreeSheaf.free (thetaV Z) (Fin (n x)))
  hψ : ∀ x, ψ x = pullbackDualTrivialization (A x) M (n x) (φ x)
  X : thetaV Z → Over ((thetaQ (F := F)).obj Z)
  hXdef : ∀ x, X x = Over.mk (c x)
  I : thetaV Z → Type 1
  hI : ∀ x, I x = ULift.{1} (Fin (n x))
  finite : ∀ x, Finite (I x)
  hX : (((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology
      site.siteTopology).over ((thetaQ (F := F)).obj Z)).CoversTop X
  eM : ∀ x, SheafOfModules.free
      (R := ringCatSheaf ((thetaRFl (site := site) Z).over (X x))) (I x) ≅
    (SheafOfModules.overFunctor (ringCatSheaf (thetaRFl (site := site) Z))
      (X x)).obj ((thetaPFl (site := site) Z).obj M)
  eD : ∀ x, SheafOfModules.free
      (R := ringCatSheaf ((thetaRFl (site := site) Z).over (X x))) (I x) ≅
    (SheafOfModules.overFunctor (ringCatSheaf (thetaRFl (site := site) Z))
      (X x)).obj ((thetaPFl (site := site) Z).obj (FiniteLocallyFreeSheaf.dual M))

/-- The cover of the chart slice site by trivializing opens carries free frames for the
flat realization of `M` and of its dual. -/
theorem thetaDual_nonempty_frames (Z : thetaCharts (F := F))
    (M : FiniteLocallyFreeSheaf (thetaV Z)) :
    Nonempty (ThetaDualFrameData (site := site) Z M) := by
  classical
  let V0 := thetaV Z
  let U := (thetaQ (F := F)).obj Z
  let J0 := (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
    site.siteTopology
  have hdata : ∀ x : V0, ∃ (A : V0.Opens) (_ : x ∈ A) (n : ℕ),
      Nonempty ((FiniteLocallyFreeSheaf.pullback A.ι).obj M ≅
        (FiniteLocallyFreeSheaf.pullback A.ι).obj
          (FiniteLocallyFreeSheaf.free V0 (Fin n))) := by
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
  let U₀ := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).obj U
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
  have hEx : ∀ x : V0,
      (FiniteLocallyFreeSheaf.pullback
        ((((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
          Pseudofunctor.CoGrothendieck.forget F).map (c x)).left)).obj M ≅
      (FiniteLocallyFreeSheaf.pullback
        ((((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
          Pseudofunctor.CoGrothendieck.forget F).map (c x)).left)).obj
        (FiniteLocallyFreeSheaf.free V0 (Fin (n x))) := by
    intro x
    rw [hcx_map x]
    exact Classical.choice (e x)
  have hM : ∀ x : V0, Nonempty
      (SheafOfModules.free
          (R := ringCatSheaf ((thetaRFl (site := site) Z).over (Over.mk (c x))))
          (ULift.{1} (Fin (n x))) ≅
        (SheafOfModules.overFunctor (ringCatSheaf (thetaRFl (site := site) Z))
          (Over.mk (c x))).obj ((thetaPFl (site := site) Z).obj M)) := by
    intro x
    exact thetaPFl_over_free_of_localTrivialization (site := site) Z M (c x) (n x) (hEx x)
  have hDx : ∀ x : V0,
      (FiniteLocallyFreeSheaf.pullback
        ((((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
          Pseudofunctor.CoGrothendieck.forget F).map (c x)).left)).obj
          (FiniteLocallyFreeSheaf.dual M) ≅
      (FiniteLocallyFreeSheaf.pullback
        ((((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
          Pseudofunctor.CoGrothendieck.forget F).map (c x)).left)).obj
        (FiniteLocallyFreeSheaf.free V0 (Fin (n x))) := by
    intro x
    rw [hcx_map x]
    exact pullbackDualTrivialization (A x) M (n x) (Classical.choice (e x))
  refine ⟨{
    A := A
    hxA := hxA
    n := n
    U' := Zx
    c := c
    hdom := fun x => rfl
    hc := fun x => hcx_map x
    φ := fun x => Classical.choice (e x)
    ψ := fun x => pullbackDualTrivialization (A x) M (n x) (Classical.choice (e x))
    hψ := fun x => rfl
    X := fun x => Over.mk (c x)
    hXdef := fun x => rfl
    I := fun x => ULift.{1} (Fin (n x))
    hI := fun x => rfl
    finite := fun x => inferInstance
    hX := hcov
    eM := fun x => Classical.choice (hM x)
    eD := fun x =>
      Classical.choice <|
        thetaPFl_over_free_of_localTrivialization (site := site) Z
          (FiniteLocallyFreeSheaf.dual M) (c x) (n x) (hDx x) }⟩

end HodgeAtoms.Stack
