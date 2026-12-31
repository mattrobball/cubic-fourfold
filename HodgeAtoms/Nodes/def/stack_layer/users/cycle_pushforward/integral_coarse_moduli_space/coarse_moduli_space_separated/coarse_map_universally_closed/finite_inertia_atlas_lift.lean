module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.morphism_representable
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.lft_affine_open_in_site
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.exists_vertical_iso_of_terminal
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_isom_points_isomSpace_iso_spaceRestriction
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import StacksFrontier.AlgebraicGeometry.Stacks.DeligneMumfordIsomCriterion
import StacksFrontier.AlgebraicGeometry.Stacks.DeligneMumfordPresentationUnconditional
import StacksFrontier.AlgebraicGeometry.Stacks.SeparationAbsoluteDMEquivalence
import StacksFrontier.AlgebraicGeometry.Stacks.GerbeSectionClassifyingStack
import StacksFrontier.AlgebraicGeometry.Stacks.SmoothLocalMorphismEveryRelative
import StacksFrontier.AlgebraicGeometry.Stacks.EtaleLocalStructureAffineChart
import StacksFrontier.AlgebraicGeometry.Stacks.FiniteHilbert.LciLocusSurjective
import StacksFrontier.AlgebraicGeometry.Spaces.SmoothLocalityFiniteness
import StacksFrontier.AlgebraicGeometry.Spaces.CoveringComparison
import StacksFrontier.AlgebraicGeometry.Spaces.FinitePresentationFpqcLocalAtTarget
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleCharts
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartSmallerBase
import StacksFrontier.AlgebraicGeometry.Spaces.RelationSize
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.ContainingSet
import StacksFrontier.AlgebraicGeometry.Topologies.ExtendingFunctorsBigFppfRepresentable
import StacksFrontier.AlgebraicGeometry.Descent.FpqcQuasiFinite
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.FpqcDescent
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Properties
import StacksFrontier.AlgebraicGeometry.Stacks.InertiaProjectionFiniteType
import StacksFrontier.AlgebraicGeometry.Stacks.RelativeDiagonalFiniteType
import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.SpecializationLift
import StacksFrontier.AlgebraicGeometry.BirationalCurveFinite.Basic
import StacksFrontier.CategoryTheory.FiberedInGroupoids.Representability.SliceBaseChangeComposite
import StacksFrontier.CategoryTheory.TwoFibreProduct.OverComparison
import StacksFrontier.CategoryTheory.FibredOneMorphism
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import StacksFrontier.AlgebraicGeometry.Size.Basic
import StacksFrontier.AlgebraicGeometry.Scheme.ResidueFieldMapFromSpec
import StacksFrontier.AlgebraicGeometry.Etale.FiniteEtaleIrreducibleCover0551b
import TauCeti.AlgebraicGeometry.ResidueField
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_swap
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_swap.api

/-!
# A locally quasi-finite affine atlas at a point of a quasi-DM stack

Step of `finite_inertia_slice_atlas` (Stacks Project, Morphisms of Stacks, Theorem
101.21.3 (Tag 06MF), via the equivalences of Lemma 101.6.1 (Tag 0CL0)): an algebraic stack
is quasi-Deligne-Mumford if and only if its inertia is locally quasi-finite (Tag 0CL0,
item 5), and then some scheme admits a surjective, flat, locally finitely presented,
locally quasi-finite morphism to it (Tag 06MF); restricting to a bounded big fppf site
containing `Spec ℤ` and a smooth atlas chart, applying the unconditional Tag 06MF theorem
in `StacksFrontier`, and taking an affine open around a preimage point gives an affine
scheme `U` with a flat, locally finitely presented, locally quasi-finite morphism
`a : h_U ⟶ X` through which the point `x` lifts.
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- Step 3 helper: an algebraic stack on all schemes with locally quasi-finite inertia restricts
to a quasi-Deligne-Mumford algebraic stack over `S` on any big fppf site `B` containing `S` and
a smooth presentation of `X`. -/
private theorem isQuasiDMOver_of_locallyQuasiFinite_inertia
    (X : StackInGroupoids.{u}) (hX : IsAlgebraicStack X)
    (hI : ∀ (S : Scheme.{u}) (a : StackInGroupoids.Hom (schemeStack S) X)
      (R : SpaceRep a a), HoldsViaSome @LocallyQuasiFinite R.isomToBase)
    (S : Scheme.{u}) (toBase : StackInGroupoids.Hom X (schemeStack S))
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS : B.Contains S)
    (hA : ∃ (A : SmoothAtlas X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U) :
    Stacks.AlgebraicGeometry.Stack.IsQuasiDMOver B S hS
      (⟨StacksBridge.toCatFiberedInGroupoids B S hS ⟨X, toBase⟩,
        StacksBridge.isAlgebraicStack_toCatFiberedInGroupoids.{u, u} B S hS ⟨X, toBase⟩ hX hA⟩ :
        Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, u} B S hS) := by
  classical
  let 𝒳 : StackOver S := ⟨X, toBase⟩
  let Xb : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, u} B S hS :=
    ⟨StacksBridge.toCatFiberedInGroupoids B S hS 𝒳,
      StacksBridge.isAlgebraicStack_toCatFiberedInGroupoids.{u, u} B S hS 𝒳 hX hA⟩
  have hκ : Cardinal.aleph0 < B.cutoff := B.aleph0_lt_cutoff
  have hsl : B.cutoff.IsStrongPrelimit := B.cutoff_isStrongPrelimit
  change Stacks.AlgebraicGeometry.Stack.IsQuasiDMOver B S hS Xb
  rw [Stacks.AlgebraicGeometry.Stack.isQuasiDMOver_iff_forall_isLocallyQuasiFinite_isomSpaceOver]
  intro V y
  have : Xb.val.val.p.IsFibered := Xb.val.isFiberedInGroupoids.isFibered
  let G := StacksBridge.toCatFiberedInGroupoidsToObj B S hS 𝒳
  obtain ⟨β, hβ⟩ : ∃ β : StacksBridge.ToBigFppfObj B S hS 𝒳, G.obj y.val = β := ⟨_, rfl⟩
  have hb : β.base = V := by
    rw [← StacksBridge.toBigFppfProj_obj B S hS 𝒳 β, ← hβ]
    exact (Functor.congr_obj (StacksBridge.toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒳)
      y.val).trans y.property
  obtain ⟨⟨T, b⟩, hbstr⟩ := β
  dsimp only at hb
  subst T
  let aV := pointTrans X.toSchPseudofunctor V.left.obj b
  let b' := (aV.app (.mk (op V.left.obj))).toFunctor.obj
    (show ULift.{u + 1} (Discrete (V.left.obj ⟶ V.left.obj)) from ⟨⟨𝟙 _⟩⟩)
  have e₀ : b ≅ b' :=
    (Cat.Hom.toNatIso (X.toSchPseudofunctor.mapId (.mk (op V.left.obj)))).symm.app b
  have hbstr' : 𝒳.str b' = V.hom.hom := (hom_eq (yoneda.obj S)
    ((𝒳.toBase.app (.mk (op V.left.obj))).toFunctor.map e₀.inv)).trans hbstr
  let bObj := StacksBridge.toCatFiberedInGroupoidsObj B S hS
    (⟨⟨V, b⟩, hbstr⟩ : StacksBridge.ToBigFppfObj B S hS 𝒳)
  have hobj : G.obj y.val = G.obj bObj := by
    rw [StacksBridge.toCatFiberedInGroupoidsToObj_obj]
    exact hβ
  let iObj : y.val ≅ bObj := G.preimageIso (eqToIso hobj)
  have hiObj : Xb.val.val.p.IsHomLift (𝟙 V) iObj.hom := by
    refine IsHomLift.of_fac' Xb.val.val.p _ _ y.property
      (StacksBridge.toCatFiberedInGroupoids_p_obj B S hS _) ?_
    change (StacksBridge.toCatFiberedInGroupoids B S hS 𝒳).val.p.map iObj.hom = _
    have hmap := Functor.congr_hom
      (StacksBridge.toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒳).symm iObj.hom
    have hmG : G.map iObj.hom = eqToHom hobj := by simp [iObj]
    rw [Functor.comp_map, hmG, eqToHom_map] at hmap
    rw [hmap]
    simp only [Category.id_comp, eqToHom_trans]
  obtain ⟨φ, hφ⟩ := (StacksBridge.toCatFiberedInGroupoids_exists_isHomLift_id_iff
    B S hS (𝒳 := 𝒳) b b' hbstr hbstr').mpr ⟨e₀⟩
  let m : y.val ⟶ StacksBridge.toCatFiberedInGroupoidsObj B S hS ⟨⟨V, b'⟩, hbstr'⟩ :=
    iObj.hom ≫ φ
  have hm : Xb.val.val.p.IsHomLift (𝟙 V) m := by
    have := hiObj
    have := hφ
    exact CategoryTheory.IsHomLift.comp_lift_id_right' Xb.val.val.p (𝟙 V) iObj.hom V φ
  have := hm
  have : Xb.val.val.p.IsStronglyCartesian (𝟙 V) m :=
    Xb.val.isFiberedInGroupoids.isStronglyCartesian_homLift (𝟙 V) m
  have : IsIso m := Functor.IsStronglyCartesian.isIso_of_base_isIso Xb.val.val.p (𝟙 V) m
  obtain ⟨R, -⟩ := (hX.diagonal V.left.obj aV).2.2 V.left.obj aV
  obtain ⟨iR⟩ := StacksBridge.isomSpace_iso_spaceRestriction_isomSpace B S hS 𝒳 V y y aV aV
    hbstr' hbstr' (asIso m) (asIso m) hm hm R
  obtain ⟨πI, hπI_lqf⟩ := hI V.left.obj aV R
  have : LocallyQuasiFinite (yoneda.preimage (πI.a ≫ R.isomToBase)) := hπI_lqf
  have h_isom_lft :
      Stacks.AlgebraicGeometry.Space.HoldsOnEveryEtaleChart B V.left.obj V.left.property
        (@LocallyOfFiniteType.{u})
        (Stacks.AlgebraicGeometry.Stack.isomSpaceOver B S hS Xb.val V y y).hom :=
    (Stacks.AlgebraicGeometry.Stack.holdsOnEveryEtaleChart_isomSpaceOver_hom_iff
      B S hS Xb (@LocallyOfFiniteType.{u}) V y y).mpr
      (Stacks.AlgebraicGeometry.Stack.holdsOnEveryEtaleChart_isomSpace_of_relativeDiagonal
        B S hS (Stacks.AlgebraicGeometry.Stack.structureMorphism B S hS Xb)
        (@LocallyOfFiniteType.{u})
        (Stacks.AlgebraicGeometry.Stack.faithful_schemeStack_p.{u, u} B S hS)
        (Stacks.AlgebraicGeometry.Stack.isLocallyOfFiniteType_relativeDiagonal_of_isAlgebraicStack
          B S hS (Stacks.AlgebraicGeometry.Stack.structureMorphism B S hS Xb)).2
        V y)
  intro U₁ V₁ a₁ b₁ h ha₁ hb₁ hcomm
  let h_sch : U₁.left.obj ⟶ V₁.left.obj := h.left.hom
  have h_lft : LocallyOfFiniteType h_sch := h_isom_lft U₁ V₁ a₁ b₁ h ha₁ hb₁ hcomm
  have hV₁_etale : Etale V₁.hom.hom := by
    let T₀ := ⊤_ (Stacks.AlgebraicGeometry.BigFppfOver B V.left.obj V.left.property)
    have hb₁_eq : b₁ = yoneda.map (terminal.from V₁) :=
      (Stacks.AlgebraicGeometry.Stack.isTerminal_siteTerminalSpace B S hS V).hom_ext _ _
    rw [hb₁_eq] at hb₁
    have hsq : IsPullback (𝟙 (yoneda.obj V₁)) (yoneda.map (terminal.from V₁))
        (yoneda.map (terminal.from V₁)) (𝟙 (yoneda.obj T₀)) :=
      IsPullback.of_id_snd.flip
    have h_et_term : Etale (terminal.from V₁).left.hom :=
      hb₁.2 (𝟙 (yoneda.obj T₀)) (𝟙 (yoneda.obj V₁)) (terminal.from V₁) hsq
    have hT₀_iso : IsIso T₀.hom.hom := by
      let Vtop : Stacks.AlgebraicGeometry.BigFppfOver B V.left.obj V.left.property :=
        Over.mk (𝟙 (B.obj V.left.property))
      have hVtop : IsTerminal Vtop := Over.mkIdTerminal
      let e := hVtop.uniqueUpToIso terminalIsTerminal
      have he : e.hom.left ≫ T₀.hom = 𝟙 (B.obj V.left.property) := Over.w e.hom
      exact ⟨⟨e.hom.left.hom,
        (by
          have h1 : e.inv.left.hom ≫ e.hom.left.hom = 𝟙 T₀.left.obj :=
            congrArg (fun m => m.left.hom) e.inv_hom_id
          have h2 : e.inv.left.hom = T₀.hom.hom := by
            have := congrArg (fun m => m.hom) (Over.w e.inv)
            simpa [Vtop] using this
          rw [← h2]; exact h1),
        congrArg (fun m => m.hom) he⟩⟩
    have h_eq : V₁.hom.hom = (terminal.from V₁).left.hom ≫ T₀.hom.hom :=
      (congrArg (fun m => m.hom) (Over.w (terminal.from V₁))).symm
    rw [h_eq]
    have : Etale (terminal.from V₁).left.hom := h_et_term
    have : Etale T₀.hom.hom := inferInstance
    infer_instance
  have hcomp_eq : h_sch ≫ V₁.hom.hom = U₁.hom.hom := congrArg (fun m => m.hom) (Over.w h)
  have hU₁_lft : LocallyOfFiniteType U₁.hom.hom := by
    rw [← hcomp_eq]
    have : LocallyOfFiniteType h_sch := h_lft
    have : Etale V₁.hom.hom := hV₁_etale
    infer_instance
  refine ⟨h_lft, ?_⟩
  have : LocallyQuasiFinite V₁.hom.hom := by
    have := hV₁_etale
    infer_instance
  change LocallyQuasiFinite h_sch
  rw [← LocallyQuasiFinite.comp_iff h_sch V₁.hom.hom, hcomp_eq]
  have : LocallyOfFiniteType U₁.hom.hom := hU₁_lft
  rw [locallyQuasiFinite_iff_isDiscrete_preimage_singleton]
  intro v
  have h_int_res : ∀ z : U₁.left.obj, U₁.hom.hom z = v →
      (U₁.hom.hom.residueFieldMap z).hom.IsIntegral := by
    intro z hz
    let ξ_pt : R.isomSpace.obj (op U₁.left.obj) :=
      ((a₁ ≫ iR.hom).app (op U₁) (𝟙 U₁)).val
    let ξ : yoneda.obj U₁.left.obj ⟶ R.isomSpace := yonedaEquiv.symm ξ_pt
    let hrI := πI.isEtaleAtlas.relativelyRepresentable
    let U'' : Scheme.{u} := hrI.pullback ξ
    let e₁ : U'' ⟶ U₁.left.obj := hrI.snd ξ
    let e₂ : U'' ⟶ πI.U := yoneda.preimage (hrI.fst ξ)
    have : Etale e₁ := πI.isEtaleAtlas.etale.property_snd ξ
    have : Surjective e₁ := πI.isEtaleAtlas.surjective.property_snd ξ
    obtain ⟨z'', hz''⟩ := e₁.surjective z
    let y₀ : πI.U := e₂ z''
    let qI : πI.U ⟶ V.left.obj := yoneda.preimage (πI.a ≫ R.isomToBase)
    have : LocallyQuasiFinite qI := hπI_lqf
    have hfin_y₀ :
        @Module.Finite (V.left.obj.residueField (qI y₀)) (πI.U.residueField y₀)
          _ _ ((qI.residueFieldMap y₀).hom.toAlgebra.toModule) :=
      Stacks.AlgebraicGeometry.residueField_finite_of_locallyQuasiFinite qI y₀
    have hqI_y₀ : qI y₀ = U₁.hom.hom z := by
      rw [← hz'']
      change (e₂ ≫ qI) z'' = (e₁ ≫ U₁.hom.hom) z''
      have hw : e₂ ≫ qI = e₁ ≫ U₁.hom.hom := by
        apply yoneda.map_injective
        change yoneda.map (yoneda.preimage (hrI.fst ξ) ≫ yoneda.preimage (πI.a ≫ R.isomToBase)) =
          yoneda.map (hrI.snd ξ ≫ U₁.hom.hom)
        rw [Functor.map_comp, Functor.map_preimage, Functor.map_preimage,
          ← Category.assoc, (hrI.isPullback ξ).w, Category.assoc, Functor.map_comp]
        congr 1
        apply yonedaEquiv.injective
        have hξ : yonedaEquiv (ξ ≫ R.isomToBase) =
            (R.isomToBase.app (op U₁.left.obj)) ξ_pt := by
          rw [yonedaEquiv_comp]
          simp [ξ]
        rw [hξ, yonedaEquiv_yoneda_map]
        exact (StacksBridge.mem_spaceRestriction_iff
          B V.left.obj V.left.property R.isomSpace R.isomToBase (op U₁) _).1
          ((a₁ ≫ iR.hom).app (op U₁) (𝟙 U₁)).property
      exact congrArg (fun f => f z'') hw
    have hspec_v : Stacks.AlgebraicGeometry.Scheme.size
        (Spec (V.left.obj.residueField (qI y₀))) < B.cutoff := by
      have h1 := Stacks.AlgebraicGeometry.Scheme.residueField_size_le V.left.obj (qI y₀)
      exact Stacks.AlgebraicGeometry.Scheme.size_Spec_lt_of_mk_le
        hκ hsl (V.left.obj.residueField (qI y₀)) V.left.property
        (h1.trans (Cardinal.self_le_power _ Cardinal.one_le_aleph0))
    have hspec_y₀ : B.Contains (Spec (πI.U.residueField y₀)) := by
      let f_res : Spec (πI.U.residueField y₀) ⟶ Spec (V.left.obj.residueField (qI y₀)) :=
        Spec.map (qI.residueFieldMap y₀)
      have : IsFinite f_res := by
        rw [IsFinite.SpecMap_iff]
        exact hfin_y₀
      exact Stacks.AlgebraicGeometry.Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact
        f_res hspec_v
    have hspec_z : Stacks.AlgebraicGeometry.Scheme.size
        (Spec (U₁.left.obj.residueField z)) < B.cutoff := by
      have h1 := Stacks.AlgebraicGeometry.Scheme.residueField_size_le U₁.left.obj z
      exact Stacks.AlgebraicGeometry.Scheme.size_Spec_lt_of_mk_le
        hκ hsl (U₁.left.obj.residueField z) U₁.left.property
        (h1.trans (Cardinal.self_le_power _ Cardinal.one_le_aleph0))
    have hspec_z'' : B.Contains (Spec (U''.residueField z'')) := by
      have : LocallyQuasiFinite e₁ := inferInstance
      have hfin_z'' :
          @Module.Finite (U₁.left.obj.residueField (e₁ z'')) (U''.residueField z'')
            _ _ ((e₁.residueFieldMap z'').hom.toAlgebra.toModule) :=
        Stacks.AlgebraicGeometry.residueField_finite_of_locallyQuasiFinite e₁ z''
      let f_res : Spec (U''.residueField z'') ⟶ Spec (U₁.left.obj.residueField (e₁ z'')) :=
        Spec.map (e₁.residueFieldMap z'')
      have : IsFinite f_res := by
        rw [IsFinite.SpecMap_iff]
        exact hfin_z''
      have hspec_ez : Stacks.AlgebraicGeometry.Scheme.size
          (Spec (U₁.left.obj.residueField (e₁ z''))) < B.cutoff := by
        simpa [hz''] using hspec_z
      exact Stacks.AlgebraicGeometry.Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact
        f_res hspec_ez
    let κy₀ : Spec (πI.U.residueField y₀) ⟶ πI.U := πI.U.fromSpecResidueField y₀
    let j₀ : Spec (πI.U.residueField y₀) ⟶ V.left.obj := κy₀ ≫ qI
    let K₀ : Stacks.AlgebraicGeometry.BigFppfOver B V.left.obj V.left.property :=
      Stacks.AlgebraicGeometry.siteObject B V.left.obj V.left.property hspec_y₀ j₀
    let ξ₀_val : R.isomSpace.obj (op (Spec (πI.U.residueField y₀))) :=
      yonedaEquiv ((@yoneda Scheme.{u} _).map κy₀ ≫ πI.a)
    let ξ₀_pt : (StacksBridge.spaceRestriction B V.left.obj V.left.property
        R.isomSpace R.isomToBase).toFunctor.obj (op K₀) :=
      ⟨ξ₀_val, by
        rw [StacksBridge.mem_spaceRestriction_iff]
        have : ((@yoneda Scheme.{u} _).map κy₀ ≫ πI.a) ≫ R.isomToBase =
            (@yoneda Scheme.{u} _).map j₀ := by
          rw [Category.assoc]
          change (@yoneda Scheme.{u} _).map κy₀ ≫ (πI.a ≫ R.isomToBase) =
            (@yoneda Scheme.{u} _).map (κy₀ ≫ qI)
          rw [Functor.map_comp]
          congr 1
          exact (Functor.map_preimage (@yoneda Scheme.{u} _) (πI.a ≫ R.isomToBase)).symm
        have h1 := congrArg yonedaEquiv this
        rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map] at h1
        exact h1⟩
    let ξ₀ : yoneda.obj K₀ ⟶
        (StacksBridge.spaceRestriction B V.left.obj V.left.property
          R.isomSpace R.isomToBase).toFunctor :=
      yonedaEquiv.symm ξ₀_pt
    let ha₁_rep := ha₁.1
    let P₀ : Stacks.AlgebraicGeometry.BigFppfOver B V.left.obj V.left.property :=
      ha₁_rep.pullback (ξ₀ ≫ iR.inv)
    let fst₀ : yoneda.obj P₀ ⟶ yoneda.obj U₁ := ha₁_rep.fst (ξ₀ ≫ iR.inv)
    let snd₀ : P₀ ⟶ K₀ := ha₁_rep.snd (ξ₀ ≫ iR.inv)
    have hsq₀ : IsPullback fst₀ (yoneda.map snd₀) a₁ (ξ₀ ≫ iR.inv) :=
      ha₁_rep.isPullback (ξ₀ ≫ iR.inv)
    have h_et₀ : Etale snd₀.left.hom := ha₁.2 (ξ₀ ≫ iR.inv) fst₀ snd₀ hsq₀
    let sz'' : Spec (U''.residueField z'') ⟶ U'' := U''.fromSpecResidueField z''
    let K'' : Stacks.AlgebraicGeometry.BigFppfOver B V.left.obj V.left.property :=
      Stacks.AlgebraicGeometry.siteObject B V.left.obj V.left.property hspec_z''
        (sz'' ≫ e₁ ≫ U₁.hom.hom)
    let u₁ : K'' ⟶ U₁ := Over.homMk (ObjectProperty.homMk (sz'' ≫ e₁)) (by
      ext; change (sz'' ≫ e₁) ≫ U₁.hom.hom = sz'' ≫ e₁ ≫ U₁.hom.hom; exact Category.assoc _ _ _)
    let u₂_sch : Spec (U''.residueField z'') ⟶ Spec (πI.U.residueField y₀) :=
      Spec.map (e₂.residueFieldMap z'')
    have hu₂_comp : u₂_sch ≫ κy₀ = sz'' ≫ e₂ :=
      e₂.SpecMap_residueFieldMap_fromSpecResidueField z''
    have he_sch : e₂ ≫ qI = e₁ ≫ U₁.hom.hom := by
      apply yoneda.map_injective
      change yoneda.map (yoneda.preimage (hrI.fst ξ) ≫ yoneda.preimage (πI.a ≫ R.isomToBase)) =
        yoneda.map (hrI.snd ξ ≫ U₁.hom.hom)
      rw [Functor.map_comp, Functor.map_preimage, Functor.map_preimage,
        ← Category.assoc, (hrI.isPullback ξ).w, Category.assoc, Functor.map_comp]
      congr 1
      apply yonedaEquiv.injective
      have hξ : yonedaEquiv (ξ ≫ R.isomToBase) =
          (R.isomToBase.app (op U₁.left.obj)) ξ_pt := by
        rw [yonedaEquiv_comp]; simp [ξ]
      rw [hξ, yonedaEquiv_yoneda_map]
      exact (StacksBridge.mem_spaceRestriction_iff
        B V.left.obj V.left.property R.isomSpace R.isomToBase (op U₁) _).1
        ((a₁ ≫ iR.hom).app (op U₁) (𝟙 U₁)).property
    let u₂ : K'' ⟶ K₀ := Over.homMk (ObjectProperty.homMk u₂_sch) (by
      ext; change u₂_sch ≫ (κy₀ ≫ qI) = sz'' ≫ e₁ ≫ U₁.hom.hom
      rw [← Category.assoc, hu₂_comp, Category.assoc, he_sch])
    have hu_comm : yoneda.map u₁ ≫ a₁ = yoneda.map u₂ ≫ (ξ₀ ≫ iR.inv) := by
      have hcomp : yoneda.map u₁ ≫ a₁ ≫ iR.hom = yoneda.map u₂ ≫ ξ₀ := by
        apply yonedaEquiv.injective
        apply Subtype.ext
        rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_comp, yonedaEquiv_yoneda_map]
        have hL : ((a₁ ≫ iR.hom).app (op K'') u₁).val =
            (R.isomSpace.map (sz'' ≫ e₁).op) ξ_pt := by
          have := congrArg Subtype.val (NatTrans.naturality_apply (a₁ ≫ iR.hom) u₁.op (𝟙 U₁))
          rw [show ((yoneda.obj U₁).map u₁.op) (𝟙 U₁) = u₁ from Category.comp_id u₁] at this
          exact this
        have hR : ((ξ₀.app (op K'')) u₂).val =
            (R.isomSpace.map u₂_sch.op) ξ₀_val := by
          have := congrArg Subtype.val (NatTrans.naturality_apply ξ₀ u₂.op (𝟙 K₀))
          rw [show ((yoneda.obj K₀).map u₂.op) (𝟙 K₀) = u₂ from Category.comp_id u₂,
            show (ξ₀.app (op K₀)) (𝟙 K₀) = ξ₀_pt from yonedaEquiv.apply_symm_apply ξ₀_pt] at this
          exact this
        change ((a₁ ≫ iR.hom).app (op K'') u₁).val = ((ξ₀.app (op K'')) u₂).val
        rw [hL, hR]
        have hpb_e₂ : (@yoneda Scheme.{u} _).map e₂ ≫ πI.a =
            (@yoneda Scheme.{u} _).map e₁ ≫ ξ := by
          simpa [e₂, e₁] using (hrI.isPullback ξ).w
        have hL' : (R.isomSpace.map (sz'' ≫ e₁).op) ξ_pt =
            (@yonedaEquiv Scheme.{u} _ (Spec (U''.residueField z'')) R.isomSpace)
              ((@yoneda Scheme.{u} _).map (sz'' ≫ e₁) ≫ ξ) := by
          rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map]
          simp [ξ]
        have hR' : (R.isomSpace.map u₂_sch.op) ξ₀_val =
            (@yonedaEquiv Scheme.{u} _ (Spec (U''.residueField z'')) R.isomSpace)
              ((@yoneda Scheme.{u} _).map (u₂_sch ≫ κy₀) ≫ πI.a) := by
          rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map]
          have hnat := NatTrans.naturality_apply πI.a u₂_sch.op κy₀
          rw [show ((@yoneda Scheme.{u} _).obj πI.U).map u₂_sch.op κy₀ = u₂_sch ≫ κy₀ from rfl] at hnat
          exact hnat.symm
        rw [hL', hR', hu₂_comp, Functor.map_comp, Functor.map_comp,
          Category.assoc, Category.assoc, hpb_e₂]
      have h1 : (yoneda.map u₁ ≫ a₁ ≫ iR.hom) ≫ iR.inv =
          (yoneda.map u₂ ≫ ξ₀) ≫ iR.inv := congrArg (· ≫ iR.inv) hcomp
      have h_id : iR.hom ≫ iR.inv =
          𝟙 (Stacks.AlgebraicGeometry.Stack.isomSpaceOver B S hS Xb.val V y y).left :=
        iR.hom_inv_id
      have h_lhs : (yoneda.map u₁ ≫ a₁ ≫ iR.hom) ≫ iR.inv = yoneda.map u₁ ≫ a₁ := by
        ext T f
        exact congrArg (fun m => m.app T ((a₁.app T) (((yoneda.map u₁).app T) f))) h_id
      exact h_lhs.symm.trans (h1.trans (Category.assoc _ _ _))
    let u_lift : yoneda.obj K'' ⟶ yoneda.obj P₀ := hsq₀.lift (yoneda.map u₁) (yoneda.map u₂) hu_comm
    let pt'' : Spec (U''.residueField z'') := IsLocalRing.closedPoint _
    let w₀ : P₀.left.obj := (yoneda.preimage u_lift).left.hom pt''
    have h_fst_w₀ : (yoneda.preimage fst₀).left.hom w₀ = z := by
      have h1 : yoneda.preimage u_lift ≫ yoneda.preimage fst₀ = u₁ := by
        apply yoneda.map_injective
        rw [Functor.map_comp, Functor.map_preimage, Functor.map_preimage]
        exact hsq₀.lift_fst _ _ _
      have h2 : (yoneda.preimage fst₀).left.hom w₀ = (sz'' ≫ e₁) pt'' := by
        exact congrArg (fun f => f.left.hom pt'') h1
      rw [h2]
      change e₁ (sz'' pt'') = z
      rw [U''.fromSpecResidueField_apply z'' pt'', hz'']
    have : LocallyQuasiFinite snd₀.left.hom := by
      have := h_et₀; infer_instance
    have hfin_w₀ :
        @Module.Finite ((Spec (πI.U.residueField y₀)).residueField (snd₀.left.hom w₀))
          (P₀.left.obj.residueField w₀) _ _
          ((snd₀.left.hom.residueFieldMap w₀).hom.toAlgebra.toModule) :=
      Stacks.AlgebraicGeometry.residueField_finite_of_locallyQuasiFinite snd₀.left.hom w₀
    let g₀ : P₀.left.obj ⟶ U₁.left.obj := (yoneda.preimage fst₀).left.hom
    have hg₀_comp : g₀ ≫ U₁.hom.hom = snd₀.left.hom ≫ κy₀ ≫ qI := by
      have h1 := congrArg (fun m => m.hom) (Over.w (yoneda.preimage fst₀))
      have h2 := congrArg (fun m => m.hom) (Over.w snd₀)
      exact h1.trans h2.symm
    have hκ_pt : κy₀ (snd₀.left.hom w₀) = y₀ :=
      πI.U.fromSpecResidueField_apply y₀ (snd₀.left.hom w₀)
    have hκ_iso : IsIso (κy₀.residueFieldMap (snd₀.left.hom w₀)) :=
      Stacks.AlgebraicGeometry.isIso_residueFieldMap_fromSpecResidueField πI.U y₀
        (snd₀.left.hom w₀)
    have h_int_y₀ : (qI.residueFieldMap y₀).hom.IsIntegral :=
      RingHom.IsIntegral.of_finite (show (qI.residueFieldMap y₀).hom.Finite from hfin_y₀)
    have h_int_κ : (κy₀.residueFieldMap (snd₀.left.hom w₀)).hom.IsIntegral :=
      RingHom.isIntegral_of_surjective (κy₀.residueFieldMap (snd₀.left.hom w₀)).hom
        (ConcreteCategory.bijective_of_isIso _).2
    have h_int_w₀ : (snd₀.left.hom.residueFieldMap w₀).hom.IsIntegral :=
      RingHom.IsIntegral.of_finite
        (show (snd₀.left.hom.residueFieldMap w₀).hom.Finite from hfin_w₀)
    have h_int_cy : ((πI.U.residueFieldCongr hκ_pt.symm).hom).hom.IsIntegral :=
      RingHom.isIntegral_of_surjective ((πI.U.residueFieldCongr hκ_pt.symm).hom).hom
        (ConcreteCategory.bijective_of_isIso _).2
    have h_int_rhs : (qI.residueFieldMap y₀ ≫
        (πI.U.residueFieldCongr hκ_pt.symm).hom ≫
        κy₀.residueFieldMap (snd₀.left.hom w₀) ≫
        snd₀.left.hom.residueFieldMap w₀).hom.IsIntegral :=
      RingHom.IsIntegral.trans _ _ h_int_y₀
        (RingHom.IsIntegral.trans _ _ h_int_cy
          (RingHom.IsIntegral.trans _ _ h_int_κ h_int_w₀))
    let eq_v : V.left.obj.residueField (qI y₀) ≅ V.left.obj.residueField (U₁.hom.hom z) :=
      V.left.obj.residueFieldCongr hqI_y₀
    let ι : U₁.left.obj.residueField z ⟶ P₀.left.obj.residueField w₀ :=
      (U₁.left.obj.residueFieldCongr h_fst_w₀.symm).hom ≫ g₀.residueFieldMap w₀
    have h_sq_res : eq_v.hom ≫ U₁.hom.hom.residueFieldMap z ≫ ι =
        qI.residueFieldMap y₀ ≫
        (πI.U.residueFieldCongr hκ_pt.symm).hom ≫
        κy₀.residueFieldMap (snd₀.left.hom w₀) ≫
        snd₀.left.hom.residueFieldMap w₀ := by
      have hpt1 : (g₀ ≫ U₁.hom.hom) w₀ = qI y₀ := by
        change U₁.hom.hom (g₀ w₀) = qI y₀; rw [h_fst_w₀, hqI_y₀]
      have hpt2 : (snd₀.left.hom ≫ κy₀ ≫ qI) w₀ = qI y₀ := by
        change qI (κy₀ (snd₀.left.hom w₀)) = qI y₀; rw [hκ_pt]
      have h_lhs_eq : eq_v.hom ≫ U₁.hom.hom.residueFieldMap z ≫ ι =
          (V.left.obj.residueFieldCongr hpt1).inv ≫ (g₀ ≫ U₁.hom.hom).residueFieldMap w₀ := by
        rw [Scheme.Hom.residueFieldCongr_inv_residueFieldMap_comp g₀ U₁.hom.hom
          h_fst_w₀ hqI_y₀.symm hpt1]
        simp [eq_v, ι, Category.assoc]
      have h_rhs_eq : (V.left.obj.residueFieldCongr hpt2).inv ≫
          (snd₀.left.hom ≫ κy₀ ≫ qI).residueFieldMap w₀ =
          qI.residueFieldMap y₀ ≫
          (πI.U.residueFieldCongr hκ_pt.symm).hom ≫
          κy₀.residueFieldMap (snd₀.left.hom w₀) ≫
          snd₀.left.hom.residueFieldMap w₀ := by
        have hκq_pt : (κy₀ ≫ qI) (snd₀.left.hom w₀) = qI y₀ := by
          change qI (κy₀ (snd₀.left.hom w₀)) = qI y₀; rw [hκ_pt]
        rw [Scheme.Hom.residueFieldCongr_inv_residueFieldMap_comp snd₀.left.hom (κy₀ ≫ qI)
          rfl hκq_pt hpt2]
        rw [Scheme.Hom.residueFieldCongr_inv_residueFieldMap_comp κy₀ qI
          hκ_pt rfl hκq_pt]
        simp [Category.assoc]
      rw [h_lhs_eq, ← h_rhs_eq]
      exact Scheme.Hom.residueFieldCongr_inv_residueFieldMap_congr hg₀_comp hpt1 hpt2
    have h_comp_int : (ι.hom.comp (U₁.hom.hom.residueFieldMap z).hom).IsIntegral := by
      have h1 : ((eq_v.hom ≫ U₁.hom.hom.residueFieldMap z ≫ ι).hom).IsIntegral := by
        rw [h_sq_res]; exact h_int_rhs
      have h_eq_inv : eq_v.inv.hom.IsIntegral :=
        RingHom.isIntegral_of_surjective eq_v.inv.hom
          (ConcreteCategory.bijective_of_isIso eq_v.inv).2
      have h2 := RingHom.IsIntegral.trans _ _ h_eq_inv h1
      have heq_hom : (eq_v.hom ≫ U₁.hom.hom.residueFieldMap z ≫ ι).hom.comp eq_v.inv.hom =
          ι.hom.comp (U₁.hom.hom.residueFieldMap z).hom := by
        ext r
        change (eq_v.inv ≫ eq_v.hom ≫ U₁.hom.hom.residueFieldMap z ≫ ι).hom r = _
        rw [← Category.assoc, eq_v.inv_hom_id, Category.id_comp]
        rfl
      rw [← heq_hom]; exact h2
    exact RingHom.IsIntegral.tower_bot _ _ (RingHom.injective ι.hom) h_comp_int
  rw [isDiscrete_iff_discreteTopology, discreteTopology_iff_isOpen_singleton]
  intro ⟨z, hz⟩
  obtain ⟨_, ⟨V₀, hV₀, rfl⟩, hv₀, -⟩ :=
    V.left.obj.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ v) isOpen_univ
  obtain ⟨_, ⟨U₀, hU₀, rfl⟩, hz₀, hU₀_le⟩ :=
    U₁.left.obj.isBasis_affineOpens.exists_subset_of_mem_open
      (show z ∈ U₁.hom.hom ⁻¹' (V₀ : Set V.left.obj) by
        rw [Set.mem_preimage, show U₁.hom.hom z = v from hz]; exact hv₀)
      (U₁.hom.hom.continuous.isOpen_preimage _ V₀.isOpen)
  let R := Γ(V.left.obj, V₀)
  let A := Γ(U₁.left.obj, U₀)
  let φ : R ⟶ A := U₁.hom.hom.appLE V₀ U₀ hU₀_le
  let : Algebra R A := φ.hom.toAlgebra
  have hFT : Algebra.FiniteType R A :=
    LocallyOfFiniteType.finiteType_appLE U₁.hom.hom hV₀ hU₀ hU₀_le
  let p_v : PrimeSpectrum R := hV₀.isoSpec.hom ⟨v, hv₀⟩
  have h_isoSpec_comm : hU₀.isoSpec.hom ≫ Spec.map φ =
      U₁.hom.hom.resLE V₀ U₀ hU₀_le ≫ hV₀.isoSpec.hom := by
    rw [IsAffineOpen.isoSpec_hom hU₀, IsAffineOpen.isoSpec_hom hV₀]
    exact Scheme.Opens.toSpecΓ_SpecMap_appLE U₁.hom.hom V₀ U₀ hU₀_le
  let F := p_v.asIdeal.Fiber A
  have hNoeth_F : IsNoetherianRing F := Algebra.FiniteType.isNoetherianRing p_v.asIdeal.ResidueField F
  have h_field_of_int : ∀ (K : Type u) [Field K] (D : Type u) [CommRing D] [IsDomain D]
      [Algebra K D], Algebra.IsIntegral K D → IsField D := by
    intro K _ D _ _ _ _
    exact isField_of_isIntegral_of_isField' (R := K) (S := D) (Field.toIsField K)
  have hdim_F : Ring.KrullDimLE 0 F := by
    rw [Ring.krullDimLE_zero_iff]
    intro I hI
    have : I.IsPrime := hI
    have : IsDomain (F ⧸ I) := Ideal.Quotient.isDomain I
    have h_int_Q : Algebra.IsIntegral p_v.asIdeal.ResidueField (F ⧸ I) := by
      let q_A : PrimeSpectrum.comap φ.hom ⁻¹' {p_v} :=
        (PrimeSpectrum.preimageHomeomorphFiber R A p_v).symm ⟨I, hI⟩
      have h_ker_eq : (PrimeSpectrum.preimageHomeomorphFiber R A p_v q_A).asIdeal = I := by
        simp [q_A]
      let z' : U₁.left.obj := hU₀.fromSpec q_A.val
      have h_pv_from : hV₀.fromSpec p_v = v := by
        change (hV₀.isoSpec.hom ≫ hV₀.isoSpec.inv ≫ Scheme.Opens.ι V₀) ⟨v, hv₀⟩ = v
        rw [← Category.assoc, hV₀.isoSpec.hom_inv_id, Category.id_comp]
        rfl
      have hz'_map : U₁.hom.hom z' = v := by
        have hsq := congrArg (fun f => f q_A.val)
          (IsAffineOpen.SpecMap_appLE_fromSpec U₁.hom.hom hV₀ hU₀ hU₀_le)
        change hV₀.fromSpec ((Spec.map φ) q_A.val) = U₁.hom.hom z' at hsq
        rw [← hsq, show (Spec.map φ) q_A.val = p_v from q_A.property, h_pv_from]
      have h_int_z' : (U₁.hom.hom.residueFieldMap z').hom.IsIntegral :=
        h_int_res z' hz'_map
      have h_comap : q_A.val.asIdeal.comap (algebraMap R A) = p_v.asIdeal :=
        congrArg PrimeSpectrum.asIdeal q_A.property
      let f_res : p_v.asIdeal.ResidueField →ₐ[R] q_A.val.asIdeal.ResidueField :=
        Ideal.ResidueField.mapₐ p_v.asIdeal q_A.val.asIdeal (Algebra.ofId R A) h_comap.symm
      have h_f_res_int : f_res.toRingHom.IsIntegral := by
        let e_v : V.left.obj.residueField (hV₀.fromSpec p_v) ≅
            CommRingCat.of p_v.asIdeal.ResidueField :=
          Stacks.AlgebraicGeometry.IsAffineOpen.residueFieldIso hV₀ p_v
        let e_z' : U₁.left.obj.residueField z' ≅
            CommRingCat.of q_A.val.asIdeal.ResidueField :=
          Stacks.AlgebraicGeometry.IsAffineOpen.residueFieldIso hU₀ q_A.val
        let c_v : V.left.obj.residueField (hV₀.fromSpec p_v) ≅
            V.left.obj.residueField (U₁.hom.hom z') :=
          V.left.obj.residueFieldCongr (h_pv_from.trans hz'_map.symm)
        have h_comm_res : e_v.inv ≫ c_v.hom ≫ U₁.hom.hom.residueFieldMap z' ≫ e_z'.hom =
            CommRingCat.ofHom f_res.toRingHom := by
          have hpv_mem : hV₀.fromSpec p_v ∈ V₀ := by rw [h_pv_from]; exact hv₀
          have hqz_mem' : z' ∈ U₀ := (hU₀.isoSpec.inv q_A.val).property
          have h_uz_mem : U₁.hom.hom z' ∈ V₀ := by rw [hz'_map]; exact hv₀
          have h_eval_v := Stacks.AlgebraicGeometry.IsAffineOpen.evaluation_residueFieldIso_hom
            hV₀ p_v hpv_mem
          have h_eval_z' := Stacks.AlgebraicGeometry.IsAffineOpen.evaluation_residueFieldIso_hom
            hU₀ q_A.val hqz_mem'
          have h_eval_congr : ∀ {X : Scheme.{u}} {O : X.Opens} {x₁ x₂ : X}
              (hx₁ : x₁ ∈ O) (hx₂ : x₂ ∈ O) (he : x₁ = x₂),
              X.evaluation O x₁ hx₁ ≫ (X.residueFieldCongr he).hom =
                X.evaluation O x₂ hx₂ := by
            intro X O x₁ x₂ hx₁ hx₂ he; subst he; simp
          have hc : V.left.obj.evaluation V₀ (hV₀.fromSpec p_v) hpv_mem ≫ c_v.hom =
              V.left.obj.evaluation V₀ (U₁.hom.hom z') h_uz_mem :=
            h_eval_congr hpv_mem h_uz_mem (h_pv_from.trans hz'_map.symm)
          have h_nat_z' := Scheme.evaluation_naturality_assoc
            (f := (U₁.hom.hom : U₁.left.obj ⟶ V.left.obj)) z' h_uz_mem e_z'.hom
          have h_app : U₁.hom.hom.app V₀ ≫ U₁.left.obj.evaluation (U₁.hom.hom ⁻¹ᵁ V₀) z'
              h_uz_mem =
              φ ≫ U₁.left.obj.evaluation U₀ z' hqz_mem' := by
            simp [φ, Scheme.Hom.appLE, Scheme.evaluation, Category.assoc]
          have h_epi : Epi (CommRingCat.ofHom (algebraMap R p_v.asIdeal.ResidueField)) :=
            ⟨fun _ _ h => CommRingCat.hom_ext
              (Ideal.ResidueField.ringHom_ext (congrArg CommRingCat.Hom.hom h))⟩
          rw [← cancel_epi (CommRingCat.ofHom (algebraMap R p_v.asIdeal.ResidueField)),
            ← h_eval_v, Category.assoc, e_v.hom_inv_id_assoc]
          rw [← Category.assoc (V.left.obj.evaluation V₀ (hV₀.fromSpec p_v) hpv_mem) c_v.hom, hc]
          refine Eq.trans h_nat_z' ?_
          rw [← Category.assoc (U₁.hom.hom.app V₀), h_app, Category.assoc, h_eval_z']
          rw [h_eval_v]
          apply CommRingCat.hom_ext
          apply RingHom.ext
          intro r
          change algebraMap A q_A.val.asIdeal.ResidueField (φ.hom r) =
            f_res (algebraMap R p_v.asIdeal.ResidueField r)
          exact (Ideal.ResidueField.map_algebraMap p_v.asIdeal q_A.val.asIdeal
            (Algebra.ofId R A).toRingHom h_comap.symm r).symm
        have h_int_ev : e_v.inv.hom.IsIntegral :=
          RingHom.isIntegral_of_surjective e_v.inv.hom (ConcreteCategory.bijective_of_isIso _).2
        have h_int_cv : c_v.hom.hom.IsIntegral :=
          RingHom.isIntegral_of_surjective c_v.hom.hom (ConcreteCategory.bijective_of_isIso _).2
        have h_int_ez : e_z'.hom.hom.IsIntegral :=
          RingHom.isIntegral_of_surjective e_z'.hom.hom (ConcreteCategory.bijective_of_isIso _).2
        have h_int_all : (e_v.inv ≫ c_v.hom ≫ U₁.hom.hom.residueFieldMap z' ≫ e_z'.hom).hom.IsIntegral :=
          RingHom.IsIntegral.trans _ _ h_int_ev
            (RingHom.IsIntegral.trans _ _ h_int_cv
              (RingHom.IsIntegral.trans _ _ h_int_z' h_int_ez))
        rw [h_comm_res] at h_int_all
        exact h_int_all
      let π_F : F →ₐ[R] q_A.val.asIdeal.ResidueField :=
        Algebra.TensorProduct.lift f_res (IsScalarTower.toAlgHom R A q_A.val.asIdeal.ResidueField)
          (fun _ _ => Commute.all _ _)
      have h_ker : RingHom.ker π_F.toRingHom = I := by
        rw [← h_ker_eq]
        ext a
        have hmem : a ∈ ((PrimeSpectrum.preimageHomeomorphFiber R A p_v q_A).asIdeal : Set F) ↔
            π_F a = 0 := by
          have heq := PrimeSpectrum.coe_preimageHomeomorphFiber_apply_asIdeal R A p_v q_A
          exact Set.ext_iff.mp heq a
        exact hmem.symm
      have h_ker_int : ∀ {K L F' : Type u} [Field K] [Field L] [CommRing F']
          [Algebra K F'] (I' : Ideal F') [I'.IsPrime]
          (π : F' →+* L) (hker : RingHom.ker π = I')
          (h_int_π : (π.comp (algebraMap K F')).IsIntegral),
          Algebra.IsIntegral K (F' ⧸ I') := by
        intro K L F' _ _ _ _ I' _ π hker h_int_π
        let ι : F' ⧸ I' →+* L := Ideal.Quotient.lift I' π (fun a ha => by
          rw [← hker] at ha; exact ha)
        have h_inj : Function.Injective ι := by
          rw [injective_iff_map_eq_zero]
          intro x hx
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          rw [Ideal.Quotient.eq_zero_iff_mem, ← hker]
          exact hx
        have h_eq : ι.comp (algebraMap K (F' ⧸ I')) = π.comp (algebraMap K F') := rfl
        exact ⟨RingHom.IsIntegral.tower_bot _ _ h_inj (by rw [h_eq]; exact h_int_π)⟩
      have h_comp_eq : π_F.toRingHom.comp (algebraMap p_v.asIdeal.ResidueField F) =
          f_res.toRingHom := by
        apply RingHom.ext
        intro r
        change π_F (r ⊗ₜ[R] 1) = f_res r
        dsimp [π_F]
        rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
      exact h_ker_int I π_F.toRingHom h_ker (by rw [h_comp_eq]; exact h_f_res_int)
    exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient I).mpr
      (h_field_of_int p_v.asIdeal.ResidueField (F ⧸ I) h_int_Q)
  have hArt_F : IsArtinianRing F := isArtinianRing_iff_krullDimLE_zero.mpr hdim_F
  have hDisc_F : DiscreteTopology (PrimeSpectrum F) := inferInstance
  let e_fiber := PrimeSpectrum.preimageHomeomorphFiber R A p_v
  have hDisc_pre : DiscreteTopology (PrimeSpectrum.comap φ.hom ⁻¹' {p_v}) :=
    e_fiber.symm.discreteTopology
  let q_z : PrimeSpectrum A := hU₀.isoSpec.hom ⟨z, hz₀⟩
  have hqz_mem : q_z ∈ PrimeSpectrum.comap φ.hom ⁻¹' {p_v} := by
    change (Spec.map φ) q_z = p_v
    have h1 := congrArg (fun f => f ⟨z, hz₀⟩) h_isoSpec_comm
    change (Spec.map φ) (hU₀.isoSpec.hom ⟨z, hz₀⟩) =
      hV₀.isoSpec.hom (U₁.hom.hom.resLE V₀ U₀ hU₀_le ⟨z, hz₀⟩) at h1
    rw [h1]
    exact congrArg hV₀.isoSpec.hom (Subtype.ext
      ((congrArg (fun f => f ⟨z, hz₀⟩) (Scheme.Hom.resLE_comp_ι U₁.hom.hom hU₀_le)).trans
        (show U₁.hom.hom z = v from hz)))
  have h_open_sing : IsOpen ({(⟨q_z, hqz_mem⟩ : PrimeSpectrum.comap φ.hom ⁻¹' {p_v})} : Set _) :=
    isOpen_discrete _
  rw [isOpen_induced_iff] at h_open_sing
  obtain ⟨W₀, hW₀_open, hW₀_eq⟩ := h_open_sing
  let W₁ : Set U₁.left.obj := Subtype.val '' (hU₀.isoSpec.hom ⁻¹' W₀)
  have hW₁_open : IsOpen W₁ :=
    U₀.isOpen.isOpenMap_subtypeVal _ (hU₀.isoSpec.hom.continuous.isOpen_preimage W₀ hW₀_open)
  have hW₁_inter : Subtype.val ⁻¹' W₁ = ({⟨z, hz⟩} : Set (U₁.hom.hom ⁻¹' {v})) := by
    ext ⟨u, hu⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.mk.injEq, W₁, Set.mem_image]
    constructor
    · rintro ⟨⟨u', hu'⟩, hW', rfl⟩
      have hqu_mem : hU₀.isoSpec.hom ⟨u', hu'⟩ ∈ PrimeSpectrum.comap φ.hom ⁻¹' {p_v} := by
        change (Spec.map φ) (hU₀.isoSpec.hom ⟨u', hu'⟩) = p_v
        have h1 := congrArg (fun f => f ⟨u', hu'⟩) h_isoSpec_comm
        change (Spec.map φ) (hU₀.isoSpec.hom ⟨u', hu'⟩) =
          hV₀.isoSpec.hom (U₁.hom.hom.resLE V₀ U₀ hU₀_le ⟨u', hu'⟩) at h1
        rw [h1]
        exact congrArg hV₀.isoSpec.hom (Subtype.ext
          ((congrArg (fun f => f ⟨u', hu'⟩) (Scheme.Hom.resLE_comp_ι U₁.hom.hom hU₀_le)).trans
            (show U₁.hom.hom u' = v from hu)))
      have hmem_sing : (⟨hU₀.isoSpec.hom ⟨u', hu'⟩, hqu_mem⟩ :
          PrimeSpectrum.comap φ.hom ⁻¹' {p_v}) ∈ Subtype.val ⁻¹' W₀ := hW'
      rw [hW₀_eq] at hmem_sing
      have heq_q : hU₀.isoSpec.hom ⟨u', hu'⟩ = q_z := congrArg Subtype.val hmem_sing
      have heq_pt : (⟨u', hu'⟩ : U₀) = ⟨z, hz₀⟩ := by
        have h2 : (hU₀.isoSpec.hom ≫ hU₀.isoSpec.inv) ⟨u', hu'⟩ =
            (hU₀.isoSpec.hom ≫ hU₀.isoSpec.inv) ⟨z, hz₀⟩ := congrArg hU₀.isoSpec.inv heq_q
        rw [hU₀.isoSpec.hom_inv_id] at h2
        exact h2
      exact congrArg Subtype.val heq_pt
    · rintro rfl
      refine ⟨⟨u, hz₀⟩, ?_, rfl⟩
      change (⟨q_z, hqz_mem⟩ : PrimeSpectrum.comap φ.hom ⁻¹' {p_v}) ∈ Subtype.val ⁻¹' W₀
      rw [hW₀_eq]; rfl
  rw [isOpen_induced_iff]
  exact ⟨W₁, hW₁_open, hW₁_inter⟩

/-- Step 5b helper: a surjective morphism `f : schemeStack W ⟶ Xb` on the big fppf site lifts
every field-valued point `sx` of `X` whose source scheme lies in `B` to a point `w₀` of `W`
mapping to `[sx]` under `aW = pointTrans bW`. -/
private theorem exists_point_lift_of_surjective_chart
    (X : StackInGroupoids.{u}) (hX : IsAlgebraicStack X)
    (toBase : StackInGroupoids.Hom X (schemeStack (⊤_ Scheme.{u})))
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS : B.Contains (⊤_ Scheme.{u}))
    (hA : ∃ (A : SmoothAtlas X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (W : Stacks.AlgebraicGeometry.BigFppfOver B (⊤_ Scheme.{u}) hS)
    (f : Stacks.AlgebraicGeometry.Stack.schemeStack.{u, u} B (⊤_ Scheme.{u}) hS W ⟶
      (⟨StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hS ⟨X, toBase⟩,
        StacksBridge.isAlgebraicStack_toCatFiberedInGroupoids.{u, u} B (⊤_ Scheme.{u}) hS
          ⟨X, toBase⟩ hX hA⟩ :
        Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, u} B (⊤_ Scheme.{u}) hS))
    (hSurj : Stacks.AlgebraicGeometry.Stack.IsSurjective B (⊤_ Scheme.{u}) hS f)
    (bW : X.toSchPseudofunctor.obj (.mk (op W.left.obj)))
    (hstr_W : (⟨X, toBase⟩ : StackOver (⊤_ Scheme.{u})).str bW = W.hom.hom)
    (hβW : (StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hS ⟨X, toBase⟩).obj
      (f.hom.hom.toFunctor.obj (Over.mk (𝟙 W))) = ⟨⟨W, bW⟩, hstr_W⟩)
    (sx : StackFieldPoint X.toSchPseudofunctor) (hsx_in : B.Contains sx.S) :
    ∃ w₀ : W.left.obj,
      StackPoints.ofScheme (pointTrans X.toSchPseudofunctor W.left.obj bW) w₀ =
        (Quot.mk _ sx : StackPoints X) := by
  classical
  let S : Scheme.{u} := ⊤_ Scheme.{u}
  let 𝒳 : StackOver S := ⟨X, toBase⟩
  let Xb : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, u} B S hS :=
    ⟨StacksBridge.toCatFiberedInGroupoids B S hS 𝒳,
      StacksBridge.isAlgebraicStack_toCatFiberedInGroupoids.{u, u} B S hS 𝒳 hX hA⟩
  let G := StacksBridge.toCatFiberedInGroupoidsToObj B S hS 𝒳
  let f_fun := f.hom.hom.toFunctor
  let yW : Xb.val.val.obj := f_fun.obj (Over.mk (𝟙 W))
  let aW : StackInGroupoids.Hom (schemeStack W.left.obj) X :=
    pointTrans X.toSchPseudofunctor W.left.obj bW
  obtain ⟨k_sx, hk_sx, ⟨e_sx⟩⟩ := sx.isSpecOfField
  let sx_over : Stacks.AlgebraicGeometry.BigFppfOver B S hS :=
    Over.mk (show B.obj hsx_in ⟶ B.obj hS from ObjectProperty.homMk (terminal.from sx.S))
  let x_big : StacksBridge.ToBigFppfObj B S hS 𝒳 :=
    { base := sx_over
      fiber := sx.x
      str_eq := terminal.hom_ext _ _ }
  let px_obj : Xb.val.val.obj :=
    StacksBridge.toCatFiberedInGroupoidsObj B S hS x_big
  have hpx_over : Xb.val.val.p.obj px_obj = sx_over :=
    StacksBridge.toCatFiberedInGroupoids_p_obj B S hS x_big
  let px_fvp : Stacks.AlgebraicGeometry.Stack.FieldValuedPoint B S hS Xb.val.val :=
    { carrier := k_sx
      field := hk_sx.toField
      base := sx_over
      isSpec := e_sx
      obj := px_obj
      «over» := hpx_over }
  let px_cls := Stacks.AlgebraicGeometry.Stack.pointClass B S hS Xb.val.val
    (Classical.choose Xb.property) px_fvp
  obtain ⟨yw_cls, hyw_eq⟩ := hSurj px_cls
  obtain ⟨yw_fvp, rfl⟩ := Quotient.exists_rep yw_cls
  have h_comm : Stacks.AlgebraicGeometry.Stack.FieldValuedPoint.HasCommonExtension
      (Stacks.AlgebraicGeometry.Stack.fieldValuedPointMap B S hS _ f.hom.hom yw_fvp)
      px_fvp :=
    (Stacks.AlgebraicGeometry.Stack.class_eq_class_iff_hasCommonExtension
      B S hS Xb.val.val (Classical.choose Xb.property) _ _).mp hyw_eq
  obtain ⟨r_fvp, ⟨hr_w⟩, ⟨hr_x⟩⟩ := h_comm
  let g_w : yw_fvp.base.left.obj ⟶ W.left.obj :=
    (eqToHom yw_fvp.over.symm ≫ yw_fvp.obj.hom).left.hom
  let : Field yw_fvp.carrier := yw_fvp.field
  let pt_k : Spec (CommRingCat.of yw_fvp.carrier) :=
    ⟨⊥, Ideal.isPrime_bot⟩
  let pt_base : yw_fvp.base.left.obj := yw_fvp.isSpec.inv pt_k
  let w₀ : W.left.obj := g_w pt_base
  refine ⟨w₀, ?_⟩
  let i_rw : r_fvp.base.left.obj ⟶ yw_fvp.base.left.obj :=
    (eqToHom r_fvp.over.symm ≫ Xb.val.val.p.map hr_w ≫
      eqToHom (Stacks.AlgebraicGeometry.Stack.fieldValuedPointMap B S hS _ f.hom.hom
        yw_fvp).over).left.hom
  let i_rx : r_fvp.base.left.obj ⟶ sx.S :=
    (eqToHom r_fvp.over.symm ≫ Xb.val.val.p.map hr_x ≫ eqToHom hpx_over).left.hom
  let : Field r_fvp.carrier := r_fvp.field
  let g_r : r_fvp.base.left.obj ⟶ W.left.obj := i_rw ≫ g_w
  let pt_r : r_fvp.base.left.obj := r_fvp.isSpec.inv ⟨⊥, Ideal.isPrime_bot⟩
  have h_eq_pt : g_r pt_r = w₀ := by
    have : i_rw pt_r = pt_base := by
      have h_sub : Subsingleton (Spec (CommRingCat.of yw_fvp.carrier)) := inferInstance
      have h_eq : yw_fvp.isSpec.hom (i_rw pt_r) = yw_fvp.isSpec.hom pt_base :=
        Subsingleton.elim _ _
      have h_inv := congrArg (fun p => yw_fvp.isSpec.inv p) h_eq
      change (i_rw ≫ yw_fvp.isSpec.hom ≫ yw_fvp.isSpec.inv) pt_r =
        (yw_fvp.isSpec.hom ≫ yw_fvp.isSpec.inv) pt_base at h_inv
      rw [Iso.hom_inv_id, Category.comp_id] at h_inv
      exact h_inv
    exact congrArg g_w this
  let L_r : Scheme.{u} := Spec (r_fvp.base.left.obj.residueField pt_r)
  have hLr_isSpec : IsSpecOfField L_r :=
    ⟨r_fvp.base.left.obj.residueField pt_r, Field.toIsField _, ⟨Iso.refl _⟩⟩
  let j_w : L_r ⟶ Spec (W.left.obj.residueField w₀) :=
    Spec.map (g_r.residueFieldMap pt_r) ≫
      Spec.map (W.left.obj.residueFieldCongr h_eq_pt).inv
  let j_x : L_r ⟶ sx.S :=
    r_fvp.base.left.obj.fromSpecResidueField pt_r ≫ i_rx
  refine Quot.sound ⟨L_r, hLr_isSpec, j_w, j_x, ⟨?_⟩⟩
  let fr_r : L_r ⟶ r_fvp.base.left.obj := r_fvp.base.left.obj.fromSpecResidueField pt_r
  have hj_comp : j_w ≫ W.left.obj.fromSpecResidueField w₀ = fr_r ≫ g_r := by
    dsimp [j_w, fr_r]
    rw [Category.assoc, W.left.obj.residueFieldCongr_fromSpecResidueField h_eq_pt.symm,
      g_r.SpecMap_residueFieldMap_fromSpecResidueField pt_r]
  have e_id_bW : (aW.app ⟨op W.left.obj⟩).toFunctor.obj
      (ULift.up (Discrete.mk (𝟙 W.left.obj))) ≅ bW :=
    (Cat.Hom.toNatIso (X.toSchPseudofunctor.mapId (.mk (op W.left.obj)))).app bW
  have e_lhs_to_bW :
      (X.toSchPseudofunctor.map j_w.op.toLoc).toFunctor.obj
        ((X.toSchPseudofunctor.map (W.left.obj.fromSpecResidueField w₀).op.toLoc).toFunctor.obj
          ((aW.app ⟨op W.left.obj⟩).toFunctor.obj
            (ULift.up (Discrete.mk (𝟙 W.left.obj))))) ≅
      (X.toSchPseudofunctor.map fr_r.op.toLoc).toFunctor.obj
        ((X.toSchPseudofunctor.map i_rw.op.toLoc).toFunctor.obj
          ((X.toSchPseudofunctor.map g_w.op.toLoc).toFunctor.obj bW)) :=
    (X.toSchPseudofunctor.map j_w.op.toLoc).toFunctor.mapIso
      ((X.toSchPseudofunctor.map (W.left.obj.fromSpecResidueField w₀).op.toLoc).toFunctor.mapIso
        e_id_bW) ≪≫
      (Cat.Hom.toNatIso (X.toSchPseudofunctor.mapComp
        (W.left.obj.fromSpecResidueField w₀).op.toLoc j_w.op.toLoc)).symm.app bW ≪≫
      (eqToIso (congrArg (fun u => (X.toSchPseudofunctor.map u).toFunctor.obj bW) (by
        change (j_w ≫ W.left.obj.fromSpecResidueField w₀).op.toLoc =
          (fr_r ≫ g_r).op.toLoc
        rw [hj_comp]))) ≪≫
      (Cat.Hom.toNatIso (X.toSchPseudofunctor.mapComp g_r.op.toLoc fr_r.op.toLoc)).app bW ≪≫
      (X.toSchPseudofunctor.map fr_r.op.toLoc).toFunctor.mapIso
        ((Cat.Hom.toNatIso (X.toSchPseudofunctor.mapComp g_w.op.toLoc i_rw.op.toLoc)).app bW)
  let φ_yw : yw_fvp.obj ⟶ Over.mk (𝟙 W) :=
    Over.homMk yw_fvp.obj.hom (by simp)
  let f_φ : f_fun.obj yw_fvp.obj ⟶ yW := f_fun.map φ_yw
  let g_φ : G.obj (f_fun.obj yw_fvp.obj) ⟶ G.obj yW := G.map f_φ
  let g_rw : G.obj r_fvp.obj ⟶ G.obj (f_fun.obj yw_fvp.obj) := G.map hr_w
  let g_rx : G.obj r_fvp.obj ⟶ G.obj px_obj := G.map hr_x
  have h_o₁ : (G.obj r_fvp.obj).base = r_fvp.base :=
    (StacksBridge.toBigFppfProj_obj B S hS 𝒳 (G.obj r_fvp.obj)).symm.trans
      ((Functor.congr_obj (StacksBridge.toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒳)
        r_fvp.obj).trans r_fvp.over)
  have h_o₂ : (G.obj (f_fun.obj yw_fvp.obj)).base = yw_fvp.base :=
    (StacksBridge.toBigFppfProj_obj B S hS 𝒳 (G.obj (f_fun.obj yw_fvp.obj))).symm.trans
      ((Functor.congr_obj (StacksBridge.toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒳)
        (f_fun.obj yw_fvp.obj)).trans
        ((Functor.congr_obj f.hom.hom.w yw_fvp.obj).trans yw_fvp.over))
  have h_o₄ : G.obj px_obj = x_big :=
    StacksBridge.toCatFiberedInGroupoidsToObj_obj B S hS x_big
  have h_proj_base : ∀ {a b : StacksBridge.ToBigFppfObj B S hS 𝒳} (m : a ⟶ b),
      m.base = eqToHom (StacksBridge.toBigFppfProj_obj B S hS 𝒳 a).symm ≫
        (StacksBridge.toBigFppfProj B S hS 𝒳).map m ≫
        eqToHom (StacksBridge.toBigFppfProj_obj B S hS 𝒳 b) := by
    intro a b m
    rw [StacksBridge.toBigFppfProj_map]
    simp
  have h_eq_sand : ∀ {𝒞 : Type (u + 1)} [Category.{u} 𝒞]
      {A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ : 𝒞} (m : A₄ ⟶ B₁)
      (a₁ : A₁ = A₂) (a₂ : A₂ = A₃) (a₃ : A₃ = A₄)
      (b₁ : B₁ = B₂) (b₂ : B₂ = B₃) (b₃ : B₃ = B₄)
      {A₂' : 𝒞} (a₁' : A₁ = A₂') (a₂' : A₂' = A₄) (b' : B₁ = B₄),
      eqToHom a₁ ≫ (eqToHom a₂ ≫ (eqToHom a₃ ≫ m ≫ eqToHom b₁) ≫ eqToHom b₂) ≫ eqToHom b₃ =
      eqToHom a₁' ≫ (eqToHom a₂' ≫ m) ≫ eqToHom b' := by
    intro _ _ _ _ _ _ _ _ _ _ m a₁ a₂ a₃ b₁ b₂ b₃ _ a₁' a₂' b'
    subst a₁; subst a₂; subst a₃; subst b₁; subst b₂; subst b₃; subst a₁'; simp
  have h_eq_sand2 : ∀ {𝒞 : Type (u + 1)} [Category.{u} 𝒞]
      {A₁ A₂ A₃ B₁ B₂ B₃ : 𝒞} (m : A₃ ⟶ B₁)
      (a₁ : A₁ = A₂) (a₂ : A₂ = A₃) (b₁ : B₁ = B₂) (b₂ : B₂ = B₃)
      {A₂' B₂' : 𝒞} (a₁' : A₁ = A₂') (a₂' : A₂' = A₃) (b₁' : B₁ = B₂') (b₂' : B₂' = B₃),
      eqToHom a₁ ≫ (eqToHom a₂ ≫ m ≫ eqToHom b₁) ≫ eqToHom b₂ =
      eqToHom a₁' ≫ (eqToHom a₂' ≫ m ≫ eqToHom b₁') ≫ eqToHom b₂' := by
    intro _ _ _ _ _ _ _ _ m a₁ a₂ b₁ b₂ _ _ a₁' a₂' b₁' b₂'
    subst a₁; subst a₂; subst b₁; subst b₂; subst a₁'; subst b₁'; simp
  have hg_φ_base : g_φ.base =
      eqToHom h_o₂ ≫ (eqToHom yw_fvp.over.symm ≫ yw_fvp.obj.hom) ≫
        eqToHom (congrArg (·.base) hβW).symm := by
    have h1 := Functor.congr_hom
      (StacksBridge.toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒳) f_φ
    have h2 := Functor.congr_hom f.hom.hom.w φ_yw
    rw [h_proj_base g_φ]
    change eqToHom _ ≫ (StacksBridge.toCatFiberedInGroupoidsToObj B S hS 𝒳 ⋙
      StacksBridge.toBigFppfProj B S hS 𝒳).map f_φ ≫ eqToHom _ = _
    rw [h1]
    have h2' : Xb.val.val.p.map (f_fun.map φ_yw) =
        eqToHom (Functor.congr_obj f.hom.hom.w yw_fvp.obj) ≫
          yw_fvp.obj.hom ≫
          eqToHom (Functor.congr_obj f.hom.hom.w (Over.mk (𝟙 W))).symm := by
      dsimp [Functor.comp_obj, Functor.comp_map, BasedCategory.ofFunctor,
        Over.forget_map, φ_yw] at h2 ⊢
      exact h2
    change eqToHom _ ≫ (eqToHom _ ≫ Xb.val.val.p.map (f_fun.map φ_yw) ≫ eqToHom _) ≫ eqToHom _ = _
    rw [h2']
    exact h_eq_sand yw_fvp.obj.hom _ _ _ _ _ _ _ _ _
  have hg_rw_base : g_rw.base =
      eqToHom h_o₁ ≫ (eqToHom r_fvp.over.symm ≫ Xb.val.val.p.map hr_w ≫
        eqToHom (Stacks.AlgebraicGeometry.Stack.fieldValuedPointMap B S hS _ f.hom.hom
          yw_fvp).over) ≫ eqToHom h_o₂.symm := by
    have h1 := Functor.congr_hom
      (StacksBridge.toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒳) hr_w
    rw [h_proj_base g_rw]
    change eqToHom _ ≫ (StacksBridge.toCatFiberedInGroupoidsToObj B S hS 𝒳 ⋙
      StacksBridge.toBigFppfProj B S hS 𝒳).map hr_w ≫ eqToHom _ = _
    rw [h1]
    exact h_eq_sand2 (Xb.val.val.p.map hr_w) _ _ _ _ _ _ _ _
  have hg_rx_base : g_rx.base =
      eqToHom h_o₁ ≫ (eqToHom r_fvp.over.symm ≫ Xb.val.val.p.map hr_x ≫
        eqToHom hpx_over) ≫ eqToHom (congrArg (·.base) h_o₄).symm := by
    have h1 := Functor.congr_hom
      (StacksBridge.toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒳) hr_x
    rw [h_proj_base g_rx]
    change eqToHom _ ≫ (StacksBridge.toCatFiberedInGroupoidsToObj B S hS 𝒳 ⋙
      StacksBridge.toBigFppfProj B S hS 𝒳).map hr_x ≫ eqToHom _ = _
    rw [h1]
    exact h_eq_sand2 (Xb.val.val.p.map hr_x) _ _ _ _ _ _ _ _
  have h_transp :
      ∀ (o₁ o₂ o₃ o₄ : StacksBridge.ToBigFppfObj B S hS 𝒳)
        (ho₁ : o₁.base = r_fvp.base)
        (ho₂ : o₂.base = yw_fvp.base)
        (ho₃ : o₃ = ⟨⟨W, bW⟩, hstr_W⟩)
        (ho₄ : o₄ = x_big)
        (m_φ : o₂ ⟶ o₃) (m_rw : o₁ ⟶ o₂) (m_rx : o₁ ⟶ o₄)
        (hm_φ : m_φ.base = eqToHom ho₂ ≫ (eqToHom yw_fvp.over.symm ≫ yw_fvp.obj.hom) ≫
          eqToHom (congrArg (·.base) ho₃).symm)
        (hm_rw : m_rw.base = eqToHom ho₁ ≫ (eqToHom r_fvp.over.symm ≫ Xb.val.val.p.map hr_w ≫
          eqToHom (Stacks.AlgebraicGeometry.Stack.fieldValuedPointMap B S hS _ f.hom.hom
            yw_fvp).over) ≫ eqToHom ho₂.symm)
        (hm_rx : m_rx.base = eqToHom ho₁ ≫ (eqToHom r_fvp.over.symm ≫ Xb.val.val.p.map hr_x ≫
          eqToHom hpx_over) ≫ eqToHom (congrArg (·.base) ho₄).symm),
        Nonempty ((X.toSchPseudofunctor.map i_rw.op.toLoc).toFunctor.obj
          ((X.toSchPseudofunctor.map g_w.op.toLoc).toFunctor.obj bW) ≅
          (X.toSchPseudofunctor.map i_rx.op.toLoc).toFunctor.obj sx.x) := by
    rintro ⟨⟨B₁, x₁⟩, s₁⟩ ⟨⟨B₂, x₂⟩, s₂⟩ o₃ o₄ ho₁ ho₂ ho₃ ho₄ m_φ m_rw m_rx hm_φ hm_rw hm_rx
    dsimp only at ho₁ ho₂
    subst ho₁; subst ho₂; subst ho₃; subst ho₄
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hm_φ hm_rw hm_rx
    have hφ_eq : m_φ.base.left.hom = g_w := congrArg (fun m => m.left.hom) hm_φ
    have hrw_eq : m_rw.base.left.hom = i_rw := congrArg (fun m => m.left.hom) hm_rw
    have hrx_eq : m_rx.base.left.hom = i_rx := congrArg (fun m => m.left.hom) hm_rx
    have h_iso_φ : IsIso m_φ.fiber := @IsGroupoid.all_isIso _ _ (X.isGroupoid _) _ _ m_φ.fiber
    have h_iso_rw : IsIso m_rw.fiber := @IsGroupoid.all_isIso _ _ (X.isGroupoid _) _ _ m_rw.fiber
    have h_iso_rx : IsIso m_rx.fiber := @IsGroupoid.all_isIso _ _ (X.isGroupoid _) _ _ m_rx.fiber
    let e1 : (X.toSchPseudofunctor.map (m_rw.base.left.hom).op.toLoc).toFunctor.obj
        ((X.toSchPseudofunctor.map (m_φ.base.left.hom).op.toLoc).toFunctor.obj bW) ≅
        (X.toSchPseudofunctor.map (m_rx.base.left.hom).op.toLoc).toFunctor.obj sx.x :=
      (X.toSchPseudofunctor.map (m_rw.base.left.hom).op.toLoc).toFunctor.mapIso
        (@asIso _ _ _ _ m_φ.fiber h_iso_φ).symm ≪≫
        (@asIso _ _ _ _ m_rw.fiber h_iso_rw).symm ≪≫
        (@asIso _ _ _ _ m_rx.fiber h_iso_rx)
    rw [hφ_eq, hrw_eq, hrx_eq] at e1
    exact ⟨e1⟩
  have e_gw_to_rx :
      (X.toSchPseudofunctor.map i_rw.op.toLoc).toFunctor.obj
        ((X.toSchPseudofunctor.map g_w.op.toLoc).toFunctor.obj bW) ≅
      (X.toSchPseudofunctor.map i_rx.op.toLoc).toFunctor.obj sx.x :=
    Classical.choice (h_transp (G.obj r_fvp.obj) (G.obj (f_fun.obj yw_fvp.obj)) (G.obj yW)
      (G.obj px_obj) h_o₁ h_o₂ hβW h_o₄ g_φ g_rw g_rx hg_φ_base hg_rw_base hg_rx_base)
  have h_comp_rx :
      (X.toSchPseudofunctor.map fr_r.op.toLoc).toFunctor.obj
        ((X.toSchPseudofunctor.map i_rx.op.toLoc).toFunctor.obj sx.x) ≅
      (X.toSchPseudofunctor.map j_x.op.toLoc).toFunctor.obj sx.x :=
    (Cat.Hom.toNatIso (X.toSchPseudofunctor.mapComp i_rx.op.toLoc fr_r.op.toLoc)).symm.app sx.x
  exact e_lhs_to_bW ≪≫
    (X.toSchPseudofunctor.map fr_r.op.toLoc).toFunctor.mapIso e_gw_to_rx ≪≫
    h_comp_rx

/-- Step 5c sub-helper 1: extract an étale presentation `h₀ : E₀ ⟶ A0.U` of `W ×_X A0.U` that
is flat, locally of finite presentation, and locally quasi-finite, from the site-level
properties `hFlat`, `hLfp`, `hQf` of `f : schemeStack W ⟶ Xb`. -/
private theorem exists_atlas_props_over_smoothAtlas
    (X : StackInGroupoids.{u}) (hX : IsAlgebraicStack X)
    (toBase : StackInGroupoids.Hom X (schemeStack (⊤_ Scheme.{u})))
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS : B.Contains (⊤_ Scheme.{u}))
    (A0 : SmoothAtlas X.toSchPseudofunctor) (hA0 : B.Contains A0.U)
    (hA : ∃ (A : SmoothAtlas X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (W : Stacks.AlgebraicGeometry.BigFppfOver B (⊤_ Scheme.{u}) hS)
    (f : Stacks.AlgebraicGeometry.Stack.schemeStack.{u, u} B (⊤_ Scheme.{u}) hS W ⟶
      (⟨StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hS ⟨X, toBase⟩,
        StacksBridge.isAlgebraicStack_toCatFiberedInGroupoids.{u, u} B (⊤_ Scheme.{u}) hS
          ⟨X, toBase⟩ hX hA⟩ :
        Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, u} B (⊤_ Scheme.{u}) hS))
    (hFlat : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsFlat B (⊤_ Scheme.{u}) hS f)
    (hLfp : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsLocallyOfFinitePresentation
      B (⊤_ Scheme.{u}) hS f)
    (hQf : Stacks.AlgebraicGeometry.Stack.IsLocallyQuasiFinite B (⊤_ Scheme.{u}) hS f.hom)
    (bW : X.toSchPseudofunctor.obj (.mk (op W.left.obj)))
    (hstr_W : (⟨X, toBase⟩ : StackOver (⊤_ Scheme.{u})).str bW = W.hom.hom)
    (hβW : (StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hS ⟨X, toBase⟩).obj
      (f.hom.hom.toFunctor.obj (Over.mk (𝟙 W))) = ⟨⟨W, bW⟩, hstr_W⟩) :
    ∃ (R₀ : SpaceRep (pointTrans X.toSchPseudofunctor W.left.obj bW) A0.map)
      (π₀ : EtalePresentation R₀.space),
      Flat (yoneda.preimage (π₀.a ≫ R₀.toBase)) ∧
      LocallyOfFinitePresentation (yoneda.preimage (π₀.a ≫ R₀.toBase)) ∧
      LocallyQuasiFinite (yoneda.preimage (π₀.a ≫ R₀.toBase)) := by
  classical
  let S : Scheme.{u} := ⊤_ Scheme.{u}
  let 𝒳 : StackOver S := ⟨X, toBase⟩
  let Xb : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, u} B S hS :=
    ⟨StacksBridge.toCatFiberedInGroupoids B S hS 𝒳,
      StacksBridge.isAlgebraicStack_toCatFiberedInGroupoids.{u, u} B S hS 𝒳 hX hA⟩
  let aW : StackInGroupoids.Hom (schemeStack W.left.obj) X :=
    pointTrans X.toSchPseudofunctor W.left.obj bW
  -- Pick `R₀` by swapping `R_W : SpaceRep A0.map aW`, so `k₀ : E₀ ⟶ W.left.obj` is `Smooth`.
  obtain ⟨R_W, π_W, h_W_smooth⟩ := A0.isSmooth.2.2 W.left.obj aW
  let R₀ : SpaceRep aW A0.map := R_W.swap
  let π₀ : EtalePresentation R₀.space :=
    { U := π_W.U
      a := π_W.a ≫ eqToHom R_W.swap_space.symm
      isEtaleAtlas := π_W.isEtaleAtlas.comp_iso (eqToIso R_W.swap_space.symm) }
  let h₀ : π₀.U ⟶ A0.U := yoneda.preimage (π₀.a ≫ R₀.toBase)
  let k₀ : π₀.U ⟶ W.left.obj := yoneda.preimage (π₀.a ≫ R₀.toSource)
  have hk₀_smooth : Smooth k₀ := by
    have hk₀_eq : k₀ = yoneda.preimage (π_W.a ≫ R_W.toBase) := by
      dsimp only [k₀, π₀]
      rw [R_W.swap_toSource, Category.assoc, ← Category.assoc (eqToHom R_W.swap_space.symm),
        eqToHom_trans, eqToHom_refl, Category.id_comp]
    rw [hk₀_eq]
    exact h_W_smooth
  have hk₀_lft : LocallyOfFiniteType k₀ := inferInstance
  -- Extract relative properties of `f : schemeStack W ⟶ Xb` on the big fppf site `B`.
  have hf_rep : Stacks.AlgebraicGeometry.Stack.IsRepresentableByAlgebraicSpaces B S hS f.hom.hom :=
    Stacks.AlgebraicGeometry.Stack.EtaleLocalStructure.isRepresentableByAlgebraicSpaces_schemeStack_hom
      B S hS f
  have hFlat_rel :=
    Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.hasRelativeProperty_isFlat_of_isFlat
      B S hS f hf_rep hFlat
  have : (Stacks.AlgebraicGeometry.Stack.spaceProperty B S hS
      (fun _ _ h => Stacks.AlgebraicGeometry.Space.IsLocallyOfFinitePresentation B S hS h)).IsStableUnderBaseChange :=
    Stacks.AlgebraicGeometry.Space.isLocallyOfFinitePresentation_isStableUnderBaseChange B S hS
  have : (Stacks.AlgebraicGeometry.Stack.spaceProperty B S hS
      (fun _ _ h => Stacks.AlgebraicGeometry.Space.IsLocallyOfFinitePresentation B S hS h)).IsLocalAtTarget
      (Stacks.AlgebraicGeometry.Space.Topology.fppf.precoverage.{u, u} B S hS) :=
    Stacks.AlgebraicGeometry.Space.isLocallyOfFinitePresentation_isLocalAtTarget_fppf B S hS
  have hLfp_rel :=
    (Stacks.AlgebraicGeometry.Stack.hasPropertyOnEverySmoothDiagram_iff_relative.{u, u, u} B S hS
      (fun _ _ h => Stacks.AlgebraicGeometry.Space.IsLocallyOfFinitePresentation B S hS h)
      (Stacks.AlgebraicGeometry.Space.isSmoothLocalOnSourceAndTarget_locallyOfFinitePresentation B S hS)
      (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, u} B S hS W).property
      Xb.property f.hom hf_rep).1 hLfp
  -- Evaluate `hf_rep`, `hFlat_rel`, `hLfp_rel`, `hQf` at `A0_over` and compare with `spaceRestriction R₀`.
  let A0_over : Stacks.AlgebraicGeometry.BigFppfOver B S hS :=
    Stacks.AlgebraicGeometry.siteObject B S hS hA0 (terminal.from A0.U)
  have hA0_str : ∀ (T : Scheme.{u}) (h : T ⟶ A0.U),
      𝒳.str ((A0.map.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ A0.U)) from ⟨⟨h⟩⟩)) = h ≫ A0_over.hom.hom :=
    fun _ _ => terminal.hom_ext _ _
  let F_B := (StacksBridge.spaceRestriction B A0.U hA0 R₀.space R₀.toBase).toFunctor
  -- Unpack `Xb.val` via `toCatFiberedInGroupoids_val` to identify `Xb.val.val` with `ToBigFppfObj`.
  have h_site_props :
      Stacks.AlgebraicGeometry.Space.HoldsOnEveryEtaleChart B A0.U hA0 (@Flat.{u})
        (Stacks.AlgebraicGeometry.Space.toYonedaId B A0.U hA0 F_B) ∧
      Stacks.AlgebraicGeometry.Space.HoldsOnEveryEtaleChart B A0.U hA0
        (@LocallyOfFinitePresentation.{u})
        (Stacks.AlgebraicGeometry.Space.toYonedaId B A0.U hA0 F_B) ∧
      Stacks.AlgebraicGeometry.Space.HoldsOnEveryEtaleChart B A0.U hA0
        ((@LocallyOfFiniteType.{u}) ⊓ (@LocallyQuasiFinite.{u}))
        (Stacks.AlgebraicGeometry.Space.toYonedaId B A0.U hA0 F_B) := by
    -- Helper that works once `E_base = ⟨ToBigFppfObj, toBigFppfProj⟩` is substituted.
    have h_core : ∀ (E_base : BasedCategory.{u, u + 1, u, u + 1}
          (Stacks.AlgebraicGeometry.BigFppfOver B S hS))
        (hE_fib : Stacks.CategoryTheory.Functor.IsFiberedInGroupoids E_base.p)
        (hE_eq : E_base =
          { obj := StacksBridge.ToBigFppfObj B S hS 𝒳
            p := StacksBridge.toBigFppfProj B S hS 𝒳 })
        (G_obj : E_base.obj ⥤ StacksBridge.ToBigFppfObj B S hS 𝒳)
        (hG_eq : HEq G_obj (𝟭 (StacksBridge.ToBigFppfObj B S hS 𝒳)))
        (f_hom : Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS W ⟶
          Stacks.CategoryTheory.CatFiberedInGroupoids.mk E_base hE_fib)
        (hf_r : Stacks.AlgebraicGeometry.Stack.IsRepresentableByAlgebraicSpaces B S hS f_hom.hom)
        (hFl : Stacks.AlgebraicGeometry.Stack.HasRelativeProperty.{u, u, u + 1, u} B S hS
          (fun ⦃X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS⦄ (g : X ⟶ Y) =>
            Stacks.AlgebraicGeometry.Space.IsFlat B S hS g.hom) f_hom hf_r)
        (hLp : Stacks.AlgebraicGeometry.Stack.HasRelativeProperty.{u, u, u + 1, u} B S hS
          (Stacks.AlgebraicGeometry.Stack.spaceProperty B S hS
            (fun _ _ h => Stacks.AlgebraicGeometry.Space.IsLocallyOfFinitePresentation B S hS h))
          f_hom hf_r)
        (hQ : Stacks.AlgebraicGeometry.Stack.IsLocallyQuasiFinite B S hS f_hom)
        (hf_obj : G_obj.obj (f_hom.hom.toFunctor.obj (Over.mk (𝟙 W))) =
          (⟨⟨W, bW⟩, hstr_W⟩ : StacksBridge.ToBigFppfObj B S hS 𝒳)),
        Stacks.AlgebraicGeometry.Space.HoldsOnEveryEtaleChart B A0.U hA0 (@Flat.{u})
          (Stacks.AlgebraicGeometry.Space.toYonedaId B A0.U hA0 F_B) ∧
        Stacks.AlgebraicGeometry.Space.HoldsOnEveryEtaleChart B A0.U hA0
          (@LocallyOfFinitePresentation.{u})
          (Stacks.AlgebraicGeometry.Space.toYonedaId B A0.U hA0 F_B) ∧
        Stacks.AlgebraicGeometry.Space.HoldsOnEveryEtaleChart B A0.U hA0
          ((@LocallyOfFiniteType.{u}) ⊓ (@LocallyQuasiFinite.{u}))
          (Stacks.AlgebraicGeometry.Space.toYonedaId B A0.U hA0 F_B) := by
      intro E_base hE_fib hE_eq G_obj hG_eq f_hom hf_r hFl hLp hQ hf_obj
      subst hE_eq
      have hG_id : G_obj = 𝟭 (StacksBridge.ToBigFppfObj B S hS 𝒳) := eq_of_heq hG_eq
      subst hG_id
      have hf_obj_eq : f_hom.hom.toFunctor.obj (Over.mk (𝟙 W)) = ⟨⟨W, bW⟩, hstr_W⟩ := hf_obj
      let y_A0 : Stacks.AlgebraicGeometry.BigFppfOver B A0.U hA0 ⥤
          StacksBridge.ToBigFppfObj B S hS 𝒳 :=
        StacksBridge.mrPointFunctor B S hS 𝒳 hA0 A0_over.hom.hom A0.map hA0_str
      have hy_A0 : y_A0 ⋙ StacksBridge.toBigFppfProj B S hS 𝒳 = Over.map A0_over.hom :=
        StacksBridge.mrPointFunctor_comp_proj B S hS 𝒳 hA0 A0_over.hom.hom A0.map hA0_str
      obtain ⟨F₀, hF₀, ⟨e₀⟩⟩ := hf_r A0_over y_A0 hy_A0
      -- Obtain `Space` properties on `F₀` over `A0.U`.
      have hF₀_flat : Stacks.AlgebraicGeometry.Space.HoldsOnEveryEtaleChart B A0.U hA0 (@Flat.{u})
          (Stacks.AlgebraicGeometry.Space.toYonedaId B A0.U hA0 F₀) :=
        (Stacks.AlgebraicGeometry.Stack.holdsOnEveryEtaleChart_algebraicSpaceMap_iff_toYonedaId
          (@Flat.{u}) A0_over F₀ hF₀).mp (hFl A0_over y_A0 hy_A0 F₀ hF₀ ⟨e₀⟩)
      have hF₀_lfp : Stacks.AlgebraicGeometry.Space.HoldsOnEveryEtaleChart B A0.U hA0
          (@LocallyOfFinitePresentation.{u})
          (Stacks.AlgebraicGeometry.Space.toYonedaId B A0.U hA0 F₀) :=
        (Stacks.AlgebraicGeometry.Stack.holdsOnEveryEtaleChart_algebraicSpaceMap_iff_toYonedaId
          (@LocallyOfFinitePresentation.{u}) A0_over F₀ hF₀).mp
          (hLp A0_over y_A0 hy_A0 F₀ hF₀ ⟨e₀⟩)
      have hF₀_lqf : Stacks.AlgebraicGeometry.Space.HoldsOnEveryEtaleChart B A0.U hA0
          ((@LocallyOfFiniteType.{u}) ⊓ (@LocallyQuasiFinite.{u}))
          (Stacks.AlgebraicGeometry.Space.toYonedaId B A0.U hA0 F₀) :=
        (Stacks.AlgebraicGeometry.Stack.holdsOnEveryEtaleChart_algebraicSpaceMap_iff_toYonedaId
          ((@LocallyOfFiniteType.{u}) ⊓ (@LocallyQuasiFinite.{u})) A0_over F₀ hF₀).mp
          (hQ A0_over y_A0 hy_A0 F₀ hF₀ ⟨e₀⟩)
      -- Compare `TwoFibreProductOver` of `(y_A0, f_hom)` with `spaceRestriction R₀` via `mapSndEquivalenceOver`.
      let 𝒲 : StackOver S := ⟨schemeStack W.left.obj, schemeStackMap W.hom.hom⟩
      let pW : StackOver.Hom 𝒲 𝒳 := StackOver.Hom.mk' aW (fun _ _ => terminal.hom_ext _ _)
      let c : Over W ⥤ StacksBridge.ToBigFppfObj B S hS 𝒲 :=
        { obj := fun o =>
            ⟨⟨o.left, show ULift.{u + 1} (Discrete (o.left.left.obj ⟶ W.left.obj)) from
              ⟨⟨o.hom.left.hom⟩⟩⟩, terminal.hom_ext _ _⟩
          map := fun {o₁ o₂} g =>
            ⟨g.left, homOfEq (yoneda.obj W.left.obj) (by
              change o₁.hom.left.hom = g.left.left.hom ≫ o₂.hom.left.hom
              exact (congrArg (fun m => m.left.hom) (Over.w g)).symm)⟩
          map_id := fun _ => StacksBridge.ToBigFppfHom.ext rfl
            (@Subsingleton.elim _
              (instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
                (F := yoneda.obj W.left.obj) (T := _) _ _) _ _)
          map_comp := fun _ _ => StacksBridge.ToBigFppfHom.ext rfl
            (@Subsingleton.elim _
              (instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
                (F := yoneda.obj W.left.obj) (T := _) _ _) _ _) }
      let d : StacksBridge.ToBigFppfObj B S hS 𝒲 ⥤ Over W :=
        { obj := fun a => Over.mk (Over.homMk (ObjectProperty.homMk a.fiber.down.as)
            (by ext; exact terminal.hom_ext _ _))
          map := fun {a₁ a₂} m => Over.homMk m.base
            (by ext; exact (hom_eq (yoneda.obj W.left.obj) m.fiber).symm)
          map_id := fun _ => by ext; rfl
          map_comp := fun _ _ => by ext; rfl }
      have hc : c ⋙ StacksBridge.toBigFppfProj B S hS 𝒲 = Over.forget W :=
        CategoryTheory.Functor.ext
          (fun o => StacksBridge.toBigFppfProj_obj B S hS 𝒲 (c.obj o))
          (fun {o₁ o₂} g => by simp [StacksBridge.toBigFppfProj_map, c])
      have hd : d ⋙ Over.forget W = StacksBridge.toBigFppfProj B S hS 𝒲 :=
        CategoryTheory.Functor.ext
          (fun a => (StacksBridge.toBigFppfProj_obj B S hS 𝒲 a).symm)
          (fun {a₁ a₂} m => by simp [StacksBridge.toBigFppfProj_map, d])
      have hcd : c ⋙ d = 𝟭 (Over W) :=
        CategoryTheory.Functor.ext
          (fun o => by
            cases o with | mk left right hom =>
            cases right
            congr 1)
          (fun {o₁ o₂} g => by
            ext; simp [c, d])
      have hdc : d ⋙ c = 𝟭 (StacksBridge.ToBigFppfObj B S hS 𝒲) :=
        CategoryTheory.Functor.ext
          (fun _ => rfl)
          (fun {a₁ a₂} m => by
            refine StacksBridge.ToBigFppfHom.ext ?_ ?_
            · change m.base = (eqToHom rfl ≫ m ≫ eqToHom rfl).base
              simp
            · exact @Subsingleton.elim _
                (instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
                  (F := yoneda.obj W.left.obj) (T := _) _ _) _ _)
      let Fw : Over W ⥤ StacksBridge.ToBigFppfObj B S hS 𝒳 := f_hom.hom.toFunctor
      let Fq := StacksBridge.toBigFppfFunctor B S hS pW
      have hFq_proj : Fq ⋙ StacksBridge.toBigFppfProj B S hS 𝒳 =
          StacksBridge.toBigFppfProj B S hS 𝒲 :=
        StacksBridge.toBigFppfFunctor_comp_proj B S hS pW
      have hcFq_proj : (c ⋙ Fq) ⋙ StacksBridge.toBigFppfProj B S hS 𝒳 = Over.forget W := by
        rw [Functor.assoc, hFq_proj, hc]
      -- Construct vertical iso `γ : Fw ≅ c ⋙ Fq` via `exists_verticalIso_of_isTerminal`.
      let oneW : Over W := Over.mk (𝟙 W)
      let e_top : bW ≅ (aW.app (.mk (op W.left.obj))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (W.left.obj ⟶ W.left.obj)) from ⟨⟨𝟙 W.left.obj⟩⟩) :=
        (Cat.Hom.toNatIso (X.toSchPseudofunctor.mapId (.mk (op W.left.obj)))).symm.app bW
      have hFq_oneW : (c ⋙ Fq).obj oneW =
          ⟨⟨W, (aW.app (.mk (op W.left.obj))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (W.left.obj ⟶ W.left.obj)) from ⟨⟨𝟙 W.left.obj⟩⟩)⟩,
            (pW.str_app W.left.obj _).trans (c.obj oneW).str_eq⟩ :=
        StacksBridge.toBigFppfFunctor_obj B S hS pW (c.obj oneW)
      let θ₀_mid : (⟨⟨W, bW⟩, hstr_W⟩ : StacksBridge.ToBigFppfObj B S hS 𝒳) ⟶
          ⟨⟨W, (aW.app (.mk (op W.left.obj))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (W.left.obj ⟶ W.left.obj)) from ⟨⟨𝟙 W.left.obj⟩⟩)⟩,
            (pW.str_app W.left.obj _).trans (c.obj oneW).str_eq⟩ :=
        ⟨𝟙 W, e_top.hom ≫
          (Cat.Hom.toNatIso (X.toSchPseudofunctor.mapId (.mk (op W.left.obj)))).inv.app _⟩
      let θ₀_raw : (⟨⟨W, bW⟩, hstr_W⟩ : StacksBridge.ToBigFppfObj B S hS 𝒳) ⟶
          (c ⋙ Fq).obj oneW :=
        θ₀_mid ≫ eqToHom hFq_oneW.symm
      let θ₀ : Fw.obj oneW ⟶ (c ⋙ Fq).obj oneW := eqToHom hf_obj_eq ≫ θ₀_raw
      have hθ₀ : (StacksBridge.toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 W) θ₀ := by
        refine IsHomLift.of_fac' (StacksBridge.toBigFppfProj B S hS 𝒳) (𝟙 W) θ₀
          (by rw [hf_obj_eq]; exact StacksBridge.toBigFppfProj_obj B S hS 𝒳 _)
          (by rw [hFq_oneW]; exact StacksBridge.toBigFppfProj_obj B S hS 𝒳 _) ?_
        rw [StacksBridge.toBigFppfProj_map]
        dsimp [θ₀, θ₀_raw]
        rw [StacksBridge.toBigFppfObj_comp_base, StacksBridge.toBigFppfObj_comp_base,
          StacksBridge.toBigFppfHom_eqToHom_base, StacksBridge.toBigFppfHom_eqToHom_base]
        change eqToHom _ ≫ (eqToHom _ ≫ (𝟙 W ≫ eqToHom _)) ≫ eqToHom _ = _
        simp only [Category.id_comp, eqToHom_trans]
      obtain ⟨γ, hγ⟩ := exists_verticalIso_of_isTerminal
        (p𝒜 := Over.forget W) (F := Fw) (G := c ⋙ Fq) hE_fib
        (fun k => @Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq _ _ _ _ _ _
          (Over.forget W) (StacksBridge.toBigFppfProj B S hS 𝒳) Fw f_hom.hom.w _ _
          ((Over.forget W).map k) _ _ k (CategoryTheory.IsHomLift.map (Over.forget W) k))
        (fun k => @Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq _ _ _ _ _ _
          (Over.forget W) (StacksBridge.toBigFppfProj B S hS 𝒳) (c ⋙ Fq) hcFq_proj _ _
          ((Over.forget W).map k) _ _ k (CategoryTheory.IsHomLift.map (Over.forget W) k))
        Over.mkIdTerminal θ₀ hθ₀
      let ε : c ⋙ d ≅ 𝟭 (Over W) := eqToIso hcd
      let η : d ⋙ c ≅ 𝟭 (StacksBridge.ToBigFppfObj B S hS 𝒲) := eqToIso hdc
      let δ : Fq ≅ d ⋙ Fw :=
        (Functor.leftUnitor Fq).symm ≪≫ Functor.isoWhiskerRight η.symm Fq ≪≫
          Functor.associator d c Fq ≪≫ Functor.isoWhiskerLeft d γ.symm
      have hε : ∀ w, (Over.forget W).IsHomLift (𝟙 ((Over.forget W).obj w)) (ε.hom.app w) := by
        intro w
        refine IsHomLift.of_fac' (Over.forget W) (𝟙 _) (ε.hom.app w)
          (congrArg (Over.forget W).obj (Functor.congr_obj hcd w)) rfl ?_
        have h1 : ε.hom.app w = eqToHom (Functor.congr_obj hcd w) := eqToHom_app hcd w
        rw [h1, eqToHom_map]
        simp
      have hη : ∀ q, (StacksBridge.toBigFppfProj B S hS 𝒲).IsHomLift
          (𝟙 ((StacksBridge.toBigFppfProj B S hS 𝒲).obj q)) (η.hom.app q) := by
        intro q
        refine IsHomLift.of_fac' (StacksBridge.toBigFppfProj B S hS 𝒲) (𝟙 _) (η.hom.app q)
          (congrArg (StacksBridge.toBigFppfProj B S hS 𝒲).obj (Functor.congr_obj hdc q)) rfl ?_
        have h1 : η.hom.app q = eqToHom (Functor.congr_obj hdc q) := eqToHom_app hdc q
        rw [h1, eqToHom_map]
        simp
      have hδ_eq : ∀ q, δ.hom.app q =
          Fq.map (eqToHom (Functor.congr_obj hdc q).symm) ≫ γ.inv.app (d.obj q) := by
        intro q
        dsimp [δ]
        simp only [Category.id_comp]
        rw [show η.inv.app q = eqToHom (Functor.congr_obj hdc q).symm from
          eqToHom_app hdc.symm q]
      have hδ : ∀ q, (StacksBridge.toBigFppfProj B S hS 𝒳).IsHomLift
          (𝟙 ((StacksBridge.toBigFppfProj B S hS 𝒲).obj q)) (δ.hom.app q) := by
        intro q
        rw [hδ_eq q]
        have : (StacksBridge.toBigFppfProj B S hS 𝒳).IsHomLift
            (𝟙 ((StacksBridge.toBigFppfProj B S hS 𝒲).obj q))
            (Fq.map (eqToHom (Functor.congr_obj hdc q).symm)) := by
          refine IsHomLift.of_fac' _ (𝟙 _) _
            (Functor.congr_obj hFq_proj q)
            ((Functor.congr_obj hFq_proj (c.obj (d.obj q))).trans
              (congrArg (StacksBridge.toBigFppfProj B S hS 𝒲).obj (Functor.congr_obj hdc q))) ?_
          rw [eqToHom_map, eqToHom_map]
          simp
        have : (StacksBridge.toBigFppfProj B S hS 𝒳).IsHomLift
            (𝟙 ((StacksBridge.toBigFppfProj B S hS 𝒲).obj q)) (γ.inv.app (d.obj q)) := by
          have : (StacksBridge.toBigFppfProj B S hS 𝒳).IsHomLift
              (Iso.refl ((Over.forget W).obj (d.obj q))).hom (γ.app (d.obj q)).hom := hγ (d.obj q)
          have h2' : (StacksBridge.toBigFppfProj B S hS 𝒳).IsHomLift
              (𝟙 ((Over.forget W).obj (d.obj q))) (γ.inv.app (d.obj q)) :=
            CategoryTheory.IsHomLift.inv_lift_inv (StacksBridge.toBigFppfProj B S hS 𝒳)
              (Iso.refl _) (γ.app (d.obj q))
          have h_obj : (Over.forget W).obj (d.obj q) =
              (StacksBridge.toBigFppfProj B S hS 𝒲).obj q := Functor.congr_obj hd q
          rw [← h_obj]
          exact h2'
        exact CategoryTheory.IsHomLift.comp_lift_id_right
          (StacksBridge.toBigFppfProj B S hS 𝒳) (𝟙 _) _ _
      have hcomp₁ : ∀ w, (γ.hom.app w ≫ δ.hom.app (c.obj w)) ≫ Fw.map (ε.hom.app w) =
          𝟙 (Fw.obj w) := by
        intro w
        have h_eps : ε.hom.app w = eqToHom (Functor.congr_obj hcd w) := eqToHom_app hcd w
        rw [hδ_eq (c.obj w), h_eps]
        have hnat := γ.inv.naturality (eqToHom (Functor.congr_obj hcd w))
        dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj] at hnat
        simp only [Category.assoc]
        rw [← hnat, ← Category.assoc (Fq.map _), ← Fq.map_comp]
        have htriv : eqToHom (Functor.congr_obj hdc (c.obj w)).symm ≫
            c.map (eqToHom (Functor.congr_obj hcd w)) = 𝟙 (c.obj w) := by
          rw [eqToHom_map, eqToHom_trans, eqToHom_refl]; rfl
        rw [htriv, show Fq.map (𝟙 (c.obj w)) = 𝟙 ((c ⋙ Fq).obj w) from Fq.map_id (c.obj w)]
        exact (congrArg (γ.hom.app w ≫ ·) (Category.id_comp (γ.inv.app w))).trans
          (γ.hom_inv_id_app w)
      have hcomp₂ : ∀ q, (δ.hom.app q ≫ γ.hom.app (d.obj q)) ≫ Fq.map (η.hom.app q) =
          𝟙 (Fq.obj q) := by
        intro q
        have h_eta : η.hom.app q = eqToHom (Functor.congr_obj hdc q) := eqToHom_app hdc q
        rw [hδ_eq q, h_eta]
        simp only [Category.assoc]
        rw [← Category.assoc (γ.inv.app (d.obj q)),
          γ.inv_hom_id_app, Category.id_comp, ← Fq.map_comp, eqToHom_trans, eqToHom_refl]
        exact Fq.map_id q
      let E_snd := Stacks.CategoryTheory.TwoFibreProductOver.mapSndEquivalenceOver
        (Over.map A0_over.hom) (Over.forget W) (StacksBridge.toBigFppfProj B S hS 𝒲)
        (StacksBridge.toBigFppfProj B S hS 𝒳) y_A0 Fw Fq
        c hc γ hγ d hd δ hδ ε η hε hη hcomp₁ hcomp₂
      obtain ⟨E_mr⟩ := StacksBridge.mrNonemptyEquivalenceOver_mixed
        (B := B) (S := S) (hS := hS) (𝒳 := 𝒲) (𝒴 := 𝒳) (p := pW) (U := A0_over)
        (τ := A0.map) (R := R₀) hA0_str
      let E_FB := E_snd.trans E_mr
      let iso_F : F_B ≅ F₀ :=
        Stacks.CategoryTheory.PresheafOfCategories.isoOfEquivalenceOver E_FB e₀
      have hterm : IsTerminal (yoneda.obj (Over.mk (𝟙 (B.obj hA0)) :
          Stacks.AlgebraicGeometry.BigFppfOver B A0.U hA0)) :=
        (Over.mkIdTerminal (X := B.obj hA0)).isTerminalObj yoneda _
      have h_toYon : iso_F.hom ≫ Stacks.AlgebraicGeometry.Space.toYonedaId B A0.U hA0 F₀ =
          Stacks.AlgebraicGeometry.Space.toYonedaId B A0.U hA0 F_B :=
        hterm.hom_ext _ _
      refine ⟨?_, ?_, ?_⟩
      · rw [← h_toYon]
        exact (Stacks.AlgebraicGeometry.Space.holdsOnEveryEtaleChart_iso_comp_iff B A0.U hA0
          (@Flat.{u}) iso_F.hom _).mpr hF₀_flat
      · rw [← h_toYon]
        exact (Stacks.AlgebraicGeometry.Space.holdsOnEveryEtaleChart_iso_comp_iff B A0.U hA0
          (@LocallyOfFinitePresentation.{u}) iso_F.hom _).mpr hF₀_lfp
      · rw [← h_toYon]
        exact (Stacks.AlgebraicGeometry.Space.holdsOnEveryEtaleChart_iso_comp_iff B A0.U hA0
          ((@LocallyOfFiniteType.{u}) ⊓ (@LocallyQuasiFinite.{u})) iso_F.hom _).mpr hF₀_lqf
    have hE_val : (StacksBridge.toCatFiberedInGroupoids B S hS 𝒳).val =
        { obj := StacksBridge.ToBigFppfObj B S hS 𝒳
          p := StacksBridge.toBigFppfProj B S hS 𝒳 } :=
      StacksBridge.toCatFiberedInGroupoids_val B S hS 𝒳
    exact h_core (StacksBridge.toCatFiberedInGroupoids B S hS 𝒳).val
      (StacksBridge.toCatFiberedInGroupoids B S hS 𝒳).isFiberedInGroupoids
      hE_val (StacksBridge.toCatFiberedInGroupoidsToObj B S hS 𝒳)
      (StacksBridge.toCatFiberedInGroupoidsToObj_heq B S hS 𝒳)
      f.hom hf_rep hFlat_rel hLfp_rel hQf hβW
  -- Test `h_site_props` on affine opens `V ⊆ π₀.U` with `B.Contains V` (via `hk₀_lft`).
  have h_loc_props : ∀ e : π₀.U, ∃ (V : π₀.U.Opens), e ∈ V ∧
      Flat (V.ι ≫ h₀) ∧ LocallyOfFinitePresentation (V.ι ≫ h₀) ∧
      ((@LocallyOfFiniteType.{u}) ⊓ (@LocallyQuasiFinite.{u})) (V.ι ≫ h₀) := by
    intro e
    obtain ⟨V, -, heV, hV_in⟩ :=
      StacksBridge.exists_isAffineOpen_contains_of_locallyOfFiniteType B k₀ W.left.property e
    let V_site : Stacks.AlgebraicGeometry.BigFppfOver B A0.U hA0 :=
      Stacks.AlgebraicGeometry.siteObject B A0.U hA0 hV_in (V.ι ≫ h₀)
    let c_glob : yoneda.obj (V : Scheme.{u}) ⟶ R₀.space := yoneda.map V.ι ≫ π₀.a
    have hc_glob_base : c_glob ≫ R₀.toBase = yoneda.map (V.ι ≫ h₀) := by
      rw [Category.assoc, Functor.map_comp]
      congr 1
      exact (Functor.map_preimage (@yoneda Scheme.{u} _) (π₀.a ≫ R₀.toBase)).symm
    let x_V : F_B.obj (op V_site) :=
      ⟨(@yonedaEquiv Scheme.{u} _ (V : Scheme.{u}) R₀.space) c_glob, by
        rw [StacksBridge.mem_spaceRestriction_iff]
        have h := congrArg (@yonedaEquiv Scheme.{u} _ (V : Scheme.{u}) (yoneda.obj A0.U)) hc_glob_base
        rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map] at h
        exact h⟩
    have hc_glob_app : ∀ {Z : Scheme.{u}} (u : Z ⟶ (V : Scheme.{u})),
        c_glob.app (op Z) u = R₀.space.map u.op ((@yonedaEquiv Scheme.{u} _ _ _) c_glob) := by
      intro Z u
      have h := NatTrans.naturality_apply c_glob u.op (𝟙 (V : Scheme.{u}))
      simpa [yonedaEquiv] using h
    let c_V : yoneda.obj V_site ⟶ F_B := yonedaEquiv.symm x_V
    have hc_V_etale : (MorphismProperty.inverseImage
        (@Etale.{u} : MorphismProperty Scheme.{u})
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B A0.U hA0)).presheaf c_V := by
      have : MorphismProperty.RespectsIso (@Etale.{u} : MorphismProperty Scheme.{u}) :=
        MorphismProperty.IsStableUnderBaseChange.respectsIso
      have : MorphismProperty.RespectsIso (MorphismProperty.inverseImage
          (@Etale.{u} : MorphismProperty Scheme.{u})
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B A0.U hA0)) :=
        MorphismProperty.RespectsIso.inverseImage _ _
      refine MorphismProperty.relative.of_exists (fun T g => ?_)
      let t_glob : yoneda.obj T.left.obj ⟶ R₀.space := yonedaEquiv.symm (yonedaEquiv g).1
      let hr₀ := π₀.isEtaleAtlas.relativelyRepresentable
      let W₁ : Scheme.{u} := hr₀.pullback t_glob
      let p₂_1 : W₁ ⟶ T.left.obj := hr₀.snd t_glob
      let p₁_1 : W₁ ⟶ π₀.U := yoneda.preimage (hr₀.fst t_glob)
      have hp₂_1_etale : Etale p₂_1 := π₀.isEtaleAtlas.etale_snd t_glob
      let W₂ : Scheme.{u} := pullback p₁_1 V.ι
      let q₁ : W₂ ⟶ W₁ := pullback.fst p₁_1 V.ι
      let q₂ : W₂ ⟶ (V : Scheme.{u}) := pullback.snd p₁_1 V.ι
      have hq₁_open : IsOpenImmersion q₁ :=
        MorphismProperty.pullback_fst p₁_1 V.ι inferInstance
      have hsq_glob : IsPullback (yoneda.map q₂) (yoneda.map (q₁ ≫ p₂_1)) c_glob t_glob := by
        have hsq1 : IsPullback (yoneda.map p₁_1) (yoneda.map p₂_1) π₀.a t_glob := by
          simpa [p₁_1] using hr₀.isPullback t_glob
        have hsq2 : IsPullback (yoneda.map q₂) (yoneda.map q₁) (yoneda.map V.ι) (yoneda.map p₁_1) :=
          (IsPullback.of_hasPullback p₁_1 V.ι).flip.map yoneda
        simpa [c_glob, Functor.map_comp] using hsq2.paste_vert hsq1
      have hq_base : q₂ ≫ (V.ι ≫ h₀) = (q₁ ≫ p₂_1) ≫ T.hom.hom := by
        apply yoneda.map_injective
        rw [Functor.map_comp (f := q₂), Functor.map_comp (f := q₁ ≫ p₂_1),
          ← hc_glob_base, ← Category.assoc, hsq_glob.w, Category.assoc]
        congr 1
        apply (@yonedaEquiv Scheme.{u} _ _ _).injective
        rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map,
          show (@yonedaEquiv Scheme.{u} _ _ _) t_glob = (yonedaEquiv g).1 from
            yonedaEquiv.apply_symm_apply _]
        exact (StacksBridge.mem_spaceRestriction_iff B A0.U hA0 R₀.space R₀.toBase (op T) _).1
          (yonedaEquiv g).2
      have hW₂_in : B.Contains W₂ := by
        let m := pullback.lift q₂ (q₁ ≫ p₂_1) hq_base
        have hm : Mono m := ⟨fun {Z} k k' hk => by
          have e₁ : k ≫ q₂ = k' ≫ q₂ := by simpa [m] using congrArg (· ≫ pullback.fst _ _) hk
          have e₂ : k ≫ (q₁ ≫ p₂_1) = k' ≫ (q₁ ≫ p₂_1) := by
            simpa [m] using congrArg (· ≫ pullback.snd _ _) hk
          exact Types.ext_of_isPullback (hsq_glob.map ((evaluation _ _).obj (op Z))) e₁ e₂⟩
        exact Stacks.AlgebraicGeometry.BigFppfSite.contains_of_mono B m
          (Stacks.AlgebraicGeometry.Scheme.size_pullback_lt (V.ι ≫ h₀) T.hom.hom hV_in T.left.property)
      let W' : Stacks.AlgebraicGeometry.BigFppfOver B A0.U hA0 :=
        Stacks.AlgebraicGeometry.siteObject B A0.U hA0 hW₂_in ((q₁ ≫ p₂_1) ≫ T.hom.hom)
      let fst' : W' ⟶ V_site := Over.homMk (ObjectProperty.homMk q₂) (by
        ext; exact hq_base)
      let snd' : W' ⟶ T := Over.homMk (ObjectProperty.homMk (q₁ ≫ p₂_1)) (by ext; rfl)
      have hw' : yoneda.map fst' ≫ c_V = yoneda.map snd' ≫ g := by
        apply yonedaEquiv.injective
        apply Subtype.ext
        rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_comp, yonedaEquiv_yoneda_map]
        have h1 : (c_V.app (op W') fst').1 =
            R₀.space.map q₂.op ((@yonedaEquiv Scheme.{u} _ _ _) c_glob) := by
          have := congrArg Subtype.val (NatTrans.naturality_apply c_V fst'.op (𝟙 V_site))
          rw [show ((yoneda.obj V_site).map fst'.op) (𝟙 V_site) = fst' by
              change fst' ≫ 𝟙 V_site = fst'; exact Category.comp_id _,
            show c_V.app (op V_site) (𝟙 V_site) = x_V from yonedaEquiv.apply_symm_apply x_V] at this
          exact this
        have h2 : (g.app (op W') snd').1 = R₀.space.map (q₁ ≫ p₂_1).op (yonedaEquiv g).1 := by
          have := congrArg Subtype.val (NatTrans.naturality_apply g snd'.op (𝟙 T))
          rw [show ((yoneda.obj T).map snd'.op) (𝟙 T) = snd' by
              change snd' ≫ 𝟙 T = snd'; exact Category.comp_id _] at this
          exact this
        change (c_V.app (op W') fst').1 = (g.app (op W') snd').1
        rw [h1, h2, ← hc_glob_app q₂]
        have hw_eq := congrArg (@yonedaEquiv Scheme.{u} _ W₂ R₀.space) hsq_glob.w
        rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map] at hw_eq
        rw [hw_eq]
        exact @yonedaEquiv_symm_app_apply Scheme.{u} _ T.left.obj R₀.space
          (yonedaEquiv g).1 (op W₂) (q₁ ≫ p₂_1)
      refine ⟨W', yoneda.map fst', snd', ?_, ?_⟩
      · refine Stacks.CategoryTheory.Presheaf.isPullback_of_forall_app hw' (fun Y => ?_)
        have hY := hsq_glob.map ((evaluation _ _).obj (op Y.unop.left.obj))
        rw [Types.isPullback_iff]
        refine ⟨congrArg (fun φ => φ.app Y) hw', ?_, ?_⟩
        · rintro k k' ⟨e₁, e₂⟩
          apply (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B A0.U hA0).map_injective
          refine Types.ext_of_isPullback hY ?_ ?_
          · exact congrArg (fun m => m.left.hom) e₁
          · exact congrArg (fun m => m.left.hom) e₂
        · intro a b he
          have he' : R₀.space.map a.left.hom.op ((@yonedaEquiv Scheme.{u} _ _ _) c_glob) =
              R₀.space.map b.left.hom.op (yonedaEquiv g).1 := by
            have h1 := congrArg Subtype.val (NatTrans.naturality_apply c_V a.op (𝟙 V_site))
            have h2 := congrArg Subtype.val (NatTrans.naturality_apply g b.op (𝟙 T))
            rw [show ((yoneda.obj V_site).map a.op) (𝟙 V_site) = a by
                change a ≫ 𝟙 V_site = a; exact Category.comp_id _,
              show c_V.app (op V_site) (𝟙 V_site) = x_V from yonedaEquiv.apply_symm_apply x_V] at h1
            rw [show ((yoneda.obj T).map b.op) (𝟙 T) = b by
                change b ≫ 𝟙 T = b; exact Category.comp_id _] at h2
            exact h1.symm.trans ((congrArg Subtype.val he).trans h2)
          have he'' : (c_glob.app (op Y.unop.left.obj)) a.left.hom =
              (t_glob.app (op Y.unop.left.obj)) b.left.hom := by
            rw [hc_glob_app a.left.hom]
            simpa [t_glob, yonedaEquiv_symm_app_apply] using he'
          obtain ⟨k, hk₁, hk₂⟩ := Types.exists_of_isPullback hY a.left.hom b.left.hom he''
          change k ≫ q₂ = a.left.hom at hk₁
          change k ≫ (q₁ ≫ p₂_1) = b.left.hom at hk₂
          let h_mor : Y.unop ⟶ W' := Over.homMk (ObjectProperty.homMk k) (by
            ext
            change k ≫ (q₁ ≫ p₂_1) ≫ T.hom.hom = Y.unop.hom.hom
            rw [← Category.assoc, hk₂]
            exact congrArg (fun m => m.hom) (Over.w b))
          refine ⟨h_mor, by change h_mor ≫ fst' = a; ext; exact hk₁,
            by change h_mor ≫ snd' = b; ext; exact hk₂⟩
      · change Etale (q₁ ≫ p₂_1)
        have : Etale q₁ := inferInstance
        have : Etale p₂_1 := hp₂_1_etale
        infer_instance
    let termObj : Stacks.AlgebraicGeometry.BigFppfOver B A0.U hA0 := Over.mk (𝟙 (B.obj hA0))
    let hV_mor : V_site ⟶ termObj := Over.homMk V_site.hom (by simp [termObj])
    have hterm : IsTerminal (yoneda.obj termObj) :=
      (Over.mkIdTerminal (X := B.obj hA0)).isTerminalObj yoneda _
    have hcomm : yoneda.map hV_mor ≫ 𝟙 (yoneda.obj termObj) =
        c_V ≫ Stacks.AlgebraicGeometry.Space.toYonedaId B A0.U hA0 F_B :=
      hterm.hom_ext _ _
    have hb_et := Stacks.AlgebraicGeometry.Space.presheaf_etale_id B A0.U hA0 termObj
    refine ⟨V, heV, ?_, ?_, ?_⟩
    · exact h_site_props.1 V_site termObj c_V (𝟙 _) hV_mor hc_V_etale hb_et hcomm
    · exact h_site_props.2.1 V_site termObj c_V (𝟙 _) hV_mor hc_V_etale hb_et hcomm
    · exact h_site_props.2.2 V_site termObj c_V (𝟙 _) hV_mor hc_V_etale hb_et hcomm
  refine ⟨R₀, π₀, ?_, ?_, ?_⟩
  · exact (Stacks.AlgebraicGeometry.isEtaleLocalOnSourceAndTarget_flat.{u}.iff_forall_exists_etale_neighborhood
      h₀).mpr fun e => by
        obtain ⟨V, heV, hfl, -, -⟩ := h_loc_props e
        exact ⟨V, A0.U, V.ι, 𝟙 A0.U, V.ι ≫ h₀, ⟨e, heV⟩, inferInstance, inferInstance, rfl,
          by simp, hfl⟩
  · exact (Stacks.AlgebraicGeometry.isEtaleLocalOnSourceAndTarget_locallyOfFinitePresentation.{u}.iff_forall_exists_etale_neighborhood
      h₀).mpr fun e => by
        obtain ⟨V, heV, -, hlfp, -⟩ := h_loc_props e
        exact ⟨V, A0.U, V.ι, 𝟙 A0.U, V.ι ≫ h₀, ⟨e, heV⟩, inferInstance, inferInstance, rfl,
          by simp, hlfp⟩
  · exact ((Stacks.AlgebraicGeometry.isEtaleLocalOnSourceAndTarget_locallyOfFiniteType_inf_locallyQuasiFinite.{u}.iff_forall_exists_etale_neighborhood
      h₀).mpr fun e => by
        obtain ⟨V, heV, -, -, hlqf⟩ := h_loc_props e
        exact ⟨V, A0.U, V.ι, 𝟙 A0.U, V.ι ≫ h₀, ⟨e, heV⟩, inferInstance, inferInstance, rfl,
          by simp, hlqf⟩).2

/-- Step 5c sub-helper 2: given `R : SpaceRep aW t`, `R₀ : SpaceRep aW A0.map`, and
`R_T : SpaceRep A0.map t` with étale presentations `π`, `π₀`, `π_T`, compare the two pullbacks
`pullback h_ET p_T` and `pullback h₀ q_T` over `T₁ = π_T.U` via a common étale refinement. -/
private theorem exists_common_etale_refinement
    {X : StackInGroupoids.{u}} {W₀ A0_U T : Scheme.{u}}
    {aW : StackInGroupoids.Hom (schemeStack W₀) X}
    {aA : StackInGroupoids.Hom (schemeStack A0_U) X}
    {t : StackInGroupoids.Hom (schemeStack T) X}
    (R : SpaceRep aW t) (π : EtalePresentation R.space)
    (R₀ : SpaceRep aW aA) (π₀ : EtalePresentation R₀.space)
    (R_T : SpaceRep aA t) (π_T : EtalePresentation R_T.space) :
    let h_ET : π.U ⟶ T := yoneda.preimage (π.a ≫ R.toBase)
    let p_T : π_T.U ⟶ T := yoneda.preimage (π_T.a ≫ R_T.toBase)
    let h₀ : π₀.U ⟶ A0_U := yoneda.preimage (π₀.a ≫ R₀.toBase)
    let q_T : π_T.U ⟶ A0_U := yoneda.preimage (π_T.a ≫ R_T.toSource)
    ∃ (E_cmp : Scheme.{u})
      (e₁ : E_cmp ⟶ pullback h_ET p_T)
      (e₀ : E_cmp ⟶ pullback h₀ q_T),
      Etale e₁ ∧ Surjective e₁ ∧ Etale e₀ ∧
      e₁ ≫ pullback.snd h_ET p_T = e₀ ≫ pullback.snd h₀ q_T := by
  classical
  let h_ET : π.U ⟶ T := yoneda.preimage (π.a ≫ R.toBase)
  let p_T : π_T.U ⟶ T := yoneda.preimage (π_T.a ≫ R_T.toBase)
  let h₀ : π₀.U ⟶ A0_U := yoneda.preimage (π₀.a ≫ R₀.toBase)
  let q_T : π_T.U ⟶ A0_U := yoneda.preimage (π_T.a ≫ R_T.toSource)
  let P₁ : Scheme.{u} := pullback h_ET p_T
  let P₀ : Scheme.{u} := pullback h₀ q_T
  let Q₁ : SchemePresheaf.{u} := pullback R.toBase (yoneda.map p_T)
  let Q₀ : SchemePresheaf.{u} := pullback R₀.toBase (yoneda.map q_T)
  have h_iso_eq : ∀ {S₁ S₂ : Scheme.{u}} {f₁ : StackInGroupoids.Hom (schemeStack S₁) X}
      {f₂ : StackInGroupoids.Hom (schemeStack S₂) X} (R' : SpaceRep f₁ f₂) (b : Scheme.{u}ᵒᵖ)
      {y z : (Pseudofunctor.ofPresheaf.{u + 1} R'.space).obj ⟨b⟩},
      Nonempty ((R'.equiv b).obj y ≅ (R'.equiv b).obj z) → y.down.as = z.down.as := by
    intro _ _ _ _ R' b y z ⟨e⟩
    have := R'.isEquivalence b
    rcases (R'.equiv b).preimage e.hom with ⟨f_pre⟩
    exact f_pre
  have h_disc_eq : ∀ {α : Type u} {x y : ULift.{u + 1} (Discrete α)}
      (_ : @Quiver.Hom _ (CategoryTheory.uliftCategory (Discrete α)).toQuiver x y),
      x = y := fun f => by rcases f with ⟨f⟩; exact ULift.ext (Discrete.ext f)
  -- Helper: extract the two components of a point of `Q₁` or `Q₀`.
  let pr1_Q₁ : Q₁ ⟶ R.space := pullback.fst R.toBase (yoneda.map p_T)
  let pr2_Q₁ : Q₁ ⟶ yoneda.obj π_T.U := pullback.snd R.toBase (yoneda.map p_T)
  let pr1_Q₀ : Q₀ ⟶ R₀.space := pullback.fst R₀.toBase (yoneda.map q_T)
  let pr2_Q₀ : Q₀ ⟶ yoneda.obj π_T.U := pullback.snd R₀.toBase (yoneda.map q_T)
  have hcond_Q₁ : ∀ (b : Scheme.{u}ᵒᵖ) (x : Q₁.obj b),
      R.toBase.app b (pr1_Q₁.app b x) = pr2_Q₁.app b x ≫ p_T := fun b x =>
    congrArg (fun m => m.app b x) (pullback.condition (f := R.toBase) (g := yoneda.map p_T))
  have hcond_Q₀ : ∀ (b : Scheme.{u}ᵒᵖ) (x : Q₀.obj b),
      R₀.toBase.app b (pr1_Q₀.app b x) = pr2_Q₀.app b x ≫ q_T := fun b x =>
    congrArg (fun m => m.app b x) (pullback.condition (f := R₀.toBase) (g := yoneda.map q_T))
  have hRT_src : ∀ (b : Scheme.{u}ᵒᵖ) (u : b.unop ⟶ π_T.U),
      ((R_T.equiv b).obj (ULift.up (Discrete.mk (π_T.a.app b u)))).fst.down.as = u ≫ q_T := by
    intro b u
    have h1 := congrArg (fun m => m.app b u)
      (Functor.map_preimage (@yoneda Scheme.{u} _) (π_T.a ≫ R_T.toSource))
    exact h1.symm
  have hRT_base : ∀ (b : Scheme.{u}ᵒᵖ) (u : b.unop ⟶ π_T.U),
      ((R_T.equiv b).obj (ULift.up (Discrete.mk (π_T.a.app b u)))).snd.down.as = u ≫ p_T := by
    intro b u
    have h1 := congrArg (fun m => m.app b u)
      (Functor.map_preimage (@yoneda Scheme.{u} _) (π_T.a ≫ R_T.toBase))
    exact h1.symm
  -- Build the forward map `ψ_hom : Q₁ ⟶ Q₀` over `yoneda.obj π_T.U`.
  let fwdObj (b : Scheme.{u}ᵒᵖ) (x : Q₁.obj b) :
      CategoricalPullback (aW.app ⟨b⟩).toFunctor (aA.app ⟨b⟩).toFunctor :=
    let rx := (R.equiv b).obj (ULift.up (Discrete.mk (pr1_Q₁.app b x)))
    let rt := (R_T.equiv b).obj (ULift.up (Discrete.mk (π_T.a.app b (pr2_Q₁.app b x))))
    { fst := rx.fst
      snd := rt.fst
      iso := rx.iso ≪≫
        eqToIso (congrArg (t.app ⟨b⟩).toFunctor.obj
          (ULift.ext (Discrete.ext ((hcond_Q₁ b x).trans (hRT_base b (pr2_Q₁.app b x)).symm)))) ≪≫
        rt.iso.symm }
  let fwdR₀ (b : Scheme.{u}ᵒᵖ) (x : Q₁.obj b) : R₀.space.obj b :=
    have := R₀.isEquivalence b
    ((R₀.equiv b).objPreimage (fwdObj b x)).down.as
  have hfwd_base : ∀ (b : Scheme.{u}ᵒᵖ) (x : Q₁.obj b),
      R₀.toBase.app b (fwdR₀ b x) = pr2_Q₁.app b x ≫ q_T := by
    intro b x
    have := R₀.isEquivalence b
    let er := (R₀.equiv b).objObjPreimageIso (fwdObj b x)
    have hsnd := congrArg (fun z => z.down.as) (h_disc_eq er.hom.snd)
    exact hsnd.trans (hRT_src b (pr2_Q₁.app b x))
  let ψ_hom_1 : Q₁ ⟶ R₀.space :=
    { app := fun b => TypeCat.ofHom (fwdR₀ b)
      naturality := fun b b' v => by
        ext x
        have := R₀.isEquivalence b
        have := R₀.isEquivalence b'
        let r_x := (R₀.equiv b).objPreimage (fwdObj b x)
        let er_x := (R₀.equiv b).objObjPreimageIso (fwdObj b x)
        let e1 := (R₀.equiv b').objObjPreimageIso (fwdObj b' (Q₁.map v x))
        let e4 := (R₀.naturality v).symm.app r_x
        let e3 := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} aW aA v).mapIso er_x.symm
        -- Compare `fwdObj b' (Q₁.map v x)` with `twoFiberProduct.map v (fwdObj b x)`.
        have hp1 : pr1_Q₁.app b' (Q₁.map v x) = R.space.map v (pr1_Q₁.app b x) :=
          ConcreteCategory.congr_hom (pr1_Q₁.naturality v) x
        have hp2 : pr2_Q₁.app b' (Q₁.map v x) = v.unop ≫ pr2_Q₁.app b x :=
          ConcreteCategory.congr_hom (pr2_Q₁.naturality v) x
        have hπ_nat : π_T.a.app b' (pr2_Q₁.app b' (Q₁.map v x)) =
            R_T.space.map v (π_T.a.app b (pr2_Q₁.app b x)) := by
          rw [hp2]; exact ConcreteCategory.congr_hom (π_T.a.naturality v) (pr2_Q₁.app b x)
        let eR : (R.equiv b').obj (ULift.up (Discrete.mk (pr1_Q₁.app b' (Q₁.map v x)))) ≅
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} aW t v).obj
              ((R.equiv b).obj (ULift.up (Discrete.mk (pr1_Q₁.app b x)))) :=
          eqToIso (congrArg (fun r => (R.equiv b').obj (ULift.up (Discrete.mk r))) hp1) ≪≫
            ((R.naturality v).app (ULift.up (Discrete.mk (pr1_Q₁.app b x))))
        let eRT : (R_T.equiv b').obj (ULift.up (Discrete.mk (π_T.a.app b' (pr2_Q₁.app b' (Q₁.map v x))))) ≅
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} aA t v).obj
              ((R_T.equiv b).obj (ULift.up (Discrete.mk (π_T.a.app b (pr2_Q₁.app b x))))) :=
          eqToIso (congrArg (fun r => (R_T.equiv b').obj (ULift.up (Discrete.mk r))) hπ_nat) ≪≫
            ((R_T.naturality v).app (ULift.up (Discrete.mk (π_T.a.app b (pr2_Q₁.app b x)))))
        let e2 : fwdObj b' (Q₁.map v x) ≅
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} aW aA v).obj (fwdObj b x) :=
          CategoricalPullback.mkIso
            (Iso.mk eR.hom.fst eR.inv.fst (congrArg CategoricalPullback.Hom.fst eR.hom_inv_id)
              (congrArg CategoricalPullback.Hom.fst eR.inv_hom_id))
            (Iso.mk eRT.hom.fst eRT.inv.fst (congrArg CategoricalPullback.Hom.fst eRT.hom_inv_id)
              (congrArg CategoricalPullback.Hom.fst eRT.inv_hom_id))
            (by
              have hwR := eR.hom.w
              have hwRT := eRT.hom.w
              have hsnd_eq : eR.hom.snd = eqToHom (by
                apply ULift.ext; apply Discrete.ext
                exact (hcond_Q₁ b' (Q₁.map v x)).trans (hRT_base b' (pr2_Q₁.app b' (Q₁.map v x))).symm) ≫
                eRT.hom.snd ≫ eqToHom (by
                  apply ULift.ext; apply Discrete.ext
                  change v.unop ≫ ((R_T.equiv b).obj _).snd.down.as =
                    v.unop ≫ R.toBase.app b (pr1_Q₁.app b x)
                  rw [hRT_base b (pr2_Q₁.app b x), hcond_Q₁ b x]) :=
                @Subsingleton.elim _
                  (instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
                    (F := yoneda.obj T) (T := b'.unop) _ _) _ _
              dsimp [fwdObj, TauCeti.Stack.twoFiberProduct.map] at hwR hwRT ⊢
              rw [TauCeti.Stack.twoFiberProduct.mapIso_hom] at hwR hwRT ⊢
              have h_map_eq : ∀ {𝒞 𝒟 : Type (u + 1)} [Category.{u} 𝒞] [Category.{u} 𝒟]
                  (F : 𝒞 ⥤ 𝒟) {A₀ B₀ : 𝒞} (h : A₀ = B₀),
                  F.map (eqToHom h) = eqToHom (congrArg F.obj h) := by
                intro _ _ _ _ F _ _ h; cases h; simp
              have h_nat_t : ∀ (u₁ u₂ : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩) (hu : u₁ = u₂),
                  (t.naturality v.toLoc).inv.toNatTrans.app u₁ ≫
                    (t.app ⟨b'⟩).toFunctor.map (eqToHom (congrArg
                      ((schemeStack T).toSchPseudofunctor.map v.toLoc).toFunctor.obj hu)) =
                  (X.toSchPseudofunctor.map v.toLoc).toFunctor.map
                      (eqToHom (congrArg (t.app ⟨b⟩).toFunctor.obj hu)) ≫
                    (t.naturality v.toLoc).inv.toNatTrans.app u₂ := by
                intro u₁ u₂ hu; subst hu; simp
              have hwRT_inv :
                  ((R_T.equiv b').obj (ULift.up (Discrete.mk (π_T.a.app b' (pr2_Q₁.app b' (Q₁.map v x)))))).iso.inv ≫
                    (aA.app ⟨b'⟩).toFunctor.map eRT.hom.fst =
                  (t.app ⟨b'⟩).toFunctor.map eRT.hom.snd ≫
                    (t.naturality v.toLoc).hom.toNatTrans.app _ ≫
                    (X.toSchPseudofunctor.map v.toLoc).toFunctor.map
                      ((R_T.equiv b).obj (ULift.up (Discrete.mk (π_T.a.app b (pr2_Q₁.app b x))))).iso.inv ≫
                    (aA.naturality v.toLoc).inv.toNatTrans.app _ := by
                have h_l : ((aA.naturality v.toLoc).hom.toNatTrans.app _ ≫
                    (X.toSchPseudofunctor.map v.toLoc).toFunctor.map
                      ((R_T.equiv b).obj (ULift.up (Discrete.mk (π_T.a.app b (pr2_Q₁.app b x))))).iso.hom ≫
                    (t.naturality v.toLoc).inv.toNatTrans.app _) ≫
                  ((t.naturality v.toLoc).hom.toNatTrans.app _ ≫
                    (X.toSchPseudofunctor.map v.toLoc).toFunctor.map
                      ((R_T.equiv b).obj (ULift.up (Discrete.mk (π_T.a.app b (pr2_Q₁.app b x))))).iso.inv ≫
                    (aA.naturality v.toLoc).inv.toNatTrans.app _) = 𝟙 _ := by
                  simp only [Category.assoc]
                  rw [← Category.assoc ((t.naturality v.toLoc).inv.toNatTrans.app _),
                    show (t.naturality v.toLoc).inv.toNatTrans.app _ ≫
                      (t.naturality v.toLoc).hom.toNatTrans.app _ = 𝟙 _ from
                      Iso.inv_hom_id_app (Cat.Hom.toNatIso (t.naturality v.toLoc)) _,
                    Category.id_comp, ← Category.assoc
                      ((X.toSchPseudofunctor.map v.toLoc).toFunctor.map _)
                      ((X.toSchPseudofunctor.map v.toLoc).toFunctor.map _),
                    ← (X.toSchPseudofunctor.map v.toLoc).toFunctor.map_comp, Iso.hom_inv_id,
                    (X.toSchPseudofunctor.map v.toLoc).toFunctor.map_id, Category.id_comp]
                  exact Iso.hom_inv_id_app (Cat.Hom.toNatIso (aA.naturality v.toLoc)) _
                have h_r : ((t.naturality v.toLoc).hom.toNatTrans.app _ ≫
                    (X.toSchPseudofunctor.map v.toLoc).toFunctor.map
                      ((R_T.equiv b).obj (ULift.up (Discrete.mk (π_T.a.app b (pr2_Q₁.app b x))))).iso.inv ≫
                    (aA.naturality v.toLoc).inv.toNatTrans.app _) ≫
                  ((aA.naturality v.toLoc).hom.toNatTrans.app _ ≫
                    (X.toSchPseudofunctor.map v.toLoc).toFunctor.map
                      ((R_T.equiv b).obj (ULift.up (Discrete.mk (π_T.a.app b (pr2_Q₁.app b x))))).iso.hom ≫
                    (t.naturality v.toLoc).inv.toNatTrans.app _) = 𝟙 _ := by
                  simp only [Category.assoc]
                  rw [← Category.assoc ((aA.naturality v.toLoc).inv.toNatTrans.app _),
                    show (aA.naturality v.toLoc).inv.toNatTrans.app _ ≫
                      (aA.naturality v.toLoc).hom.toNatTrans.app _ = 𝟙 _ from
                      Iso.inv_hom_id_app (Cat.Hom.toNatIso (aA.naturality v.toLoc)) _,
                    Category.id_comp, ← Category.assoc
                      ((X.toSchPseudofunctor.map v.toLoc).toFunctor.map _)
                      ((X.toSchPseudofunctor.map v.toLoc).toFunctor.map _),
                    ← (X.toSchPseudofunctor.map v.toLoc).toFunctor.map_comp, Iso.inv_hom_id,
                    (X.toSchPseudofunctor.map v.toLoc).toFunctor.map_id, Category.id_comp]
                  exact Iso.hom_inv_id_app (Cat.Hom.toNatIso (t.naturality v.toLoc)) _
                let iso_m : _ ≅ _ := Iso.mk _ _ h_l h_r
                let rt' := (R_T.equiv b').obj
                  (ULift.up (Discrete.mk (π_T.a.app b' (pr2_Q₁.app b' (Q₁.map v x)))))
                have h_inv_sq : ∀ {𝒞 : Type (u + 1)} [Category.{u} 𝒞] {A B C D : 𝒞}
                    (f : A ⟶ B) (g : C ⟶ D) (e₁ : A ≅ C) (e₂ : B ≅ D),
                    f ≫ e₂.hom = e₁.hom ≫ g → e₁.inv ≫ f = g ≫ e₂.inv := by
                  intro _ _ _ _ _ _ f g e₁ e₂ h
                  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
                  exact h
                exact h_inv_sq ((aA.app ⟨b'⟩).toFunctor.map eRT.hom.fst)
                  ((t.app ⟨b'⟩).toFunctor.map eRT.hom.snd) rt'.iso iso_m hwRT
              have h_nat_t_hom : ∀ (u₁ u₂ : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩)
                  (hu : u₁ = u₂),
                  (t.naturality v.toLoc).hom.toNatTrans.app u₁ ≫
                    (X.toSchPseudofunctor.map v.toLoc).toFunctor.map
                      (eqToHom (congrArg (t.app ⟨b⟩).toFunctor.obj hu)) =
                  (t.app ⟨b'⟩).toFunctor.map (eqToHom (congrArg
                      ((schemeStack T).toSchPseudofunctor.map v.toLoc).toFunctor.obj hu)) ≫
                    (t.naturality v.toLoc).hom.toNatTrans.app u₂ := by
                intro u₁ u₂ hu; subst hu; simp
              have h_map_eq_comp : ∀ {𝒞 𝒟 : Type (u + 1)} [Category.{u} 𝒞] [Category.{u} 𝒟]
                  (F : 𝒞 ⥤ 𝒟) {A B C D : 𝒞} (f : A ⟶ B) (g : C ⟶ D)
                  (p : A = C) (q : D = B) (q' : B = D),
                  f = eqToHom p ≫ g ≫ eqToHom q →
                  F.map f ≫ F.map (eqToHom q') = eqToHom (congrArg F.obj p) ≫ F.map g := by
                intro _ _ _ _ F _ _ _ _ f g p q q' h
                subst p; subst q; simp [h]
              have h_chase_fwd : ∀ {𝒞 : Type (u + 1)} [Category.{u} 𝒞]
                  {A₀ A₁ A₂ B₁ B₂ C₁ C₂ D₁ D₂ E₁ E₂ F₀ : 𝒞}
                  (fR : A₀ ⟶ A₁) (nW : A₁ ⟶ A₂) (F_r : A₂ ⟶ B₁)
                  (F_eq : B₁ ⟶ B₂) (F_rt_inv : B₂ ⟶ C₁) (nA_inv : C₁ ⟶ C₂)
                  (nT₁ : D₁ ≅ B₁) (nT₂ : D₂ ≅ B₂)
                  (r' : A₀ ⟶ E₁) (gR : E₁ ⟶ D₁) (gRT : E₂ ⟶ D₂)
                  (eq_E : E₁ ⟶ E₂) (eq_D : D₁ ⟶ D₂)
                  (rt'_inv : E₂ ⟶ F₀) (fRT : F₀ ⟶ C₂),
                  (fR ≫ nW ≫ F_r ≫ nT₁.inv = r' ≫ gR) →
                  (nT₁.hom ≫ F_eq = eq_D ≫ nT₂.hom) →
                  (gR ≫ eq_D = eq_E ≫ gRT) →
                  (rt'_inv ≫ fRT = gRT ≫ nT₂.hom ≫ F_rt_inv ≫ nA_inv) →
                  fR ≫ nW ≫ F_r ≫ F_eq ≫ F_rt_inv ≫ nA_inv = r' ≫ eq_E ≫ rt'_inv ≫ fRT := by
                intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ fR nW F_r F_eq F_rt_inv nA_inv nT₁ nT₂
                  r' gR gRT eq_E eq_D rt'_inv fRT h1 h2 h3 h4
                have h1' : fR ≫ nW ≫ F_r = r' ≫ gR ≫ nT₁.hom := by
                  have := congrArg (· ≫ nT₁.hom) h1
                  simpa [Category.assoc] using this
                calc fR ≫ nW ≫ F_r ≫ F_eq ≫ F_rt_inv ≫ nA_inv
                    = (fR ≫ nW ≫ F_r) ≫ F_eq ≫ F_rt_inv ≫ nA_inv := by simp only [Category.assoc]
                  _ = (r' ≫ gR ≫ nT₁.hom) ≫ F_eq ≫ F_rt_inv ≫ nA_inv := by rw [h1']
                  _ = r' ≫ gR ≫ (nT₁.hom ≫ F_eq) ≫ F_rt_inv ≫ nA_inv := by simp only [Category.assoc]
                  _ = r' ≫ gR ≫ (eq_D ≫ nT₂.hom) ≫ F_rt_inv ≫ nA_inv := by rw [h2]
                  _ = r' ≫ (gR ≫ eq_D) ≫ nT₂.hom ≫ F_rt_inv ≫ nA_inv := by simp only [Category.assoc]
                  _ = r' ≫ (eq_E ≫ gRT) ≫ nT₂.hom ≫ F_rt_inv ≫ nA_inv := by rw [h3]
                  _ = r' ≫ eq_E ≫ (gRT ≫ nT₂.hom ≫ F_rt_inv ≫ nA_inv) := by simp only [Category.assoc]
                  _ = r' ≫ eq_E ≫ rt'_inv ≫ fRT := by rw [h4]
              simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Functor.map_comp,
                Category.assoc]
              exact h_chase_fwd
                ((aW.app ⟨b'⟩).toFunctor.map eR.hom.fst)
                ((aW.naturality v.toLoc).hom.toNatTrans.app _)
                ((X.toSchPseudofunctor.map v.toLoc).toFunctor.map _)
                ((X.toSchPseudofunctor.map v.toLoc).toFunctor.map _)
                ((X.toSchPseudofunctor.map v.toLoc).toFunctor.map _)
                ((aA.naturality v.toLoc).inv.toNatTrans.app _)
                ((Cat.Hom.toNatIso (t.naturality v.toLoc)).app _)
                ((Cat.Hom.toNatIso (t.naturality v.toLoc)).app _)
                _ ((t.app ⟨b'⟩).toFunctor.map eR.hom.snd)
                ((t.app ⟨b'⟩).toFunctor.map eRT.hom.snd)
                _ ((t.app ⟨b'⟩).toFunctor.map (eqToHom _))
                _ ((aA.app ⟨b'⟩).toFunctor.map eRT.hom.fst)
                hwR
                (h_nat_t_hom _ _ (ULift.ext (Discrete.ext ((hcond_Q₁ b x).trans
                  (hRT_base b (pr2_Q₁.app b x)).symm))))
                (h_map_eq_comp (t.app ⟨b'⟩).toFunctor eR.hom.snd eRT.hom.snd _ _ _ hsnd_eq)
                hwRT_inv)
        exact h_iso_eq R₀ b' ⟨e1 ≪≫ e2 ≪≫ e3 ≪≫ e4⟩ }
  have hψ_hom_cond : ψ_hom_1 ≫ R₀.toBase = pr2_Q₁ ≫ yoneda.map q_T := by
    ext b x; exact hfwd_base b x
  let ψ_hom : Q₁ ⟶ Q₀ := pullback.lift ψ_hom_1 pr2_Q₁ hψ_hom_cond
  -- Build the inverse map `ψ_inv : Q₀ ⟶ Q₁` over `yoneda.obj π_T.U`.
  let invObj (b : Scheme.{u}ᵒᵖ) (x : Q₀.obj b) :
      CategoricalPullback (aW.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
    let rx := (R₀.equiv b).obj (ULift.up (Discrete.mk (pr1_Q₀.app b x)))
    let rt := (R_T.equiv b).obj (ULift.up (Discrete.mk (π_T.a.app b (pr2_Q₀.app b x))))
    { fst := rx.fst
      snd := rt.snd
      iso := rx.iso ≪≫
        eqToIso (congrArg (aA.app ⟨b⟩).toFunctor.obj
          (ULift.ext (Discrete.ext ((hcond_Q₀ b x).trans (hRT_src b (pr2_Q₀.app b x)).symm)))) ≪≫
        rt.iso }
  let invR (b : Scheme.{u}ᵒᵖ) (x : Q₀.obj b) : R.space.obj b :=
    have := R.isEquivalence b
    ((R.equiv b).objPreimage (invObj b x)).down.as
  have hinv_base : ∀ (b : Scheme.{u}ᵒᵖ) (x : Q₀.obj b),
      R.toBase.app b (invR b x) = pr2_Q₀.app b x ≫ p_T := by
    intro b x
    have := R.isEquivalence b
    let er := (R.equiv b).objObjPreimageIso (invObj b x)
    have hsnd := congrArg (fun z => z.down.as) (h_disc_eq er.hom.snd)
    exact hsnd.trans (hRT_base b (pr2_Q₀.app b x))
  let ψ_inv_1 : Q₀ ⟶ R.space :=
    { app := fun b => TypeCat.ofHom (invR b)
      naturality := fun b b' v => by
        ext x
        have := R.isEquivalence b
        have := R.isEquivalence b'
        let r_x := (R.equiv b).objPreimage (invObj b x)
        let er_x := (R.equiv b).objObjPreimageIso (invObj b x)
        let e1 := (R.equiv b').objObjPreimageIso (invObj b' (Q₀.map v x))
        let e4 := (R.naturality v).symm.app r_x
        let e3 := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} aW t v).mapIso er_x.symm
        have hp1 : pr1_Q₀.app b' (Q₀.map v x) = R₀.space.map v (pr1_Q₀.app b x) :=
          ConcreteCategory.congr_hom (pr1_Q₀.naturality v) x
        have hp2 : pr2_Q₀.app b' (Q₀.map v x) = v.unop ≫ pr2_Q₀.app b x :=
          ConcreteCategory.congr_hom (pr2_Q₀.naturality v) x
        have hπ_nat : π_T.a.app b' (pr2_Q₀.app b' (Q₀.map v x)) =
            R_T.space.map v (π_T.a.app b (pr2_Q₀.app b x)) := by
          rw [hp2]; exact ConcreteCategory.congr_hom (π_T.a.naturality v) (pr2_Q₀.app b x)
        let eR₀ : (R₀.equiv b').obj (ULift.up (Discrete.mk (pr1_Q₀.app b' (Q₀.map v x)))) ≅
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} aW aA v).obj
              ((R₀.equiv b).obj (ULift.up (Discrete.mk (pr1_Q₀.app b x)))) :=
          eqToIso (congrArg (fun r => (R₀.equiv b').obj (ULift.up (Discrete.mk r))) hp1) ≪≫
            ((R₀.naturality v).app (ULift.up (Discrete.mk (pr1_Q₀.app b x))))
        let eRT : (R_T.equiv b').obj (ULift.up (Discrete.mk (π_T.a.app b' (pr2_Q₀.app b' (Q₀.map v x))))) ≅
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} aA t v).obj
              ((R_T.equiv b).obj (ULift.up (Discrete.mk (π_T.a.app b (pr2_Q₀.app b x))))) :=
          eqToIso (congrArg (fun r => (R_T.equiv b').obj (ULift.up (Discrete.mk r))) hπ_nat) ≪≫
            ((R_T.naturality v).app (ULift.up (Discrete.mk (π_T.a.app b (pr2_Q₀.app b x)))))
        let e2 : invObj b' (Q₀.map v x) ≅
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} aW t v).obj (invObj b x) :=
          CategoricalPullback.mkIso
            (Iso.mk eR₀.hom.fst eR₀.inv.fst (congrArg CategoricalPullback.Hom.fst eR₀.hom_inv_id)
              (congrArg CategoricalPullback.Hom.fst eR₀.inv_hom_id))
            (Iso.mk eRT.hom.snd eRT.inv.snd (congrArg CategoricalPullback.Hom.snd eRT.hom_inv_id)
              (congrArg CategoricalPullback.Hom.snd eRT.inv_hom_id))
            (by
              have hwR₀ := eR₀.hom.w
              have hwRT := eRT.hom.w
              have hsnd_eq : eR₀.hom.snd = eqToHom (by
                apply ULift.ext; apply Discrete.ext
                exact (hcond_Q₀ b' (Q₀.map v x)).trans (hRT_src b' (pr2_Q₀.app b' (Q₀.map v x))).symm) ≫
                eRT.hom.fst ≫ eqToHom (by
                  apply ULift.ext; apply Discrete.ext
                  change v.unop ≫ ((R_T.equiv b).obj _).fst.down.as =
                    v.unop ≫ R₀.toBase.app b (pr1_Q₀.app b x)
                  rw [hRT_src b (pr2_Q₀.app b x), hcond_Q₀ b x]) :=
                @Subsingleton.elim _
                  (instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
                    (F := yoneda.obj A0_U) (T := b'.unop) _ _) _ _
              dsimp [invObj, TauCeti.Stack.twoFiberProduct.map] at hwR₀ hwRT ⊢
              rw [TauCeti.Stack.twoFiberProduct.mapIso_hom] at hwR₀ hwRT ⊢
              have h_map_eq : ∀ {𝒞 𝒟 : Type (u + 1)} [Category.{u} 𝒞] [Category.{u} 𝒟]
                  (F : 𝒞 ⥤ 𝒟) {A₀ B₀ : 𝒞} (h : A₀ = B₀),
                  F.map (eqToHom h) = eqToHom (congrArg F.obj h) := by
                intro _ _ _ _ F _ _ h; cases h; simp
              have h_nat_aA : ∀ (u₁ u₂ : (schemeStack A0_U).toSchPseudofunctor.obj ⟨b⟩) (hu : u₁ = u₂),
                  (aA.naturality v.toLoc).hom.toNatTrans.app u₁ ≫
                    (X.toSchPseudofunctor.map v.toLoc).toFunctor.map
                      (eqToHom (congrArg (aA.app ⟨b⟩).toFunctor.obj hu)) =
                  (aA.app ⟨b'⟩).toFunctor.map (eqToHom (congrArg
                      ((schemeStack A0_U).toSchPseudofunctor.map v.toLoc).toFunctor.obj hu)) ≫
                    (aA.naturality v.toLoc).hom.toNatTrans.app u₂ := by
                intro u₁ u₂ hu; subst hu; simp
              have h_map_eq_comp : ∀ {𝒞 𝒟 : Type (u + 1)} [Category.{u} 𝒞] [Category.{u} 𝒟]
                  (F : 𝒞 ⥤ 𝒟) {A B C D : 𝒞} (f : A ⟶ B) (g : C ⟶ D)
                  (p : A = C) (q : D = B) (q' : B = D),
                  f = eqToHom p ≫ g ≫ eqToHom q →
                  F.map f ≫ F.map (eqToHom q') = eqToHom (congrArg F.obj p) ≫ F.map g := by
                intro _ _ _ _ F _ _ _ _ f g p q q' h
                subst p; subst q; simp [h]
              have h_chase_inv : ∀ {𝒞 : Type (u + 1)} [Category.{u} 𝒞]
                  {A₀ A₁ A₂ B₁ B₂ C₁ C₂ D₁ D₂ E₁ E₂ F₀ : 𝒞}
                  (fR : A₀ ⟶ A₁) (nW : A₁ ⟶ A₂) (F_r : A₂ ⟶ B₁)
                  (F_eq : B₁ ⟶ B₂) (F_rt : B₂ ⟶ C₁) (nT_inv : C₁ ⟶ C₂)
                  (nA₁ : D₁ ≅ B₁) (nA₂ : D₂ ≅ B₂)
                  (r' : A₀ ⟶ E₁) (gR : E₁ ⟶ D₁) (gRT : E₂ ⟶ D₂)
                  (eq_E : E₁ ⟶ E₂) (eq_D : D₁ ⟶ D₂)
                  (rt' : E₂ ⟶ F₀) (fRT : F₀ ⟶ C₂),
                  (fR ≫ nW ≫ F_r ≫ nA₁.inv = r' ≫ gR) →
                  (nA₁.hom ≫ F_eq = eq_D ≫ nA₂.hom) →
                  (gR ≫ eq_D = eq_E ≫ gRT) →
                  (rt' ≫ fRT = gRT ≫ nA₂.hom ≫ F_rt ≫ nT_inv) →
                  fR ≫ nW ≫ F_r ≫ F_eq ≫ F_rt ≫ nT_inv = r' ≫ eq_E ≫ rt' ≫ fRT := by
                intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ fR nW F_r F_eq F_rt nT_inv nA₁ nA₂
                  r' gR gRT eq_E eq_D rt' fRT h1 h2 h3 h4
                have h1' : fR ≫ nW ≫ F_r = r' ≫ gR ≫ nA₁.hom := by
                  have := congrArg (· ≫ nA₁.hom) h1
                  simpa [Category.assoc] using this
                calc fR ≫ nW ≫ F_r ≫ F_eq ≫ F_rt ≫ nT_inv
                    = (fR ≫ nW ≫ F_r) ≫ F_eq ≫ F_rt ≫ nT_inv := by simp only [Category.assoc]
                  _ = (r' ≫ gR ≫ nA₁.hom) ≫ F_eq ≫ F_rt ≫ nT_inv := by rw [h1']
                  _ = r' ≫ gR ≫ (nA₁.hom ≫ F_eq) ≫ F_rt ≫ nT_inv := by simp only [Category.assoc]
                  _ = r' ≫ gR ≫ (eq_D ≫ nA₂.hom) ≫ F_rt ≫ nT_inv := by rw [h2]
                  _ = r' ≫ (gR ≫ eq_D) ≫ nA₂.hom ≫ F_rt ≫ nT_inv := by simp only [Category.assoc]
                  _ = r' ≫ (eq_E ≫ gRT) ≫ nA₂.hom ≫ F_rt ≫ nT_inv := by rw [h3]
                  _ = r' ≫ eq_E ≫ (gRT ≫ nA₂.hom ≫ F_rt ≫ nT_inv) := by simp only [Category.assoc]
                  _ = r' ≫ eq_E ≫ rt' ≫ fRT := by rw [h4]
              simp only [Iso.trans_hom, eqToIso.hom, Functor.map_comp, Category.assoc]
              exact h_chase_inv
                ((aW.app ⟨b'⟩).toFunctor.map eR₀.hom.fst)
                ((aW.naturality v.toLoc).hom.toNatTrans.app _)
                ((X.toSchPseudofunctor.map v.toLoc).toFunctor.map _)
                ((X.toSchPseudofunctor.map v.toLoc).toFunctor.map _)
                ((X.toSchPseudofunctor.map v.toLoc).toFunctor.map _)
                ((t.naturality v.toLoc).inv.toNatTrans.app _)
                ((Cat.Hom.toNatIso (aA.naturality v.toLoc)).app _)
                ((Cat.Hom.toNatIso (aA.naturality v.toLoc)).app _)
                _ ((aA.app ⟨b'⟩).toFunctor.map eR₀.hom.snd)
                ((aA.app ⟨b'⟩).toFunctor.map eRT.hom.fst)
                _ ((aA.app ⟨b'⟩).toFunctor.map (eqToHom _))
                _ ((t.app ⟨b'⟩).toFunctor.map eRT.hom.snd)
                hwR₀
                (h_nat_aA _ _ (ULift.ext (Discrete.ext ((hcond_Q₀ b x).trans
                  (hRT_src b (pr2_Q₀.app b x)).symm))))
                (h_map_eq_comp (aA.app ⟨b'⟩).toFunctor eR₀.hom.snd eRT.hom.fst _ _ _ hsnd_eq)
                hwRT.symm)
        exact h_iso_eq R b' ⟨e1 ≪≫ e2 ≪≫ e3 ≪≫ e4⟩ }
  have hψ_inv_cond : ψ_inv_1 ≫ R.toBase = pr2_Q₀ ≫ yoneda.map p_T := by
    ext b x; exact hinv_base b x
  let ψ_inv : Q₀ ⟶ Q₁ := pullback.lift ψ_inv_1 pr2_Q₀ hψ_inv_cond
  have hψ_hi : ψ_hom ≫ ψ_inv = 𝟙 Q₁ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      ext b x
      have := R.isEquivalence b
      have := R₀.isEquivalence b
      have h1 : pr1_Q₀.app b (ψ_hom.app b x) = fwdR₀ b x :=
        congrArg (fun m => m.app b x) (pullback.lift_fst ψ_hom_1 pr2_Q₁ hψ_hom_cond)
      have h2 : pr2_Q₀.app b (ψ_hom.app b x) = pr2_Q₁.app b x :=
        congrArg (fun m => m.app b x) (pullback.lift_snd ψ_hom_1 pr2_Q₁ hψ_hom_cond)
      change invR b (ψ_hom.app b x) = pr1_Q₁.app b x
      let e1 := (R.equiv b).objObjPreimageIso (invObj b (ψ_hom.app b x))
      let eR₀ := eqToIso (congrArg (fun r => (R₀.equiv b).obj (ULift.up (Discrete.mk r))) h1) ≪≫
        (R₀.equiv b).objObjPreimageIso (fwdObj b x)
      have h_eq_t : (invObj b (ψ_hom.app b x)).snd =
          ((R.equiv b).obj (ULift.up (Discrete.mk (pr1_Q₁.app b x)))).snd := by
        apply ULift.ext; apply Discrete.ext
        dsimp [invObj]; rw [h2, hRT_base b (pr2_Q₁.app b x), ← hcond_Q₁ b x]; rfl
      let e2 : invObj b (ψ_hom.app b x) ≅ (R.equiv b).obj (ULift.up (Discrete.mk (pr1_Q₁.app b x))) :=
        CategoricalPullback.mkIso
          (Iso.mk eR₀.hom.fst eR₀.inv.fst (congrArg CategoricalPullback.Hom.fst eR₀.hom_inv_id)
            (congrArg CategoricalPullback.Hom.fst eR₀.inv_hom_id))
          (eqToIso h_eq_t)
          (by
            have hw := eR₀.hom.w
            dsimp [invObj, fwdObj] at hw ⊢
            have h_snd : eR₀.hom.snd = eqToHom (by
              apply ULift.ext; apply Discrete.ext
              change R₀.toBase.app b (pr1_Q₀.app b (ψ_hom.app b x)) =
                ((R_T.equiv b).obj (ULift.up (Discrete.mk (π_T.a.app b (pr2_Q₁.app b x))))).fst.down.as
              rw [hcond_Q₀ b (ψ_hom.app b x), h2, hRT_src b (pr2_Q₁.app b x)]) :=
              @Subsingleton.elim _
                (instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
                  (F := yoneda.obj A0_U) (T := b.unop) _ _) _ _
            have h_map_eq : ∀ {𝒞 𝒟 : Type (u + 1)} [Category.{u} 𝒞] [Category.{u} 𝒟]
                (F : 𝒞 ⥤ 𝒟) {A₀ B₀ : 𝒞} (h : A₀ = B₀),
                F.map (eqToHom h) = eqToHom (congrArg F.obj h) := by
              intro _ _ _ _ F _ _ h; cases h; simp
            erw [h_snd, h_map_eq (aA.app ⟨b⟩).toFunctor _] at hw
            have h_rt_congr : ∀ {u₁ u₂ : b.unop ⟶ π_T.U} (hu : u₁ = u₂),
                ((R_T.equiv b).obj (ULift.up (Discrete.mk (π_T.a.app b u₁)))).iso.hom =
                  eqToHom (by rw [hu]) ≫
                    ((R_T.equiv b).obj (ULift.up (Discrete.mk (π_T.a.app b u₂)))).iso.hom ≫
                    eqToHom (by rw [hu]) := by
              intro u₁ u₂ hu; subst hu; simp
            have h_cancel_iso : ∀ {𝒞 : Type (u + 1)} [Category.{u} 𝒞]
                {A B C D E F G H : 𝒞}
                (f : A ⟶ B) (rx : B ⟶ C) (r₀ : A ⟶ D)
                (rt : E ≅ F) (rt₀ : G ⟶ H) (k : H ⟶ C)
                (p₁ : C = F) (p₂ : D = E) (p₃ : D = G) (q₁ : G = E) (q₂ : F = H) (p₄ : H = C),
                f ≫ rx ≫ eqToHom p₁ ≫ rt.inv = r₀ ≫ eqToHom p₂ →
                rt₀ = eqToHom q₁ ≫ rt.hom ≫ eqToHom q₂ →
                k = eqToHom p₄ →
                f ≫ rx = (r₀ ≫ eqToHom p₃ ≫ rt₀) ≫ k := by
              intro _ _ _ _ _ _ _ _ _ _ f rx r₀ rt rt₀ k p₁ p₂ p₃ q₁ q₂ p₄ hw' hrt hk
              subst p₁; subst p₂; subst p₃; subst q₂
              simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hw' hrt hk ⊢
              rw [hk, hrt, Category.comp_id, ← hw', Category.assoc,
                Category.assoc, Iso.inv_hom_id, Category.comp_id]
            exact h_cancel_iso
              ((aW.app ⟨b⟩).toFunctor.map eR₀.hom.fst) _ _
              ((R_T.equiv b).obj (ULift.up (Discrete.mk (π_T.a.app b (pr2_Q₁.app b x))))).iso _
              ((t.app ⟨b⟩).toFunctor.map (eqToIso h_eq_t).hom)
              _ _ _ _ _ _ hw (h_rt_congr h2) (h_map_eq (t.app ⟨b⟩).toFunctor h_eq_t))
      exact h_iso_eq R b ⟨e1 ≪≫ e2⟩
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.id_comp]
  have hψ_ih : ψ_inv ≫ ψ_hom = 𝟙 Q₀ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      ext b x
      have := R.isEquivalence b
      have := R₀.isEquivalence b
      have h1 : pr1_Q₁.app b (ψ_inv.app b x) = invR b x :=
        congrArg (fun m => m.app b x) (pullback.lift_fst ψ_inv_1 pr2_Q₀ hψ_inv_cond)
      have h2 : pr2_Q₁.app b (ψ_inv.app b x) = pr2_Q₀.app b x :=
        congrArg (fun m => m.app b x) (pullback.lift_snd ψ_inv_1 pr2_Q₀ hψ_inv_cond)
      change fwdR₀ b (ψ_inv.app b x) = pr1_Q₀.app b x
      let e1 := (R₀.equiv b).objObjPreimageIso (fwdObj b (ψ_inv.app b x))
      let eR := eqToIso (congrArg (fun r => (R.equiv b).obj (ULift.up (Discrete.mk r))) h1) ≪≫
        (R.equiv b).objObjPreimageIso (invObj b x)
      have h_eq_aA : (fwdObj b (ψ_inv.app b x)).snd =
          ((R₀.equiv b).obj (ULift.up (Discrete.mk (pr1_Q₀.app b x)))).snd := by
        apply ULift.ext; apply Discrete.ext
        dsimp [fwdObj]; rw [h2, hRT_src b (pr2_Q₀.app b x), ← hcond_Q₀ b x]; rfl
      let e2 : fwdObj b (ψ_inv.app b x) ≅ (R₀.equiv b).obj (ULift.up (Discrete.mk (pr1_Q₀.app b x))) :=
        CategoricalPullback.mkIso
          (Iso.mk eR.hom.fst eR.inv.fst (congrArg CategoricalPullback.Hom.fst eR.hom_inv_id)
            (congrArg CategoricalPullback.Hom.fst eR.inv_hom_id))
          (eqToIso h_eq_aA)
          (by
            have hw := eR.hom.w
            dsimp [invObj, fwdObj] at hw ⊢
            have h_snd : eR.hom.snd = eqToHom (by
              apply ULift.ext; apply Discrete.ext
              change R.toBase.app b (pr1_Q₁.app b (ψ_inv.app b x)) =
                ((R_T.equiv b).obj (ULift.up (Discrete.mk (π_T.a.app b (pr2_Q₀.app b x))))).snd.down.as
              rw [hcond_Q₁ b (ψ_inv.app b x), h2, hRT_base b (pr2_Q₀.app b x)]) :=
              @Subsingleton.elim _
                (instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
                  (F := yoneda.obj T) (T := b.unop) _ _) _ _
            have h_map_eq : ∀ {𝒞 𝒟 : Type (u + 1)} [Category.{u} 𝒞] [Category.{u} 𝒟]
                (F : 𝒞 ⥤ 𝒟) {A₀ B₀ : 𝒞} (h : A₀ = B₀),
                F.map (eqToHom h) = eqToHom (congrArg F.obj h) := by
              intro _ _ _ _ F _ _ h; cases h; simp
            erw [h_snd, h_map_eq (t.app ⟨b⟩).toFunctor _] at hw
            have h_rt_congr : ∀ {u₁ u₂ : b.unop ⟶ π_T.U} (hu : u₁ = u₂),
                ((R_T.equiv b).obj (ULift.up (Discrete.mk (π_T.a.app b u₁)))).iso.inv =
                  eqToHom (by rw [hu]) ≫
                    ((R_T.equiv b).obj (ULift.up (Discrete.mk (π_T.a.app b u₂)))).iso.inv ≫
                    eqToHom (by rw [hu]) := by
              intro u₁ u₂ hu; subst hu; simp
            have h_cancel_iso : ∀ {𝒞 : Type (u + 1)} [Category.{u} 𝒞]
                {A B C D E F G H : 𝒞}
                (f : A ⟶ B) (rx : B ⟶ C) (r₀ : A ⟶ D)
                (rt : E ≅ F) (rt₀ : G ⟶ H) (k : H ⟶ C)
                (p₁ : C = F) (p₂ : D = E) (p₃ : D = G) (q₁ : G = E) (q₂ : F = H) (p₄ : H = C),
                f ≫ rx ≫ eqToHom p₁ ≫ rt.inv = r₀ ≫ eqToHom p₂ →
                rt₀ = eqToHom q₁ ≫ rt.hom ≫ eqToHom q₂ →
                k = eqToHom p₄ →
                f ≫ rx = (r₀ ≫ eqToHom p₃ ≫ rt₀) ≫ k := by
              intro _ _ _ _ _ _ _ _ _ _ f rx r₀ rt rt₀ k p₁ p₂ p₃ q₁ q₂ p₄ hw' hrt hk
              subst p₁; subst p₂; subst p₃; subst q₂
              simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hw' hrt hk ⊢
              rw [hk, hrt, Category.comp_id, ← hw', Category.assoc,
                Category.assoc, Iso.inv_hom_id, Category.comp_id]
            exact h_cancel_iso
              ((aW.app ⟨b⟩).toFunctor.map eR.hom.fst) _ _
              ((R_T.equiv b).obj (ULift.up (Discrete.mk (π_T.a.app b (pr2_Q₀.app b x))))).iso.symm _
              ((aA.app ⟨b⟩).toFunctor.map (eqToIso h_eq_aA).hom)
              _ _ _ _ _ _ hw (h_rt_congr h2) (h_map_eq (aA.app ⟨b⟩).toFunctor h_eq_aA))
      exact h_iso_eq R₀ b ⟨e1 ≪≫ e2⟩
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.id_comp]
  let ψ : Q₁ ≅ Q₀ := Iso.mk ψ_hom ψ_inv hψ_hi hψ_ih
  -- Now construct `E_cmp` as the fiber product of the two étale atlases `c₁` and `c₀` via `ψ`.
  have h_outer₁ : IsPullback (yoneda.map (pullback.fst h_ET p_T))
      (yoneda.map (pullback.snd h_ET p_T)) (π.a ≫ R.toBase) (yoneda.map p_T) := by
    have h1 := (IsPullback.of_hasPullback h_ET p_T).map yoneda
    simpa [h_ET] using h1
  let c₁ : yoneda.obj P₁ ⟶ Q₁ :=
    pullback.lift (yoneda.map (pullback.fst h_ET p_T) ≫ π.a) (yoneda.map (pullback.snd h_ET p_T))
      (by rw [Category.assoc]; exact h_outer₁.w)
  have hsq₁ : IsPullback (yoneda.map (pullback.fst h_ET p_T)) c₁ π.a pr1_Q₁ := by
    have h_bot : IsPullback pr1_Q₁ pr2_Q₁ R.toBase (yoneda.map p_T) :=
      IsPullback.of_hasPullback R.toBase (yoneda.map p_T)
    exact (IsPullback.of_right (by simpa [c₁, pr1_Q₁, pr2_Q₁] using h_outer₁.flip)
      (by simp [c₁, pr1_Q₁]) h_bot.flip).flip
  have h_outer₀ : IsPullback (yoneda.map (pullback.fst h₀ q_T))
      (yoneda.map (pullback.snd h₀ q_T)) (π₀.a ≫ R₀.toBase) (yoneda.map q_T) := by
    have h1 := (IsPullback.of_hasPullback h₀ q_T).map yoneda
    simpa [h₀] using h1
  let c₀ : yoneda.obj P₀ ⟶ Q₀ :=
    pullback.lift (yoneda.map (pullback.fst h₀ q_T) ≫ π₀.a) (yoneda.map (pullback.snd h₀ q_T))
      (by rw [Category.assoc]; exact h_outer₀.w)
  have hsq₀ : IsPullback (yoneda.map (pullback.fst h₀ q_T)) c₀ π₀.a pr1_Q₀ := by
    have h_bot : IsPullback pr1_Q₀ pr2_Q₀ R₀.toBase (yoneda.map q_T) :=
      IsPullback.of_hasPullback R₀.toBase (yoneda.map q_T)
    exact (IsPullback.of_right (by simpa [c₀, pr1_Q₀, pr2_Q₀] using h_outer₀.flip)
      (by simp [c₀, pr1_Q₀]) h_bot.flip).flip
  let hr₀ := π₀.isEtaleAtlas.relativelyRepresentable
  let m₁ : yoneda.obj P₁ ⟶ R₀.space := c₁ ≫ ψ.hom ≫ pr1_Q₀
  let E_cmp : Scheme.{u} := hr₀.pullback m₁
  let e₁ : E_cmp ⟶ P₁ := hr₀.snd m₁
  let f₀_cmp : E_cmp ⟶ π₀.U := yoneda.preimage (hr₀.fst m₁)
  have hsq_cmp : IsPullback (yoneda.map f₀_cmp) (yoneda.map e₁) π₀.a m₁ := by
    simpa [f₀_cmp] using hr₀.isPullback m₁
  have he₁_et : Etale e₁ := π₀.isEtaleAtlas.etale_snd m₁
  have he₁_surj : Surjective e₁ := π₀.isEtaleAtlas.surjective_snd m₁
  have hf₀_cond : f₀_cmp ≫ h₀ = (e₁ ≫ pullback.snd h_ET p_T) ≫ q_T := by
    apply yoneda.map_injective
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp]
    dsimp only [h₀]
    rw [Functor.map_preimage (f := π₀.a ≫ R₀.toBase), ← Category.assoc, hsq_cmp.w, Category.assoc]
    dsimp [m₁, ψ]
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc ψ_hom pr2_Q₀,
      pullback.lift_snd, ← Category.assoc c₁ pr2_Q₁, pullback.lift_snd, Category.assoc]
  let e₀ : E_cmp ⟶ P₀ := pullback.lift f₀_cmp (e₁ ≫ pullback.snd h_ET p_T) hf₀_cond
  have h_comm_snd : e₁ ≫ pullback.snd h_ET p_T = e₀ ≫ pullback.snd h₀ q_T :=
    (pullback.lift_snd f₀_cmp (e₁ ≫ pullback.snd h_ET p_T) hf₀_cond).symm
  have hsq_mid : IsPullback (yoneda.map e₀) (yoneda.map e₁) c₀ (c₁ ≫ ψ.hom) := by
    refine IsPullback.of_right ?_ ?_ hsq₀
    · rw [← Functor.map_comp, pullback.lift_fst]
      simpa [m₁, Category.assoc] using hsq_cmp
    · apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, ← Functor.map_comp,
          pullback.lift_fst, hsq_cmp.w]
        simp only [m₁, Category.assoc]
        rfl
      · rw [Category.assoc, pullback.lift_snd, ← Functor.map_comp, pullback.lift_snd,
          Functor.map_comp, Category.assoc, Category.assoc, pullback.lift_snd]
        simp [c₁, pr2_Q₁]
  have hsq_mid' : IsPullback (yoneda.map e₁) (yoneda.map e₀) c₁ (c₀ ≫ ψ.inv) :=
    hsq_mid.flip.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) ψ.symm
      (by simp) (by simp) (by simp) (by simp)
  have hsq_et₀ : IsPullback (yoneda.map (e₁ ≫ pullback.fst h_ET p_T)) (yoneda.map e₀)
      π.a (c₀ ≫ ψ.inv ≫ pr1_Q₁) := by
    simpa [Functor.map_comp, Category.assoc] using hsq_mid'.paste_horiz hsq₁
  have he₀_et : Etale e₀ := π.isEtaleAtlas.etale.property _ _ e₀ hsq_et₀
  exact ⟨E_cmp, e₁, e₀, he₁_et, he₁_surj, he₀_et, h_comm_snd⟩

/-- Step 5c helper: `aW = pointTrans bW : h_{W.left.obj} ⟶ X` is representable by algebraic spaces
that are flat, locally of finite presentation, and locally quasi-finite on some étale
presentation. -/
private theorem isRepresentableWith_of_quasiDM_chart
    (X : StackInGroupoids.{u}) (hX : IsAlgebraicStack X)
    (toBase : StackInGroupoids.Hom X (schemeStack (⊤_ Scheme.{u})))
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS : B.Contains (⊤_ Scheme.{u}))
    (A0 : SmoothAtlas X.toSchPseudofunctor) (hA0 : B.Contains A0.U)
    (hA : ∃ (A : SmoothAtlas X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (W : Stacks.AlgebraicGeometry.BigFppfOver B (⊤_ Scheme.{u}) hS)
    (f : Stacks.AlgebraicGeometry.Stack.schemeStack.{u, u} B (⊤_ Scheme.{u}) hS W ⟶
      (⟨StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hS ⟨X, toBase⟩,
        StacksBridge.isAlgebraicStack_toCatFiberedInGroupoids.{u, u} B (⊤_ Scheme.{u}) hS
          ⟨X, toBase⟩ hX hA⟩ :
        Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, u} B (⊤_ Scheme.{u}) hS))
    (hFlat : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsFlat B (⊤_ Scheme.{u}) hS f)
    (hLfp : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsLocallyOfFinitePresentation
      B (⊤_ Scheme.{u}) hS f)
    (hQf : Stacks.AlgebraicGeometry.Stack.IsLocallyQuasiFinite B (⊤_ Scheme.{u}) hS f.hom)
    (bW : X.toSchPseudofunctor.obj (.mk (op W.left.obj)))
    (hstr_W : (⟨X, toBase⟩ : StackOver (⊤_ Scheme.{u})).str bW = W.hom.hom)
    (hβW : (StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hS ⟨X, toBase⟩).obj
      (f.hom.hom.toFunctor.obj (Over.mk (𝟙 W))) = ⟨⟨W, bW⟩, hstr_W⟩) :
    IsRepresentableWith
      (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation ⊓ @LocallyQuasiFinite))
      (pointTrans X.toSchPseudofunctor W.left.obj bW) := by
  classical
  let aW : StackInGroupoids.Hom (schemeStack W.left.obj) X :=
    pointTrans X.toSchPseudofunctor W.left.obj bW
  obtain ⟨R₀, π₀, h_flat₀, h_lfp₀, h_lqf₀⟩ :=
    exists_atlas_props_over_smoothAtlas X hX toBase B hS A0 hA0 hA W f hFlat hLfp hQf
      bW hstr_W hβW
  let h₀ : π₀.U ⟶ A0.U := yoneda.preimage (π₀.a ≫ R₀.toBase)
  have : LocallyOfFinitePresentation h₀ := h_lfp₀
  have h_lft₀ : LocallyOfFiniteType h₀ := inferInstance
  refine ⟨fun T => (schemeStack W.left.obj).isGroupoid T, fun T => X.isGroupoid T,
    fun T t => ?_⟩
  obtain ⟨R, -⟩ := (hX.diagonal W.left.obj aW).2.2 T t
  obtain ⟨E, a_E, ha_E⟩ := R.isAlgebraicSpace.exists_etaleAtlas
  let π : EtalePresentation R.space := ⟨E, a_E, ha_E⟩
  refine ⟨R, π, ?_⟩
  let h_ET : E ⟶ T := yoneda.preimage (π.a ≫ R.toBase)
  obtain ⟨R_T, π_T, hp_smooth⟩ := A0.isSmooth.2.2 T t
  obtain ⟨R_u, π_u, hp_u_surj⟩ := A0.isSurjective.2.2 T t
  let T₁ : Scheme.{u} := π_T.U
  let p_T : T₁ ⟶ T := yoneda.preimage (π_T.a ≫ R_T.toBase)
  let q_T : T₁ ⟶ A0.U := yoneda.preimage (π_T.a ≫ R_T.toSource)
  have hp_surj : Surjective p_T := by
    let p_u : π_u.U ⟶ T := yoneda.preimage (π_u.a ≫ R_u.toBase)
    have : Surjective p_u := hp_u_surj
    have h_iso_eq_R : ∀ (b : Scheme.{u}ᵒᵖ)
        {y z : (Pseudofunctor.ofPresheaf.{u + 1} R_T.space).obj ⟨b⟩},
        Nonempty ((R_T.equiv b).obj y ≅ (R_T.equiv b).obj z) → y.down.as = z.down.as := by
      intro b y z ⟨e⟩
      have := R_T.isEquivalence b
      let f_pre := (R_T.equiv b).preimage e.hom
      rcases f_pre with ⟨f_pre⟩
      exact f_pre
    let φ_iso : R_u.space ⟶ R_T.space :=
      { app := fun b => TypeCat.ofHom fun x =>
          have := R_T.isEquivalence b
          ((R_T.equiv b).objPreimage
            ((R_u.equiv b).obj (ULift.up (Discrete.mk x)))).down.as
        naturality := fun b b' v => by
          ext x
          have := R_T.isEquivalence b
          have := R_T.isEquivalence b'
          let r_x := (R_T.equiv b).objPreimage ((R_u.equiv b).obj (ULift.up (Discrete.mk x)))
          let er_x := (R_T.equiv b).objObjPreimageIso
            ((R_u.equiv b).obj (ULift.up (Discrete.mk x)))
          let e1 := (R_T.equiv b').objObjPreimageIso
            ((R_u.equiv b').obj (ULift.up (Discrete.mk (R_u.space.map v x))))
          let e2 := (R_u.naturality v).app (ULift.up (Discrete.mk x))
          let e3 := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0.map t v).mapIso er_x.symm
          let e4 := (R_T.naturality v).symm.app r_x
          exact h_iso_eq_R b' ⟨e1 ≪≫ e2 ≪≫ e3 ≪≫ e4⟩ }
    have h_φ_base : φ_iso ≫ R_T.toBase = R_u.toBase := by
      ext b x
      have := R_T.isEquivalence b
      let er := (R_T.equiv b).objObjPreimageIso
        ((R_u.equiv b).obj (ULift.up (Discrete.mk x)))
      have h_snd := er.hom.snd
      rcases h_snd with ⟨h_snd⟩
      exact h_snd
    let a_u_T : yoneda.obj π_u.U ⟶ R_T.space := π_u.a ≫ φ_iso
    let E_su : Scheme.{u} := π_T.isEtaleAtlas.relativelyRepresentable.pullback a_u_T
    let e_u : E_su ⟶ π_u.U := π_T.isEtaleAtlas.relativelyRepresentable.snd a_u_T
    let a_su : yoneda.obj E_su ⟶ yoneda.obj T₁ :=
      π_T.isEtaleAtlas.relativelyRepresentable.fst a_u_T
    have hsq_su : IsPullback a_su (yoneda.map e_u) π_T.a a_u_T :=
      π_T.isEtaleAtlas.relativelyRepresentable.isPullback a_u_T
    have he_u_surj : Surjective e_u := π_T.isEtaleAtlas.surjective_snd a_u_T
    let e_s : E_su ⟶ T₁ := yoneda.preimage a_su
    have h_comm : e_s ≫ p_T = e_u ≫ p_u := by
      apply yoneda.map_injective
      rw [Functor.map_comp, Functor.map_comp, Functor.map_preimage, Functor.map_preimage,
        Functor.map_preimage]
      rw [← Category.assoc, hsq_su.w, Category.assoc]
      simpa [a_u_T, Category.assoc] using
        congrArg (fun m => yoneda.map e_u ≫ π_u.a ≫ m) h_φ_base
    refine ⟨fun x => ?_⟩
    obtain ⟨y_u, hy_u⟩ := hp_u_surj.surj x
    obtain ⟨y_su, hy_su⟩ := he_u_surj.surj y_u
    refine ⟨e_s y_su, ?_⟩
    have h := ConcreteCategory.congr_hom (congrArg (fun m => m.base) h_comm) y_su
    dsimp at h
    rw [h, hy_su, hy_u]
  obtain ⟨E_cmp, e₁, e₀, he₁_etale, he₁_surj, he₀_etale, h_cmp_comm⟩ :=
    exists_common_etale_refinement R π R₀ π₀ R_T π_T
  have h_flat₁ : Flat (pullback.snd h_ET p_T) :=
    (Stacks.AlgebraicGeometry.isEtaleLocalOnSourceAndTarget_flat.{u}.iff_forall_exists_etale_neighborhood
      (pullback.snd h_ET p_T)).mpr fun x => by
        obtain ⟨u, hu⟩ := he₁_surj.surj x
        have : Etale e₀ := he₀_etale
        have : Flat h₀ := h_flat₀
        exact ⟨E_cmp, T₁, e₁, 𝟙 T₁, e₀ ≫ pullback.snd h₀ q_T, u,
          he₁_etale, inferInstance, hu, by simpa using h_cmp_comm.symm, inferInstance⟩
  have h_lfp₁ : LocallyOfFinitePresentation (pullback.snd h_ET p_T) :=
    (Stacks.AlgebraicGeometry.isEtaleLocalOnSourceAndTarget_locallyOfFinitePresentation.{u}.iff_forall_exists_etale_neighborhood
      (pullback.snd h_ET p_T)).mpr fun x => by
        obtain ⟨u, hu⟩ := he₁_surj.surj x
        have : Etale e₀ := he₀_etale
        have : LocallyOfFinitePresentation h₀ := h_lfp₀
        exact ⟨E_cmp, T₁, e₁, 𝟙 T₁, e₀ ≫ pullback.snd h₀ q_T, u,
          he₁_etale, inferInstance, hu, by simpa using h_cmp_comm.symm, inferInstance⟩
  have h_lft_lqf₁ : (LocallyOfFiniteType ⊓ LocallyQuasiFinite) (pullback.snd h_ET p_T) :=
    (Stacks.AlgebraicGeometry.isEtaleLocalOnSourceAndTarget_locallyOfFiniteType_inf_locallyQuasiFinite.{u}.iff_forall_exists_etale_neighborhood
      (pullback.snd h_ET p_T)).mpr fun x => by
        obtain ⟨u, hu⟩ := he₁_surj.surj x
        have : Etale e₀ := he₀_etale
        have : LocallyOfFiniteType h₀ := h_lft₀
        have : LocallyQuasiFinite h₀ := h_lqf₀
        exact ⟨E_cmp, T₁, e₁, 𝟙 T₁, e₀ ≫ pullback.snd h₀ q_T, u,
          he₁_etale, inferInstance, hu, by simpa using h_cmp_comm.symm,
          ⟨inferInstance, inferInstance⟩⟩
  have hp_fpqc : Presieve.singleton p_T ∈ Scheme.fpqcPrecoverage T :=
    Scheme.fppfPrecoverage_le_fpqcPrecoverage T
      ⟨fun x => by
        obtain ⟨y, hy⟩ := hp_surj.surj x
        exact ⟨Scheme.forget.obj T₁, Scheme.forget.map p_T,
          Presieve.map.of (Presieve.singleton_self p_T), y, hy⟩,
       fun _ _ hg => by cases hg; exact ⟨inferInstance, inferInstance⟩⟩
  have : Flat h_ET :=
    Stacks.Descent.flat_isLocalAtTarget_fpqc.{u}.of_forall_pullbackSnd hp_fpqc
      (fun hg => by cases hg; exact h_flat₁)
  have : LocallyOfFinitePresentation h_ET :=
    Stacks.Descent.locallyOfFinitePresentation_isLocalAtTarget_fpqc.{u}.of_forall_pullbackSnd
      hp_fpqc (fun hg => by cases hg; exact h_lfp₁)
  have : LocallyQuasiFinite h_ET :=
    Stacks.Descent.locallyQuasiFinite_isLocalAtTarget_fpqc.{u}.of_forall_pullbackSnd hp_fpqc
      (fun hg => by cases hg; exact h_lft_lqf₁.2)
  exact ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩

/-- Step 7 helper: precomposing a representable morphism `aW : h_W ⟶ X` (that is flat, lfp, lqf
on some étale presentation) with an open immersion `U_open.ι : U_open ⟶ W` preserves the property. -/
private theorem isRepresentableWith_comp_openImmersion
    {X : StackInGroupoids.{u}} {W : Scheme.{u}}
    (aW : StackInGroupoids.Hom (schemeStack W) X)
    (haW_rep : IsRepresentableWith
      (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation ⊓ @LocallyQuasiFinite)) aW)
    (U_open : W.Opens) :
    IsRepresentableWith
      (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation ⊓ @LocallyQuasiFinite))
      (Pseudofunctor.StrongTrans.vcomp (schemeStackMap U_open.ι) aW) := by
  classical
  let U : Scheme.{u} := U_open.toScheme
  let a : StackInGroupoids.Hom (schemeStack U) X :=
    Pseudofunctor.StrongTrans.vcomp (schemeStackMap U_open.ι) aW
  refine ⟨fun T => (schemeStack U).isGroupoid T, haW_rep.2.1, fun T t => ?_⟩
  obtain ⟨R, π, hP⟩ := haW_rep.2.2 T t
  have : IsOpenImmersion U_open.ι := inferInstance
  let P_space : SchemePresheaf.{u} := pullback R.toSource (yoneda.map U_open.ι)
  let p₁ : P_space ⟶ R.space := pullback.fst R.toSource (yoneda.map U_open.ι)
  let p₂ : P_space ⟶ yoneda.obj U := pullback.snd R.toSource (yoneda.map U_open.ι)
  let g_π : π.U ⟶ W := yoneda.preimage (π.a ≫ R.toSource)
  let E_U : Scheme.{u} := pullback g_π U_open.ι
  let f_E : E_U ⟶ π.U := pullback.fst g_π U_open.ι
  let u_E : E_U ⟶ U := pullback.snd g_π U_open.ι
  have hfE_open : IsOpenImmersion f_E :=
    MorphismProperty.pullback_fst g_π U_open.ι inferInstance
  let hP_alg : Spaces.IsAlgebraicSpace P_space :=
    isAlgebraicSpace_pullback R.toSource (yoneda.map U_open.ι)
      R.isAlgebraicSpace (Spaces.IsAlgebraicSpace.yoneda_obj U)
      (Spaces.IsAlgebraicSpace.yoneda_obj W)
  have hcond_eq : ∀ (b : Scheme.{u}ᵒᵖ) (x : P_space.obj b),
      R.toSource.app b (p₁.app b x) = p₂.app b x ≫ U_open.ι := fun b x =>
    congrArg (fun (m : P_space ⟶ yoneda.obj W) => m.app b x)
      (pullback.condition (f := R.toSource) (g := yoneda.map U_open.ι))
  have h_disc_eq : ∀ {α : Type u} {x y : ULift.{u + 1} (Discrete α)}
      (_ : @Quiver.Hom _ (CategoryTheory.uliftCategory (Discrete α)).toQuiver x y),
      x = y :=
    fun f => by
      rcases f with ⟨f⟩
      exact ULift.ext (Discrete.ext f)
  have h_map_eqToHom : ∀ {𝒞 𝒟 : Type (u + 1)} [Category.{u} 𝒞] [Category.{u} 𝒟]
      (F : 𝒞 ⥤ 𝒟) {X₀ Y₀ : 𝒞} (h : X₀ = Y₀),
      F.map (eqToHom h) = eqToHom (congrArg F.obj h) := by
    intro _ _ _ _ F _ _ h; cases h; simp
  have h_hom_eq : ∀ {S₀ : Scheme.{u}} {b₀ : Scheme.{u}ᵒᵖ}
      {x y : (schemeStack S₀).toSchPseudofunctor.obj ⟨b₀⟩} (f g : x ⟶ y), f = g :=
    fun {S₀ b₀ _ _} f g =>
      @Subsingleton.elim _
        (instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
          (F := yoneda.obj S₀) (T := b₀.unop) _ _) f g
  let F_a : ∀ b : Scheme.{u}ᵒᵖ,
      (Pseudofunctor.ofPresheaf.{u + 1} P_space).obj ⟨b⟩ ⥤
        CategoricalPullback (a.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor := fun b =>
    { obj := fun x =>
        let px := (R.equiv b).obj (ULift.up (Discrete.mk (p₁.app b x.down.as)))
        { fst := ULift.up (Discrete.mk (p₂.app b x.down.as))
          snd := px.snd
          iso := eqToIso (by
            change (aW.app ⟨b⟩).toFunctor.obj
                (ULift.up (Discrete.mk (p₂.app b x.down.as ≫ U_open.ι))) =
              (aW.app ⟨b⟩).toFunctor.obj px.fst
            congr 1; apply ULift.ext; apply Discrete.ext
            exact (hcond_eq b x.down.as).symm) ≪≫ px.iso }
      map := fun {x y} f =>
        eqToHom (by cases h_disc_eq f; rfl)
      map_id := fun _ => CategoricalPullback.hom_ext (h_hom_eq _ _) (h_hom_eq _ _)
      map_comp := fun _ _ => CategoricalPullback.hom_ext (h_hom_eq _ _) (h_hom_eq _ _) }
  let R_a : SpaceRep a t :=
    { space := P_space
      isAlgebraicSpace := hP_alg
      equiv := F_a
      isEquivalence := fun b => by
        have := R.isEquivalence b
        refine
          { faithful := ⟨fun {x y} f g _ => by
              have hxy : x = y := h_disc_eq f
              cases hxy; rcases f with ⟨f⟩; rcases g with ⟨g⟩; congr⟩
            full := ⟨fun {x y} f => by
              have hu : p₂.app b x.down.as = p₂.app b y.down.as :=
                congrArg (fun z => z.down.as) (h_disc_eq f.fst)
              have hw : R.toSource.app b (p₁.app b x.down.as) =
                  R.toSource.app b (p₁.app b y.down.as) := by
                rw [hcond_eq b x.down.as, hcond_eq b y.down.as]
                exact congrArg (· ≫ U_open.ι) hu
              have hgW : (R.equiv b).obj (ULift.up (Discrete.mk (p₁.app b x.down.as))) ⟶
                  (R.equiv b).obj (ULift.up (Discrete.mk (p₁.app b y.down.as))) :=
                { fst := eqToHom (by apply ULift.ext; apply Discrete.ext; exact hw)
                  snd := f.snd
                  w := by
                    have hw_f := f.w
                    dsimp [F_a] at hw_f
                    have h_f_eq : (a.app ⟨b⟩).toFunctor.map f.fst =
                        eqToHom (by
                          change (aW.app ⟨b⟩).toFunctor.obj
                              (ULift.up (Discrete.mk (p₂.app b x.down.as ≫ U_open.ι))) =
                            (aW.app ⟨b⟩).toFunctor.obj
                              (ULift.up (Discrete.mk (p₂.app b y.down.as ≫ U_open.ι)))
                          congr 1; apply ULift.ext; apply Discrete.ext
                          exact congrArg (· ≫ U_open.ι) hu) := by
                      have h_f : f.fst = @eqToHom
                          ((schemeStack U).toSchPseudofunctor.obj ⟨b⟩)
                          ((schemeStack U).toSchPseudofunctor.obj ⟨b⟩).str.toCategoryStruct _ _
                          (h_disc_eq f.fst) := h_hom_eq _ _
                      rw [h_f]; exact h_map_eqToHom _ _
                    rw [h_f_eq] at hw_f
                    erw [h_map_eqToHom (aW.app ⟨b⟩).toFunctor _]
                    simp only [Category.assoc] at hw_f ⊢
                    have h := congrArg (eqToHom (by
                      change (aW.app ⟨b⟩).toFunctor.obj
                          ((R.equiv b).obj (ULift.up (Discrete.mk (p₁.app b x.down.as)))).fst =
                        (aW.app ⟨b⟩).toFunctor.obj
                          (ULift.up (Discrete.mk (p₂.app b x.down.as ≫ U_open.ι)))
                      congr 1; apply ULift.ext; apply Discrete.ext
                      exact hcond_eq b x.down.as) ≫ ·) hw_f
                    simpa only [← Category.assoc, eqToHom_trans, eqToHom_refl,
                      Category.id_comp] using h }
              have hp1 : p₁.app b x.down.as = p₁.app b y.down.as :=
                congrArg (fun z => z.down.as) (h_disc_eq ((R.equiv b).preimage hgW))
              have hxy : x.down.as = y.down.as := by
                apply (@yonedaEquiv Scheme.{u} _ _ _).symm.injective
                apply pullback.hom_ext
                · rw [← Equiv.apply_eq_iff_eq (@yonedaEquiv Scheme.{u} _ _ _)]
                  change ((@yonedaEquiv Scheme.{u} _ _ _)
                    ((@yonedaEquiv Scheme.{u} _ _ _).symm x.down.as ≫ p₁)) =
                    ((@yonedaEquiv Scheme.{u} _ _ _)
                      ((@yonedaEquiv Scheme.{u} _ _ _).symm y.down.as ≫ p₁))
                  rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply,
                    Equiv.apply_symm_apply]
                  exact hp1
                · rw [← Equiv.apply_eq_iff_eq (@yonedaEquiv Scheme.{u} _ _ _)]
                  change ((@yonedaEquiv Scheme.{u} _ _ _)
                    ((@yonedaEquiv Scheme.{u} _ _ _).symm x.down.as ≫ p₂)) =
                    ((@yonedaEquiv Scheme.{u} _ _ _)
                      ((@yonedaEquiv Scheme.{u} _ _ _).symm y.down.as ≫ p₂))
                  rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply,
                    Equiv.apply_symm_apply]
                  exact hu
              have hxy' : x = y := ULift.ext (Discrete.ext hxy)
              exact ⟨eqToHom hxy',
                CategoricalPullback.hom_ext (h_hom_eq _ _) (h_hom_eq _ _)⟩⟩
            essSurj := ⟨fun q => by
              let qW : CategoricalPullback (aW.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
                { fst := ULift.up (Discrete.mk (q.fst.down.as ≫ U_open.ι))
                  snd := q.snd
                  iso := q.iso }
              let r : (Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b⟩ :=
                (R.equiv b).objPreimage qW
              let er : (R.equiv b).obj r ≅ qW := (R.equiv b).objObjPreimageIso qW
              have hr_src : R.toSource.app b r.down.as = q.fst.down.as ≫ U_open.ι :=
                congrArg (fun z => z.down.as) (h_disc_eq er.hom.fst)
              have hpt_cond :
                  (@yonedaEquiv Scheme.{u} _ _ _).symm r.down.as ≫ R.toSource =
                  (@yonedaEquiv Scheme.{u} _ _ _).symm q.fst.down.as ≫ yoneda.map U_open.ι := by
                apply (@yonedaEquiv Scheme.{u} _ _ _).injective
                rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply,
                  Equiv.apply_symm_apply]
                exact hr_src
              let pt_map : yoneda.obj b.unop ⟶ P_space :=
                pullback.lift
                  ((@yonedaEquiv Scheme.{u} _ _ _).symm r.down.as)
                  ((@yonedaEquiv Scheme.{u} _ _ _).symm q.fst.down.as)
                  hpt_cond
              let x : P_space.obj b := (@yonedaEquiv Scheme.{u} _ _ _) pt_map
              have hx1 : p₁.app b x = r.down.as := by
                have h := congrArg (@yonedaEquiv Scheme.{u} _ _ _)
                  (pullback.lift_fst ((@yonedaEquiv Scheme.{u} _ _ _).symm r.down.as)
                    ((@yonedaEquiv Scheme.{u} _ _ _).symm q.fst.down.as) hpt_cond)
                simpa only [x, pt_map, p₁, yonedaEquiv_comp, Equiv.apply_symm_apply] using h
              have hx2 : p₂.app b x = q.fst.down.as := by
                have h := congrArg (@yonedaEquiv Scheme.{u} _ _ _)
                  (pullback.lift_snd ((@yonedaEquiv Scheme.{u} _ _ _).symm r.down.as)
                    ((@yonedaEquiv Scheme.{u} _ _ _).symm q.fst.down.as) hpt_cond)
                simpa only [x, pt_map, p₂, yonedaEquiv_comp, Equiv.apply_symm_apply] using h
              refine ⟨ULift.up (Discrete.mk x), ⟨CategoricalPullback.mkIso ?_ ?_ ?_⟩⟩
              · exact eqToIso (by apply ULift.ext; apply Discrete.ext; exact hx2)
              · exact (eqToIso (congrArg
                    (fun r' => ((R.equiv b).obj (ULift.up (Discrete.mk r'))).snd) hx1)) ≪≫
                  Iso.mk er.hom.snd er.inv.snd
                    (congrArg CategoricalPullback.Hom.snd er.hom_inv_id)
                    (congrArg CategoricalPullback.Hom.snd er.inv_hom_id)
              · have h_w := er.hom.w
                dsimp [F_a]
                have h_eq_fst : (a.app ⟨b⟩).toFunctor.map
                    (eqToHom (congrArg (fun u => ULift.up (Discrete.mk u)) hx2)) =
                    eqToHom (by
                      change (aW.app ⟨b⟩).toFunctor.obj
                          (ULift.up (Discrete.mk (p₂.app b x ≫ U_open.ι))) =
                        (aW.app ⟨b⟩).toFunctor.obj
                          (ULift.up (Discrete.mk (q.fst.down.as ≫ U_open.ι)))
                      congr 1; apply ULift.ext; apply Discrete.ext
                      exact congrArg (· ≫ U_open.ι) hx2) := by
                  exact h_map_eqToHom _ _
                have h_eq_r : ∀ (r₁ r₂ : R.space.obj b) (hr : r₁ = r₂),
                    ((R.equiv b).obj (ULift.up (Discrete.mk r₁))).iso.hom ≫
                      (t.app ⟨b⟩).toFunctor.map
                        (eqToHom (congrArg
                          (fun r' => ((R.equiv b).obj (ULift.up (Discrete.mk r'))).snd) hr)) =
                    eqToHom (congrArg
                        (fun r' => (aW.app ⟨b⟩).toFunctor.obj
                          ((R.equiv b).obj (ULift.up (Discrete.mk r'))).fst) hr) ≫
                      ((R.equiv b).obj (ULift.up (Discrete.mk r₂))).iso.hom := by
                  intro r₁ r₂ hr; cases hr; simp
                simp only [Category.assoc] at h_w ⊢
                erw [h_eq_fst, ((t.app ⟨b⟩).toFunctor).map_comp]
                have h_r := h_eq_r (p₁.app b x) r.down.as hx1
                rw [← Category.assoc ((R.equiv b).obj (ULift.up (Discrete.mk (p₁.app b x)))).iso.hom,
                  h_r]
                simp only [Category.assoc]
                erw [← h_w]
                have h_er_eq : (aW.app ⟨b⟩).toFunctor.map er.hom.fst =
                    eqToHom (congrArg (aW.app ⟨b⟩).toFunctor.obj (h_disc_eq er.hom.fst)) := by
                  have h_f : er.hom.fst = @eqToHom
                      ((schemeStack W).toSchPseudofunctor.obj ⟨b⟩)
                      ((schemeStack W).toSchPseudofunctor.obj ⟨b⟩).str.toCategoryStruct
                      _ _ (h_disc_eq er.hom.fst) := h_hom_eq _ _
                  rw [h_f]
                  exact h_map_eqToHom _ _
                rw [h_er_eq]
                have h_eq3 : ∀ {𝒞 : Type (u + 1)} [Category.{u} 𝒞] {A B C D E : 𝒞}
                    (h₁ : A = B) (h₂ : B = C) (h₃ : C = D) (h₄ : A = D) (g : D ⟶ E),
                    eqToHom h₄ ≫ g = eqToHom h₁ ≫ eqToHom h₂ ≫ eqToHom h₃ ≫ g := by
                  intro _ _ _ _ _ _ _ h₁ h₂ h₃ _ g; cases h₁; cases h₂; cases h₃; simp
                exact h_eq3 _ _ _ _ q.iso.hom⟩ }
      naturality := fun {b b'} w =>
        NatIso.ofComponents
          (fun x => CategoricalPullback.mkIso
            (eqToIso (by
              apply ULift.ext; apply Discrete.ext
              exact ConcreteCategory.congr_hom (p₂.naturality w) x.down.as))
            (eqToIso (congrArg
                (fun r' => ((R.equiv b').obj (ULift.up (Discrete.mk r'))).snd)
                (ConcreteCategory.congr_hom (p₁.naturality w) x.down.as)) ≪≫
              Iso.mk
                (((R.naturality w).app (ULift.up (Discrete.mk (p₁.app b x.down.as)))).hom.snd)
                (((R.naturality w).app (ULift.up (Discrete.mk (p₁.app b x.down.as)))).inv.snd)
                (congrArg CategoricalPullback.Hom.snd ((R.naturality w).hom_inv_id_app _))
                (congrArg CategoricalPullback.Hom.snd ((R.naturality w).inv_hom_id_app _)))
            (by
              have hw := ((R.naturality w).app
                (ULift.up (Discrete.mk (p₁.app b x.down.as)))).hom.w
              have hp1_nat : p₁.app b' (P_space.map w.toLoc.as x.down.as) =
                  R.space.map w.toLoc.as (p₁.app b x.down.as) :=
                ConcreteCategory.congr_hom (p₁.naturality w.toLoc.as) x.down.as
              have hp2_nat : p₂.app b' (P_space.map w.toLoc.as x.down.as) =
                  (yoneda.obj U).map w.toLoc.as (p₂.app b x.down.as) :=
                ConcreteCategory.congr_hom (p₂.naturality w.toLoc.as) x.down.as
              have h_iso_eq : ∀ (r₁ r₂ : R.space.obj b') (hr : r₁ = r₂),
                  eqToHom (congrArg
                      (fun r' => (aW.app ⟨b'⟩).toFunctor.obj
                        ((R.equiv b').obj (ULift.up (Discrete.mk r'))).fst) hr) ≫
                    ((R.equiv b').obj (ULift.up (Discrete.mk r₂))).iso.hom ≫
                    (t.app ⟨b'⟩).toFunctor.map
                      (eqToHom (congrArg
                        (fun r' => ((R.equiv b').obj (ULift.up (Discrete.mk r'))).snd)
                        hr).symm) =
                  ((R.equiv b').obj (ULift.up (Discrete.mk r₁))).iso.hom := by
                intro r₁ r₂ hr; cases hr; simp
              have h_nat_a : (a.naturality w.toLoc).hom.toNatTrans.app
                    (ULift.up (Discrete.mk (p₂.app b x.down.as))) =
                  (aW.naturality w.toLoc).hom.toNatTrans.app
                    (ULift.up (Discrete.mk (p₂.app b x.down.as ≫ U_open.ι))) := by
                simp only [a, Pseudofunctor.StrongTrans.vcomp, schemeStackMap,
                  Pseudofunctor.StrongTrans.mkOfOplax_naturality]
                change 𝟙 _ ≫ (aW.app ⟨b'⟩).toFunctor.map
                    (((Pseudofunctor.ofPresheafMap (yoneda.map U_open.ι)).toOplax.naturality
                      w.toLoc).hom.toNatTrans.app
                      (ULift.up (Discrete.mk (p₂.app b x.down.as)))) ≫ 𝟙 _ ≫
                  (aW.naturality w.toLoc).hom.toNatTrans.app
                    (ULift.up (Discrete.mk (p₂.app b x.down.as ≫ U_open.ι))) ≫ 𝟙 _ = _
                simp only [Category.id_comp]
                rw [show (((Pseudofunctor.ofPresheafMap (yoneda.map U_open.ι)).toOplax.naturality
                      w.toLoc).hom.toNatTrans.app
                      (ULift.up (Discrete.mk (p₂.app b x.down.as)))) = 𝟙 _ from h_hom_eq _ _]
                erw [((aW.app ⟨b'⟩).toFunctor).map_id, Category.id_comp, Category.comp_id]
              simp only [F_a, Functor.comp_obj, TauCeti.Stack.twoFiberProduct.map,
                TauCeti.Stack.twoFiberProduct.mapIso_hom, Iso.trans_hom, eqToIso.hom,
                Functor.map_comp, Category.assoc] at hw ⊢
              rw [h_nat_a]
              simp only [← Category.assoc] at hw ⊢
              have h_cond_b : p₂.app b x.down.as ≫ U_open.ι =
                  ((R.equiv b).obj (ULift.up (Discrete.mk (p₁.app b x.down.as)))).fst.down.as :=
                (hcond_eq b x.down.as).symm
              have h_lhs_eq :
                  (a.app ⟨b'⟩).toFunctor.map
                      (eqToHom (congrArg (fun u => ULift.up (Discrete.mk u)) hp2_nat)) =
                    eqToHom (congrArg (a.app ⟨b'⟩).toFunctor.obj
                      (congrArg (fun u => ULift.up (Discrete.mk u)) hp2_nat)) :=
                h_map_eqToHom _ _
              have h_mid_eq :
                  (X.toSchPseudofunctor.map w.toLoc).toFunctor.map
                      (eqToHom (congrArg (aW.app ⟨b⟩).toFunctor.obj
                        (congrArg (fun u => ULift.up (Discrete.mk u)) h_cond_b))) =
                    eqToHom (congrArg (X.toSchPseudofunctor.map w.toLoc).toFunctor.obj
                      (congrArg (aW.app ⟨b⟩).toFunctor.obj
                        (congrArg (fun u => ULift.up (Discrete.mk u)) h_cond_b))) :=
                h_map_eqToHom _ _
              erw [h_lhs_eq, h_mid_eq]
              have h_fst_r : (aW.app ⟨b'⟩).toFunctor.map
                  (((R.naturality w).app
                    (ULift.up (Discrete.mk (p₁.app b x.down.as)))).hom.fst) =
                  eqToHom (congrArg (aW.app ⟨b'⟩).toFunctor.obj
                    (h_disc_eq (((R.naturality w).app
                      (ULift.up (Discrete.mk (p₁.app b x.down.as)))).hom.fst))) := by
                rw [show ((R.naturality w).app
                    (ULift.up (Discrete.mk (p₁.app b x.down.as)))).hom.fst =
                  @eqToHom ((schemeStack W).toSchPseudofunctor.obj ⟨b'⟩)
                    ((schemeStack W).toSchPseudofunctor.obj ⟨b'⟩).str.toCategoryStruct
                    _ _ (h_disc_eq (((R.naturality w).app
                      (ULift.up (Discrete.mk (p₁.app b x.down.as)))).hom.fst)) from h_hom_eq _ _]
                exact h_map_eqToHom _ _
              have h_eq_cancel : ∀ {𝒞 : Type (u + 1)} [Category.{u} 𝒞] {A B C : 𝒞}
                  (h : A = B) {f : B ⟶ C} {g : A ⟶ C},
                  eqToHom h ≫ f = g → f = eqToHom h.symm ≫ g := by
                intro _ _ _ _ _ h f g hfg; cases h; simpa using hfg
              have h_nat_w :
                  ((R.equiv b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} aW t w).obj
                    (ULift.up (Discrete.mk (p₁.app b x.down.as)))).iso.hom =
                  eqToHom (congrArg (aW.app ⟨b'⟩).toFunctor.obj
                      (h_disc_eq (((R.naturality w).app
                        (ULift.up (Discrete.mk (p₁.app b x.down.as)))).hom.fst))).symm ≫
                    ((R.equiv b').obj (ULift.up (Discrete.mk (R.space.map w.toLoc.as (p₁.app b x.down.as))))).iso.hom ≫
                    (t.app ⟨b'⟩).toFunctor.map
                      (((R.naturality w).app (ULift.up (Discrete.mk (p₁.app b x.down.as)))).hom.snd) := by
                have hw1 := hw
                erw [h_fst_r] at hw1
                exact h_eq_cancel _ hw1
              have h_iso_eq' := h_iso_eq (p₁.app b' (P_space.map w.toLoc.as x.down.as))
                (R.space.map w.toLoc.as (p₁.app b x.down.as)) hp1_nat
              have h_nat_gen : ∀ (u₁ u₂ : ULift.{u + 1} (Discrete (b.unop ⟶ W)))
                  (hu : u₁ = u₂),
                  (aW.naturality w.toLoc).hom.toNatTrans.app u₁ =
                  eqToHom (congrArg (fun u => (aW.app ⟨b'⟩).toFunctor.obj
                      (((schemeStack W).toSchPseudofunctor.map w.toLoc).toFunctor.obj u))
                      hu) ≫
                    (aW.naturality w.toLoc).hom.toNatTrans.app u₂ ≫
                    (X.toSchPseudofunctor.map w.toLoc).toFunctor.map
                      (eqToHom (congrArg (aW.app ⟨b⟩).toFunctor.obj hu.symm)) := by
                intro u₁ u₂ hu; subst hu
                rw [eqToHom_refl, eqToHom_refl]
                erw [(X.toSchPseudofunctor.map w.toLoc).toFunctor.map_id,
                  Category.id_comp, Category.comp_id]
              have h_eq_nat := h_nat_gen
                (ULift.up (Discrete.mk (p₂.app b x.down.as ≫ U_open.ι)))
                ((R.equiv b).obj (ULift.up (Discrete.mk (p₁.app b x.down.as)))).fst
                (ULift.ext (Discrete.ext h_cond_b))
              have h_mid_step :
                  (aW.naturality w.toLoc).hom.toNatTrans.app
                      (ULift.up (Discrete.mk (p₂.app b x.down.as ≫ U_open.ι))) ≫
                    (eqToHom (congrArg (X.toSchPseudofunctor.map w.toLoc).toFunctor.obj
                      (congrArg (aW.app ⟨b⟩).toFunctor.obj
                        (congrArg (fun u => ULift.up (Discrete.mk u)) h_cond_b))) ≫
                    (X.toSchPseudofunctor.map w.toLoc).toFunctor.map
                      ((R.equiv b).obj (ULift.up (Discrete.mk (p₁.app b x.down.as)))).iso.hom) ≫
                    (t.naturality w.toLoc).inv.toNatTrans.app
                      ((R.equiv b).obj (ULift.up (Discrete.mk (p₁.app b x.down.as)))).snd =
                  eqToHom (congrArg (fun u => (aW.app ⟨b'⟩).toFunctor.obj
                      (((schemeStack W).toSchPseudofunctor.map w.toLoc).toFunctor.obj u))
                      (ULift.ext (Discrete.ext h_cond_b))) ≫
                    (aW.naturality w.toLoc).hom.toNatTrans.app
                      ((R.equiv b).obj (ULift.up (Discrete.mk (p₁.app b x.down.as)))).fst ≫
                    (X.toSchPseudofunctor.map w.toLoc).toFunctor.map
                      ((R.equiv b).obj (ULift.up (Discrete.mk (p₁.app b x.down.as)))).iso.hom ≫
                    (t.naturality w.toLoc).inv.toNatTrans.app
                      ((R.equiv b).obj (ULift.up (Discrete.mk (p₁.app b x.down.as)))).snd := by
                rw [h_eq_nat]
                simp only [Category.assoc]
                congr 1; congr 1
                erw [h_map_eqToHom (X.toSchPseudofunctor.map w.toLoc).toFunctor _]
                have h_eq2 : ∀ {𝒞 : Type (u + 1)} [Category.{u} 𝒞] {A B C : 𝒞}
                    (h₁ : A = B) (h₂ : B = A) (g : A ⟶ C),
                    eqToHom h₁ ≫ eqToHom h₂ ≫ g = g := by
                  intro _ _ _ _ _ h₁ _ g; cases h₁; simp
                exact h_eq2 _ _ _
              simp only [Category.assoc]
              erw [h_mid_step]
              have h_nat_w' :
                  (aW.naturality w.toLoc).hom.toNatTrans.app
                      ((R.equiv b).obj (ULift.up (Discrete.mk (p₁.app b x.down.as)))).fst ≫
                    (X.toSchPseudofunctor.map w.toLoc).toFunctor.map
                      ((R.equiv b).obj (ULift.up (Discrete.mk (p₁.app b x.down.as)))).iso.hom ≫
                    (t.naturality w.toLoc).inv.toNatTrans.app
                      ((R.equiv b).obj (ULift.up (Discrete.mk (p₁.app b x.down.as)))).snd =
                  eqToHom (congrArg (aW.app ⟨b'⟩).toFunctor.obj
                      (h_disc_eq (((R.naturality w).app
                        (ULift.up (Discrete.mk (p₁.app b x.down.as)))).hom.fst))).symm ≫
                    ((R.equiv b').obj (ULift.up (Discrete.mk (R.space.map w.toLoc.as (p₁.app b x.down.as))))).iso.hom ≫
                    (t.app ⟨b'⟩).toFunctor.map
                      (((R.naturality w).app (ULift.up (Discrete.mk (p₁.app b x.down.as)))).hom.snd) := by
                exact h_nat_w
              rw [h_nat_w']
              erw [← h_iso_eq']
              have h_t_cancel : ∀ {s₁ s₂ s₃ : (schemeStack T).toSchPseudofunctor.obj ⟨b'⟩}
                  (f : s₁ ⟶ s₂) (g : s₂ ⟶ s₁) (k : s₁ ⟶ s₃),
                  (t.app ⟨b'⟩).toFunctor.map f ≫ (t.app ⟨b'⟩).toFunctor.map (g ≫ k) =
                  (t.app ⟨b'⟩).toFunctor.map k := by
                intro _ _ _ f g k
                rw [← ((t.app ⟨b'⟩).toFunctor).map_comp, ← Category.assoc,
                  show f ≫ g = 𝟙 _ from h_hom_eq _ _, Category.id_comp]
              have h_rhs_eq : ∀ {𝒞 : Type (u + 1)} [Category.{u} 𝒞] {A B C D E : 𝒞}
                  (e : A ⟶ B) (g : B ⟶ C) (k₁ : C ⟶ D) (k₂ : D ⟶ E),
                  (e ≫ g ≫ k₁) ≫ k₂ = e ≫ g ≫ (k₁ ≫ k₂) := by
                intro _ _ _ _ _ _ _ e g k₁ k₂; simp only [Category.assoc]
              erw [h_rhs_eq, h_t_cancel]
              have h_eq_fin : ∀ {𝒞 : Type (u + 1)} [Category.{u} 𝒞] {A B C D E F : 𝒞}
                  (h₁ : A = B) (h₂ : B = C) (h₃ : C = D)
                  (h₄ : A = E) (h₅ : E = D) (g : D ⟶ F),
                  eqToHom h₁ ≫ eqToHom h₂ ≫ eqToHom h₃ ≫ g =
                  eqToHom h₄ ≫ eqToHom h₅ ≫ g := by
                intro _ _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ _ g
                cases h₁; cases h₂; cases h₃; cases h₄; simp
              exact h_eq_fin (𝒞 := X.toSchPseudofunctor.obj ⟨b'⟩) _ _ _ _ _ _))
          (fun {x y} f => CategoricalPullback.hom_ext (h_hom_eq _ _) (h_hom_eq _ _)) }
  have hRa_toBase : R_a.toBase = p₁ ≫ R.toBase := by
    ext b x; rfl
  have h_outer : IsPullback (yoneda.map f_E) (yoneda.map u_E)
      (π.a ≫ R.toSource) (yoneda.map U_open.ι) := by
    have h1 : IsPullback (yoneda.map f_E) (yoneda.map u_E)
        (yoneda.map g_π) (yoneda.map U_open.ι) :=
      (IsPullback.of_hasPullback g_π U_open.ι).map yoneda
    simpa [g_π] using h1
  let c_U : yoneda.obj E_U ⟶ P_space :=
    pullback.lift (yoneda.map f_E ≫ π.a) (yoneda.map u_E) (by
      rw [Category.assoc]; exact h_outer.w)
  have hsq_U' : IsPullback (yoneda.map f_E) c_U π.a p₁ := by
    have h_bot : IsPullback p₁ p₂ R.toSource (yoneda.map U_open.ι) :=
      IsPullback.of_hasPullback R.toSource (yoneda.map U_open.ι)
    exact (IsPullback.of_right (by simpa [c_U, p₁, p₂] using h_outer.flip)
      (by simp [c_U, p₁]) h_bot.flip).flip
  have hc_rep : yoneda.relativelyRepresentable c_U := by
    intro Z g
    let hr := π.isEtaleAtlas.relativelyRepresentable
    let W_Z : Scheme.{u} := hr.pullback (g ≫ p₁)
    let snd_Z : W_Z ⟶ Z := hr.snd (g ≫ p₁)
    let fst_Z : yoneda.obj W_Z ⟶ yoneda.obj π.U := hr.fst (g ≫ p₁)
    have hsq_Z : IsPullback fst_Z (yoneda.map snd_Z) π.a (g ≫ p₁) :=
      hr.isPullback (g ≫ p₁)
    let fst_E : yoneda.obj W_Z ⟶ yoneda.obj E_U :=
      hsq_U'.lift fst_Z (yoneda.map snd_Z ≫ g) hsq_Z.w
    refine ⟨W_Z, snd_Z, fst_E, ?_⟩
    exact IsPullback.of_right (by simpa [fst_E] using hsq_Z)
      (hsq_U'.lift_snd fst_Z (yoneda.map snd_Z ≫ g) hsq_Z.w) hsq_U'
  have h_snd_iso : ∀ (Z : Scheme.{u}) (g : yoneda.obj Z ⟶ P_space),
      ∃ e : hc_rep.pullback g ≅ π.isEtaleAtlas.relativelyRepresentable.pullback (g ≫ p₁),
        e.hom ≫ π.isEtaleAtlas.relativelyRepresentable.snd (g ≫ p₁) = hc_rep.snd g := by
    intro Z g
    let hr := π.isEtaleAtlas.relativelyRepresentable
    have h_paste : IsPullback (hc_rep.fst g ≫ yoneda.map f_E) (yoneda.map (hc_rep.snd g))
        π.a (g ≫ p₁) := (hc_rep.isPullback g).paste_horiz hsq_U'
    have h_orig : IsPullback (hr.fst (g ≫ p₁)) (yoneda.map (hr.snd (g ≫ p₁)))
        π.a (g ≫ p₁) := hr.isPullback (g ≫ p₁)
    let e_y : yoneda.obj (hc_rep.pullback g) ≅ yoneda.obj (hr.pullback (g ≫ p₁)) :=
      h_paste.isoIsPullback _ _ h_orig
    refine ⟨yoneda.preimageIso e_y, ?_⟩
    apply yoneda.map_injective
    simp [e_y]
  have hc_atlas : Spaces.EtaleAtlas c_U :=
    Spaces.EtaleAtlas.of_snd hc_rep
      (fun Z g => by
        obtain ⟨e, he⟩ := h_snd_iso Z g
        have : Etale (π.isEtaleAtlas.relativelyRepresentable.snd (g ≫ p₁)) :=
          π.isEtaleAtlas.etale_snd (g ≫ p₁)
        rw [← he]; infer_instance)
      (fun Z g => by
        obtain ⟨e, he⟩ := h_snd_iso Z g
        have : Surjective (π.isEtaleAtlas.relativelyRepresentable.snd (g ≫ p₁)) :=
          π.isEtaleAtlas.surjective_snd (g ≫ p₁)
        rw [← he]; infer_instance)
  let π_U : EtalePresentation R_a.space :=
    { U := E_U
      a := c_U
      isEtaleAtlas := hc_atlas }
  refine ⟨R_a, π_U, ?_⟩
  have h_base_eq : yoneda.preimage (π_U.a ≫ R_a.toBase) =
      f_E ≫ yoneda.preimage (π.a ≫ R.toBase) := by
    apply yoneda.map_injective
    rw [Functor.map_preimage, Functor.map_comp, Functor.map_preimage]
    dsimp [π_U]
    rw [hRa_toBase, ← Category.assoc, show c_U ≫ p₁ = yoneda.map f_E ≫ π.a from
      pullback.lift_fst _ _ _, Category.assoc]
  rw [h_base_eq]
  have : Flat (yoneda.preimage (π.a ≫ R.toBase)) := hP.1.1
  have : LocallyOfFinitePresentation (yoneda.preimage (π.a ≫ R.toBase)) := hP.1.2
  have : LocallyQuasiFinite (yoneda.preimage (π.a ≫ R.toBase)) := hP.2
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact MorphismProperty.comp_mem (@Flat) f_E _ inferInstance hP.1.1
  · exact MorphismProperty.comp_mem (@LocallyOfFinitePresentation) f_E _ inferInstance hP.1.2
  · exact MorphismProperty.comp_mem (@LocallyQuasiFinite) f_E _ inferInstance hP.2

/-- A point `x` of an algebraic stack `X` with locally quasi-finite inertia lifts to an
affine scheme `U` through a morphism `a : h_U ⟶ X` that is representable by algebraic spaces
that are flat, locally of finite presentation and locally quasi-finite on some étale
presentation (Stacks Project, Tags 06MF and 0CL0). -/
@[blueprint "finite_inertia_atlas_lift"]
theorem finiteInertia_atlas_lift (X : StackInGroupoids.{u})
    (hX : IsAlgebraicStack X)
    (hI : ∀ (S : Scheme.{u}) (a : StackInGroupoids.Hom (schemeStack S) X)
      (R : SpaceRep a a), HoldsViaSome @LocallyQuasiFinite R.isomToBase)
    (x : dmFiniteTypeProperStacks.points X) :
    ∃ (U : Scheme.{u}) (_ : IsAffine U)
      (a : StackInGroupoids.Hom (schemeStack U) X)
      (Sy : Scheme.{u}) (hSy : IsSpecOfField Sy) (uy : Sy ⟶ U),
      IsRepresentableWith
          (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation ⊓ @LocallyQuasiFinite)) a ∧
        (Classical.choose (stackPoints_map_continuous a))
          (show dmFiniteTypeProperStacks.points (schemeStack U) from
            (Quot.mk _ ⟨Sy, hSy, ⟨⟨uy⟩⟩⟩ : StackPoints (schemeStack U))) = x := by
  classical
  -- Step 1: view `X` as a stack over the terminal scheme `S = ⊤_ Scheme.{u}` (`Spec ℤ`).
  let S : Scheme.{u} := ⊤_ Scheme.{u}
  let toBase : StackInGroupoids.Hom X (schemeStack S) :=
    { app := fun b => Cat.Hom.ofFunctor
        { obj := fun _ => ULift.up (Discrete.mk (terminal.from b.as.unop))
          map := fun _ => eqToHom (ULift.ext (Discrete.ext rfl)) }
      naturality := fun {b c} u =>
        Cat.Hom.isoMk (NatIso.ofComponents
          (fun _ => eqToIso (ULift.ext (Discrete.ext (terminal.hom_ext _ _))))
          (fun _ =>
            @Subsingleton.elim _
              (instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
                (F := yoneda.obj S) (T := c.as.unop) _ _) _ _))
      naturality_naturality := fun _ => by
        ext _
        exact @Subsingleton.elim _
          (instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
            (F := yoneda.obj S) (T := _) _ _) _ _
      naturality_id := fun _ => by
        ext _
        exact @Subsingleton.elim _
          (instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
            (F := yoneda.obj S) (T := _) _ _) _ _
      naturality_comp := fun _ _ => by
        ext _
        exact @Subsingleton.elim _
          (instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
            (F := yoneda.obj S) (T := _) _ _) _ _ }
  let 𝒳 : StackOver S := ⟨X, toBase⟩
  -- Step 2: restrict `𝒳` to a bounded big fppf site `B` containing `S`, a smooth atlas chart,
  -- and a field spectrum representing `x`.
  obtain ⟨sx, hsx⟩ : ∃ sx : StackFieldPoint X.toSchPseudofunctor,
      (Quot.mk _ sx : StackPoints X) = x := Quot.exists_rep x
  obtain ⟨A0⟩ := hX.nonempty_smoothAtlas
  obtain ⟨R0, -⟩ := (hX.diagonal A0.U A0.map).2.2 A0.U A0.map
  obtain ⟨U0, a0, ha0⟩ := R0.isAlgebraicSpace.exists_etaleAtlas
  let π0 : EtalePresentation R0.space := ⟨U0, a0, ha0⟩
  let Ts : Set Scheme.{u} := {S, A0.U, π0.U, sx.S}
  obtain ⟨κ, hκ, hsl, hcof, hκmem⟩ := Stacks.AlgebraicGeometry.exists_size_cutoff Ts
  let B : Stacks.AlgebraicGeometry.BigFppfSite.{u} :=
    Stacks.AlgebraicGeometry.BigFppfSite.ofCutoff κ hκ hsl hcof Ts hκmem
  have hS : B.Contains S := hκmem _ (by simp [Ts])
  have hA0 : B.Contains A0.U := hκmem _ (by simp [Ts])
  have hsx_in : B.Contains sx.S := hκmem _ (by simp [Ts])
  have hA : ∃ (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U :=
    ⟨A0, R0, π0, hA0, hκmem _ (by simp [Ts])⟩
  let Xb : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, u} B S hS :=
    ⟨StacksBridge.toCatFiberedInGroupoids B S hS 𝒳,
      StacksBridge.isAlgebraicStack_toCatFiberedInGroupoids.{u, u} B S hS 𝒳 hX hA⟩
  -- Step 3: `Xb` is quasi-DM over `S` from locally quasi-finite inertia (`hI`).
  have hQDM : Stacks.AlgebraicGeometry.Stack.IsQuasiDMOver B S hS Xb :=
    isQuasiDMOver_of_locallyQuasiFinite_inertia X hX hI S toBase B hS hA
  -- Step 4: apply unconditional Stacks 06MF to obtain a flat, lfp, lqf surjective chart `W ⟶ Xb`.
  have hQDM_abs : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsAbsolutelyQuasiDM B S hS hS Xb :=
    Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isAbsolutelyQuasiDM_of_isQuasiDMOver
      B S hS hS Xb hQDM
  obtain ⟨W, f, hSurj, hFlat, hLfp, hQf⟩ :=
    Stacks.AlgebraicGeometry.Stack.hasQuasiDMPresentation_of_isAbsolutelyQuasiDM
      B S hS hS Xb hQDM_abs
  -- Step 5: lift `f : schemeStack W ⟶ Xb` to a morphism `aW : h_{W.left.obj} ⟶ X`.
  let G := StacksBridge.toCatFiberedInGroupoidsToObj B S hS 𝒳
  let yW : Xb.val.val.obj := f.hom.hom.toFunctor.obj (Over.mk (𝟙 W))
  obtain ⟨βW, hβW⟩ : ∃ β : StacksBridge.ToBigFppfObj B S hS 𝒳, G.obj yW = β := ⟨_, rfl⟩
  have hβW_base : βW.base = W := by
    rw [← StacksBridge.toBigFppfProj_obj B S hS 𝒳 βW, ← hβW]
    have h1 : Xb.val.val.p.obj yW = W :=
      congrArg (fun (F : _ ⥤ _) => F.obj (Over.mk (𝟙 W))) f.hom.hom.w
    exact (Functor.congr_obj (StacksBridge.toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒳)
      yW).trans h1
  obtain ⟨⟨T_W, bW_raw⟩, hstr_W⟩ := βW
  dsimp only at hβW_base
  subst T_W
  let bW : X.toSchPseudofunctor.obj (.mk (op W.left.obj)) := bW_raw
  let aW : StackInGroupoids.Hom (schemeStack W.left.obj) X :=
    pointTrans X.toSchPseudofunctor W.left.obj bW
  obtain ⟨w₀, hw₀_eq_sx⟩ :=
    exists_point_lift_of_surjective_chart X hX toBase B hS hA W f hSurj bW hstr_W hβW sx hsx_in
  have hw₀_eq : StackPoints.ofScheme aW w₀ = x := hw₀_eq_sx.trans hsx
  have haW_rep : IsRepresentableWith
      (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation ⊓ @LocallyQuasiFinite)) aW :=
    isRepresentableWith_of_quasiDM_chart X hX toBase B hS A0 hA0 hA W f hFlat hLfp hQf
      bW hstr_W hβW
  -- Step 6: shrink `W.left.obj` to an affine open `U_open` containing `w₀`.
  obtain ⟨_, ⟨(U_open : W.left.obj.Opens), hU_aff, rfl⟩, hw₀_mem, -⟩ :=
    W.left.obj.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ w₀) isOpen_univ
  let U : Scheme.{u} := U_open.toScheme
  have hU_isAff : IsAffine U := hU_aff
  let a : StackInGroupoids.Hom (schemeStack U) X :=
    Pseudofunctor.StrongTrans.vcomp (schemeStackMap U_open.ι) aW
  -- Step 7: restricting along the open immersion `U_open.ι` preserves flat, lfp, lqf.
  have ha_rep : IsRepresentableWith
      (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation ⊓ @LocallyQuasiFinite)) a :=
    isRepresentableWith_comp_openImmersion aW haW_rep U_open
  -- Step 8: the residue field point `z₀ = ⟨w₀, hw₀_mem⟩` of `U` maps to `x`.
  let z₀ : U := ⟨w₀, hw₀_mem⟩
  let Sy : Scheme.{u} := Spec (U.residueField z₀)
  have hSy : IsSpecOfField Sy := ⟨U.residueField z₀, Field.toIsField _, ⟨Iso.refl _⟩⟩
  let uy : Sy ⟶ U := U.fromSpecResidueField z₀
  have hpt : (Classical.choose (stackPoints_map_continuous a))
      (show dmFiniteTypeProperStacks.points (schemeStack U) from
        (Quot.mk _ ⟨Sy, hSy, ⟨⟨uy⟩⟩⟩ : StackPoints (schemeStack U))) = x := by
    have h1 := (Classical.choose_spec (stackPoints_map_continuous a)).2 ⟨Sy, hSy, ⟨⟨uy⟩⟩⟩
    rw [h1, ← hw₀_eq]
    have hz₀_map : U_open.ι z₀ = w₀ := rfl
    let jW : Sy ⟶ Spec (W.left.obj.residueField w₀) :=
      Spec.map (U_open.ι.residueFieldMap z₀) ≫ Spec.map (W.left.obj.residueFieldCongr hz₀_map).inv
    have hjW_comp : jW ≫ W.left.obj.fromSpecResidueField w₀ = uy ≫ U_open.ι := by
      dsimp [jW, uy]
      rw [Category.assoc, W.left.obj.residueFieldCongr_fromSpecResidueField hz₀_map.symm,
        U_open.ι.SpecMap_residueFieldMap_fromSpecResidueField z₀]
    refine Quot.sound ⟨Sy, hSy, 𝟙 Sy, jW, ⟨?_⟩⟩
    have h1_left :
        (X.toSchPseudofunctor.map (𝟙 Sy).op.toLoc).toFunctor.obj
          ((a.app ⟨op Sy⟩).toFunctor.obj (ULift.up (Discrete.mk uy))) ≅
        (aW.app ⟨op Sy⟩).toFunctor.obj (ULift.up (Discrete.mk (uy ≫ U_open.ι))) :=
      (Cat.Hom.toNatIso (X.toSchPseudofunctor.mapId (.mk (op Sy)))).app _
    have h2_mid :
        (aW.app ⟨op Sy⟩).toFunctor.obj (ULift.up (Discrete.mk (uy ≫ U_open.ι))) ≅
        (aW.app ⟨op Sy⟩).toFunctor.obj
          (((schemeStack W.left.obj).toSchPseudofunctor.map jW.op.toLoc).toFunctor.obj
            (((schemeStack W.left.obj).toSchPseudofunctor.map
              (W.left.obj.fromSpecResidueField w₀).op.toLoc).toFunctor.obj
              (ULift.up (Discrete.mk (𝟙 W.left.obj))))) :=
      (aW.app ⟨op Sy⟩).toFunctor.mapIso (eqToIso (by
        apply ULift.ext; apply Discrete.ext
        change uy ≫ U_open.ι = jW ≫ (W.left.obj.fromSpecResidueField w₀ ≫ 𝟙 W.left.obj)
        rw [Category.comp_id, hjW_comp]))
    have h3_right :
        (aW.app ⟨op Sy⟩).toFunctor.obj
          (((schemeStack W.left.obj).toSchPseudofunctor.map jW.op.toLoc).toFunctor.obj
            (((schemeStack W.left.obj).toSchPseudofunctor.map
              (W.left.obj.fromSpecResidueField w₀).op.toLoc).toFunctor.obj
              (ULift.up (Discrete.mk (𝟙 W.left.obj))))) ≅
        (X.toSchPseudofunctor.map jW.op.toLoc).toFunctor.obj
          ((X.toSchPseudofunctor.map (W.left.obj.fromSpecResidueField w₀).op.toLoc).toFunctor.obj
            ((aW.app ⟨op W.left.obj⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 W.left.obj))))) :=
      (Cat.Hom.toNatIso (aW.naturality jW.op.toLoc)).app _ ≪≫
        (X.toSchPseudofunctor.map jW.op.toLoc).toFunctor.mapIso
          ((Cat.Hom.toNatIso (aW.naturality (W.left.obj.fromSpecResidueField w₀).op.toLoc)).app _)
    exact h1_left ≪≫ h2_mid ≪≫ h3_right
  exact ⟨U, hU_isAff, a, Sy, hSy, uy, ha_rep, hpt⟩

end HodgeAtoms.Stack
