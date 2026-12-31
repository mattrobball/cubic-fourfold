module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.fibre
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.base_change
public import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.chart_direct_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.degree_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_qc_bounded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.chart_slice_inverse
import HodgeAtoms.Nodes.def.stack_layer.stacks_bridge.separated_descent_cover_field_lift
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFreeLocal
import StacksFrontier.CategoryTheory.Sites.Cohomology.TorAmplitude.IntervalDescent
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier
import HodgeAtoms.Nodes.def.stack_layer.of_alg_space.api
import HodgeAtoms.Nodes.def.stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation_public.isRepresentableEtale_of_presheaf
import StacksFrontier.CategoryTheory.Sites.CoversTopRefinement
import HodgeAtoms.Nodes.def.stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.def.stack_layer.representation_source_projection
import HodgeAtoms.Nodes.def.stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.def.stack_layer.space_rep_swap
import HodgeAtoms.Nodes.def.stack_layer.space_rep_swap.api


public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

attribute [local instance 10000] HodgeAtoms.Stack.smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "ℂₛ" => Spec (CommRingCat.of ℂ)
local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])
set_option quotPrecheck false in
local notation "DerEt[" X "]" => DerivedCategory.{1} (ModEt[X])
set_option quotPrecheck false in
local notation "single₀[" X "]" => DerivedCategory.singleFunctor (ModEt[X]) 0

/-- For a proper flat finitely presented representable family of curves over a
Deligne--Mumford stack and a finite locally free fibre-acyclic module `F`, the ordinary
direct image of `F` is finite locally free and the derived direct image of `F[0]` is
concentrated in degree zero. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.stack_pushforward_finite_and_concentrated"]
theorem stackPushforwardFiniteAndConcentrated {C M : StackOver ℂₛ}
    (π : StackOver.Hom C M)
    (hC : IsDeligneMumford C.X) (hM : IsDeligneMumford M.X)
    (hProper : IsProperStack π.left)
    (hFlatFP : IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) π.left)
    (hFibre : ∀ (k : Type) [Field k] [IsAlgClosed k]
      (s : StackInGroupoids.Hom (schemeStack (Spec (.of k))) M.X),
      ∃ (R : SpaceRep π.left s) (D : Scheme.{0}) (d : D ⟶ Spec (.of k))
        (e : R.space ≅ yoneda.obj D),
        e.hom ≫ yoneda.map d = R.toBase ∧ IsProper d ∧ topologicalKrullDim D ≤ 1 ∧
          IsZero ((Scheme.Modules.cohomologyFunctor D 1).obj (SheafOfModules.unit D.ringCatSheaf)))
    (F : ModEt[C.X]) (hF : SheafOfModules.isFiniteLocallyFree (Oet[C.X]) F)
    (hFV : StackFibreAcyclic π hC hM F) :
    SheafOfModules.isFiniteLocallyFree (Oet[M.X])
        ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism π.left hM hC)).obj F) ∧
      ∀ q : ℤ, q ≠ 0 → Limits.IsZero
        ((HomologicalComplexUpToQuasiIso.homologyFunctor (ModEt[M.X]) (ComplexShape.up ℤ) q).obj
          ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π.left hM hC)).obj
            ((single₀[C.X]).obj F))) := by
  classical
  obtain ⟨U, p, hpEt, hpSurj, R0, hR0p, 𝒱, hmodels⟩ :=
    stackEtaleSchemeCover π hC hM hProper hFlatFP hFibre
  choose Z z b hb hproj hflat hlfp hproper using hmodels
  let Idx := Σ i : 𝒱.I₀, (𝒱.X i).affineOpens
  let Vch : Idx → Scheme.{0} := fun idx => idx.2.1.toScheme
  let rCh : ∀ idx : Idx, Vch idx ⟶ U := fun idx => idx.2.1.ι ≫ 𝒱.f idx.1
  have hEt_rCh : ∀ idx : Idx, Etale (rCh idx) := by
    intro idx
    haveI : Etale (𝒱.f idx.1) := Scheme.Cover.map_prop 𝒱 idx.1
    dsimp [rCh]
    infer_instance
  let vCh : ∀ idx : Idx, StackInGroupoids.Hom (schemeStack (Vch idx)) M.X :=
    fun idx => (HodgeAtoms.schemeStackMap (rCh idx)).vcomp p
  have hvCh : ∀ idx : Idx, IsRepresentableWith (HoldsViaSome @Etale) (vCh idx) := by
    intro idx
    have hmap : IsRepresentableWith (HoldsViaSome @Etale) (HodgeAtoms.schemeStackMap (rCh idx)) := by
      haveI : (MorphismProperty.presheaf @Etale).IsStableUnderComposition :=
        MorphismProperty.relative_isStableUnderComposition (P := @Etale) (F := yoneda)
      have hpre : MorphismProperty.presheaf @Etale (yoneda.map (rCh idx)) :=
        MorphismProperty.relative_map (P := @Etale) (F := yoneda) (hEt_rCh idx)
      have hrep := isRepresentableEtale_of_presheaf (Y := Vch idx) (W := AlgSpace.ofScheme.obj U)
        (a := yoneda.map (rCh idx)) hpre
      simpa [HodgeAtoms.schemeStackMap, HodgeAtoms.Stack.ofPresheafHom] using hrep
    exact compositionRepresentableEtale (HodgeAtoms.schemeStackMap (rCh idx)) p hmap hpEt
  let chartObj : Idx → AlgebraicSpaceEtaleObject M.X.toSchPseudofunctor :=
    fun idx => ⟨AlgSpace.ofScheme.obj (Vch idx), vCh idx, hvCh idx⟩
  have hjoint : ∀ (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) M.X) (x : T),
      ∃ (idx : Idx) (R : SpaceRep (vCh idx) t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x := by
    intro T t x
    obtain ⟨Rp, hRpSurj⟩ := hpSurj.2.2 T t
    obtain ⟨πR, hπR⟩ := (HodgeAtoms.Stack.holdsViaSome_iff_exists Rp.toBase).mp hRpSurj
    let gT : πR.U ⟶ T := yoneda.preimage (πR.a ≫ Rp.toBase)
    have hgT_eq : yoneda.map gT = πR.a ≫ Rp.toBase := yoneda.map_preimage _
    have hgT_surj : Surjective gT := hπR
    obtain ⟨uT, huT⟩ := hgT_surj.surj x
    let y0 : Points Rp.space := Points.map πR.a (schemePoint πR.U uT)
    have hy0 : Points.map Rp.toBase y0 = schemePoint T x := by
      calc
        Points.map Rp.toBase y0
            = Points.map (πR.a ≫ Rp.toBase) (schemePoint πR.U uT) := by
                dsimp [y0]
                rw [HodgeAtoms.Stack.pointsMap_comp]
        _ = Points.map (yoneda.map gT) (schemePoint πR.U uT) := by rw [hgT_eq]
        _ = schemePoint T (gT uT) := by rw [HodgeAtoms.Stack.schemePoint_map]
        _ = schemePoint T x := by rw [huT]
    obtain ⟨a, ha⟩ := HodgeAtoms.Stack.Points.exists_rep y0
    have hbase_a : Points.map Rp.toBase (HodgeAtoms.Stack.Points.mk a) = schemePoint T x := by
      rw [ha]
      exact hy0
    let K := a.S
    let v : K ⟶ U := Rp.toSource.app (op K) a.x
    have hneK : Nonempty K := by
      obtain ⟨Kf, hKf, ⟨eKf⟩⟩ := a.isSpecOfField
      letI : Nontrivial Kf := hKf.nontrivial
      letI : IsDomain Kf := hKf.isDomain
      exact ⟨eKf.inv ⟨⊥, Ideal.isPrime_bot⟩⟩
    let ptK : K := Classical.choice hneK
    let tU : U := v ptK
    haveI hJS : Scheme.JointlySurjective Scheme.etalePrecoverage :=
      Stacks.AlgebraicGeometry.Scheme.jointlySurjective_precoverage (@Etale)
    obtain ⟨i, u_i, hu_i⟩ := Scheme.Cover.exists_eq 𝒱 tU
    obtain ⟨L, hL, iL, wL, hfac⟩ := HodgeAtoms.Stack.exists_fieldPoint_lift
      (V := U) (W := 𝒱.X i) (K := K) (a := 𝒱.f i) a.isSpecOfField v u_i ⟨ptK, hu_i⟩
    have hneL : Nonempty L := by
      obtain ⟨Lf, hLf, ⟨eLf⟩⟩ := hL
      letI : Nontrivial Lf := hLf.nontrivial
      letI : IsDomain Lf := hLf.isDomain
      exact ⟨eLf.inv ⟨⊥, Ideal.isPrime_bot⟩⟩
    let ptL : L := Classical.choice hneL
    obtain ⟨Vop, hVop_mem⟩ := Stacks.Divisors.exists_affineOpens_mem (wL ptL)
    let V := Vop.1.toScheme
    let uV : V := ⟨wL ptL, hVop_mem⟩
    let ιV : V ⟶ 𝒱.X i := Vop.1.ι
    obtain ⟨L2, hL2, i2, w2, hfac2⟩ := HodgeAtoms.Stack.exists_fieldPoint_lift
      (V := 𝒱.X i) (W := V) (K := L) (a := ιV) hL wL uV ⟨ptL, rfl⟩
    let g : V ⟶ U := ιV ≫ 𝒱.f i
    let rL : Rp.space.obj (op L) := Rp.space.map iL.op a.x
    let rL2 : Rp.space.obj (op L2) := Rp.space.map i2.op rL
    have htoSource_L2 : Rp.toSource.app (op L2) rL2 = (i2 ≫ iL) ≫ v := by
      have h1 := CategoryTheory.NatTrans.naturality_apply Rp.toSource (f := i2.op) (x := rL)
      have h2 := CategoryTheory.NatTrans.naturality_apply Rp.toSource (f := iL.op) (x := a.x)
      dsimp [rL2, rL, v] at h1 h2 ⊢
      rw [h1, h2, Category.assoc]
    have hcast_swap : ∀ (b : Scheme.{0}ᵒᵖ) (q : Rp.space.obj b),
        (eqToHom (SpaceRep.swap_space Rp)).app b
          ((eqToHom (SpaceRep.swap_space Rp).symm).app b q) = q := by
      intro b q
      let h := SpaceRep.swap_space Rp
      have hcomp : eqToHom h.symm ≫ eqToHom h = 𝟙 Rp.space := by
        rw [CategoryTheory.eqToHom_trans, CategoryTheory.eqToHom_refl]
      have hh := congrArg (fun ψ : Rp.space ⟶ Rp.space => ψ.app b q) hcomp
      rw [NatTrans.comp_app] at hh
      exact hh
    let rL2s : Rp.swap.space.obj (op L2) :=
      (eqToHom (SpaceRep.swap_space Rp).symm).app (op L2) rL2
    have hswapBase : ∀ (b : Scheme.{0}ᵒᵖ) (q : Rp.space.obj b),
        Rp.swap.toBase.app b ((eqToHom (SpaceRep.swap_space Rp).symm).app b q) =
          Rp.toSource.app b q := by
      intro b q
      have h := congrArg
        (fun ψ : Rp.swap.space ⟶ yoneda.obj U =>
          ψ.app b ((eqToHom (SpaceRep.swap_space Rp).symm).app b q))
        (SpaceRep.swap_toBase Rp)
      rw [NatTrans.comp_app] at h
      change Rp.swap.toBase.app b
          ((eqToHom (SpaceRep.swap_space Rp).symm).app b q) =
        Rp.toSource.app b
          ((eqToHom (SpaceRep.swap_space Rp)).app b
            ((eqToHom (SpaceRep.swap_space Rp).symm).app b q)) at h
      rw [hcast_swap b q] at h
      exact h
    have hR_pt : Rp.swap.toBase.app (op L2) rL2s = w2 ≫ g := by
      change Rp.swap.toBase.app (op L2)
        ((eqToHom (SpaceRep.swap_space Rp).symm).app (op L2) rL2) = w2 ≫ g
      rw [hswapBase (op L2) rL2]
      calc
        Rp.toSource.app (op L2) rL2 = (i2 ≫ iL) ≫ v := htoSource_L2
        _ = i2 ≫ (iL ≫ v) := Category.assoc _ _ _
        _ = i2 ≫ (wL ≫ 𝒱.f i) := by rw [← hfac]
        _ = (i2 ≫ wL) ≫ 𝒱.f i := (Category.assoc _ _ _).symm
        _ = (w2 ≫ ιV) ≫ 𝒱.f i := by rw [hfac2]
        _ = w2 ≫ (ιV ≫ 𝒱.f i) := Category.assoc _ _ _
        _ = w2 ≫ g := rfl
    let α : yoneda.obj L2 ⟶ Rp.swap.space := CategoryTheory.yonedaEquiv.symm rL2s
    let β : yoneda.obj L2 ⟶ yoneda.obj V := yoneda.map w2
    have hnat : α ≫ Rp.swap.toBase = β ≫ yoneda.map g := by
      apply CategoryTheory.yonedaEquiv.injective
      calc
        CategoryTheory.yonedaEquiv (α ≫ Rp.swap.toBase)
            = Rp.swap.toBase.app (op L2) (CategoryTheory.yonedaEquiv α) :=
                CategoryTheory.yonedaEquiv_comp _ _
        _ = Rp.swap.toBase.app (op L2) rL2s := by
                rw [show CategoryTheory.yonedaEquiv α = rL2s from Equiv.apply_symm_apply _ _]
        _ = w2 ≫ g := hR_pt
        _ = CategoryTheory.yonedaEquiv (β ≫ yoneda.map g) := by
                rw [CategoryTheory.yonedaEquiv_comp]
                rw [show CategoryTheory.yonedaEquiv β = w2 from
                  CategoryTheory.yonedaEquiv_yoneda_map w2]
                rfl
    let φpb : yoneda.obj L2 ⟶ pullback Rp.swap.toBase (yoneda.map g) :=
      pullback.lift α β hnat
    let xpb : FieldPoint (pullback Rp.swap.toBase (yoneda.map g)) :=
      ⟨L2, hL2, φpb.app (op L2) (𝟙 L2)⟩
    let pbfst : pullback Rp.swap.toBase (yoneda.map g) ⟶ Rp.swap.space :=
      pullback.fst Rp.swap.toBase (yoneda.map g)
    obtain ⟨Rc, e, he, hf, _hnatf⟩ :=
      HodgeAtoms.Stack.spaceRep_comp_schemeStackMap_fst t p Rp.swap g
    let y : Points Rc.space := Points.map e.inv (Points.mk xpb)
    have hswapSource : ∀ (b : Scheme.{0}ᵒᵖ) (q : Rp.space.obj b),
        Rp.swap.toSource.app b ((eqToHom (SpaceRep.swap_space Rp).symm).app b q) =
          Rp.toBase.app b q := by
      intro b q
      have h := congrArg
        (fun ψ : Rp.swap.space ⟶ yoneda.obj T =>
          ψ.app b ((eqToHom (SpaceRep.swap_space Rp).symm).app b q))
        (SpaceRep.swap_toSource Rp)
      rw [NatTrans.comp_app] at h
      change Rp.swap.toSource.app b
          ((eqToHom (SpaceRep.swap_space Rp).symm).app b q) =
        Rp.toBase.app b
          ((eqToHom (SpaceRep.swap_space Rp)).app b
            ((eqToHom (SpaceRep.swap_space Rp).symm).app b q)) at h
      rw [hcast_swap b q] at h
      exact h
    have hElem0 : Rc.toSource.app (op L2) (e.inv.app (op L2) xpb.x) =
        Rp.swap.toSource.app (op L2) (pbfst.app (op L2) xpb.x) := by
      let b : Scheme.{0}ᵒᵖ := op L2
      have hf_elem := hf b xpb.x
      calc
        Rc.toSource.app b (e.inv.app b xpb.x)
            = Pseudofunctor.ofPresheaf.objEquiv b
                (((Rc.equiv b).obj
                  (ULift.up (Discrete.mk (e.inv.app b xpb.x)))).fst) :=
                SpaceRep.toSource_app Rc b (e.inv.app b xpb.x)
        _ = Pseudofunctor.ofPresheaf.objEquiv b
                (((Rp.swap.equiv b).obj
                  (ULift.up (Discrete.mk (pbfst.app b xpb.x)))).fst) := by
                exact congrArg
                  (fun z => Pseudofunctor.ofPresheaf.objEquiv b z) hf_elem
        _ = Rp.swap.toSource.app b (pbfst.app b xpb.x) :=
                (SpaceRep.toSource_app Rp.swap b (pbfst.app b xpb.x)).symm
    have hfst_xpb : pbfst.app (op L2) xpb.x = rL2s := by
      dsimp [xpb, φpb, pbfst]
      change ((pullback.lift α β hnat) ≫ pbfst).app (op L2) (𝟙 L2) = rL2s
      rw [pullback.lift_fst]
      change CategoryTheory.yonedaEquiv α = rL2s
      exact Equiv.apply_symm_apply _ _
    let mapL2 : L2 ⟶ T := Rp.toBase.app (op L2) rL2
    have hElem : Rc.toSource.app (op L2) (e.inv.app (op L2) xpb.x) = mapL2 := by
      rw [hElem0, hfst_xpb]
      change Rp.swap.toSource.app (op L2)
        ((eqToHom (SpaceRep.swap_space Rp).symm).app (op L2) rL2) = mapL2
      rw [hswapSource (op L2) rL2]
    have hRc_toSource : Points.map Rc.toSource y = schemePoint T x := by
      have h1 : Points.map Rc.toSource y =
          Points.mk (F := yoneda.obj T)
            ⟨L2, hL2, Rc.toSource.app (op L2) (e.inv.app (op L2) xpb.x)⟩ := by
        dsimp [y]
        rw [← HodgeAtoms.Stack.pointsMap_comp]
        rw [HodgeAtoms.Stack.Points.map_mk]
        rfl
      rw [h1, hElem]
      have hrL2_eq : rL2 = Rp.space.map (i2 ≫ iL).op a.x := by
        dsimp [rL2, rL]
        rw [Functor.map_comp]
        rfl
      have hnatBase := CategoryTheory.NatTrans.naturality_apply Rp.toBase
        (f := (i2 ≫ iL).op) (x := a.x)
      have hmapL2_eq : mapL2 =
          (yoneda.obj T).map (i2 ≫ iL).op (Rp.toBase.app (op K) a.x) := by
        change Rp.toBase.app (op L2) rL2 = _
        rw [← hnatBase]
        exact congrArg (Rp.toBase.app (op L2)) hrL2_eq
      have hb_eq : Points.mk (F := yoneda.obj T) ⟨L2, hL2, mapL2⟩ =
          Points.mk (F := yoneda.obj T)
            ⟨K, a.isSpecOfField, Rp.toBase.app (op K) a.x⟩ := by
        apply HodgeAtoms.Stack.Points.sound
        refine ⟨L2, hL2, 𝟙 L2, i2 ≫ iL, ?_⟩
        simpa [CategoryTheory.yoneda_obj_map] using hmapL2_eq
      have hbK : Points.mk (F := yoneda.obj T)
          ⟨K, a.isSpecOfField, Rp.toBase.app (op K) a.x⟩ = schemePoint T x := by
        have h := HodgeAtoms.Stack.Points.map_mk Rp.toBase a
        rw [← h]
        exact hbase_a
      exact hb_eq.trans hbK
    have hcastPoints_swap : ∀ {X Y : SchemePresheaf.{0}} (h : X = Y) (p : Points Y),
        Points.map (eqToHom h) (Points.map (eqToHom h.symm) p) = p := by
      intro X Y h p
      cases h
      simp [HodgeAtoms.Stack.pointsMap_id]
    let y' : Points Rc.swap.space :=
      Points.map (eqToHom (SpaceRep.swap_space Rc).symm) y
    have hRvBase : Rc.swap.toBase =
        eqToHom (SpaceRep.swap_space Rc) ≫ Rc.toSource :=
      SpaceRep.swap_toBase Rc
    refine ⟨⟨i, Vop⟩, Rc.swap, y', ?_⟩
    rw [hRvBase, HodgeAtoms.Stack.pointsMap_comp]
    rw [hcastPoints_swap (SpaceRep.swap_space Rc) y]
    exact hRc_toSource
  have hcover : (etaleTopology M.X.toSchPseudofunctor).CoversTop chartObj := by
    simpa [chartObj] using HodgeAtoms.jointEtaleCharts_coversTop hM Vch vCh hvCh hjoint
  let φ := inducedEtaleRingedToposMorphism π.left hM hC
  have hCleft : C.toOver.left = C.X := rfl
  have hMleft : M.toOver.left = M.X := rfl
  let Hq : ℤ → ModEt[M.X] := fun q =>
    (HomologicalComplexUpToQuasiIso.homologyFunctor (ModEt[M.X])
      (ComplexShape.up ℤ) q).obj
      ((unboundedTotalDirectImage φ).obj ((single₀[C.X]).obj F))
  have hData : ∃ Hq2 : ℤ → ModEt[M.X],
      (∀ q : ℤ, Nonempty (Hq q ≅ Hq2 q)) ∧
      (∀ q : ℤ, q ≠ 0 → Limits.IsZero (Hq2 q)) ∧
      (∀ idx : Idx, SheafOfModules.isFiniteLocallyFree
        (ringCatSheaf (structureSheafCommRing (ofAlgSpace (chartObj idx).V).toSchPseudofunctor))
        ((normalChartSliceModules hM (chartObj idx)).obj ((Hq2 0).over (chartObj idx)))) := by
    let iC1 : HasDerivedCategory.{1} (ModEt[C.toOver.left]) :=
      smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
        (ringCatSheaf (RingEt[C.toOver.left]))
    let iM1 : HasDerivedCategory.{1} (ModEt[M.toOver.left]) :=
      smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
        (ringCatSheaf (RingEt[M.toOver.left]))
    let jC2 : HasDerivedCategory.{2} (ModEt[C.toOver.left]) :=
      HasDerivedCategory.standard (C := ModEt[C.toOver.left])
    let jM2 : HasDerivedCategory.{2} (ModEt[M.toOver.left]) :=
      HasDerivedCategory.standard (C := ModEt[M.toOver.left])
    letI catC2 : Category.{2, 2} (@DerivedCategory (ModEt[C.toOver.left]) _ _ jC2) :=
      @instCategoryDerivedCategory _ _ _ jC2
    letI catM2 : Category.{2, 2} (@DerivedCategory (ModEt[M.toOver.left]) _ _ jM2) :=
      @instCategoryDerivedCategory _ _ _ jM2
    let Rφ2 := @unboundedTotalDirectImage _ _ _ _ _ _ _ _ φ jC2 jM2 (_root_.Child1 φ)
    let singleC2 := @DerivedCategory.singleFunctor (ModEt[C.toOver.left]) _ _ jC2 0
    let Hq2 : ℤ → ModEt[M.X] := fun q =>
      (@DerivedCategory.homologyFunctor (ModEt[M.toOver.left]) _ _ jM2 q).obj
        (Rφ2.obj (singleC2.obj F))
    have hBridgeQ : ∀ q : ℤ, Nonempty (Hq q ≅ Hq2 q) := by
      intro q
      let Xsingle : CochainComplex (ModEt[C.toOver.left]) ℤ :=
        (HomologicalComplex.single (ModEt[C.toOver.left]) (ComplexShape.up ℤ) 0).obj F
      obtain ⟨e⟩ := HodgeAtoms.Stack.unboundedTotalDirectImage_homology_Q_obj_iso
        φ iC1 iM1 jC2 jM2 Xsingle q
      exact ⟨e.symm⟩
    have hchart : ∀ idx : Idx,
        (∀ q : ℤ, q ≠ 0 → Limits.IsZero ((Hq2 q).over (chartObj idx))) ∧
        SheafOfModules.isFiniteLocallyFree
          (ringCatSheaf (structureSheafCommRing (ofAlgSpace (chartObj idx).V).toSchPseudofunctor))
          ((normalChartSliceModules hM (chartObj idx)).obj ((Hq2 0).over (chartObj idx))) := by
      intro idx
      have h := chartPushforwardAt π hC hM hFibre hpEt R0 (𝒱.f idx.1)
        (z idx.1) (b idx.1) (hb idx.1) (hproper idx.1) (hflat idx.1) (hlfp idx.1)
        F hF hFV idx.2 (hvCh idx)
      exact h
    have hpos2 : ∀ q : ℤ, q ≠ 0 → Limits.IsZero (Hq2 q) := by
      intro q hq
      exact Stacks.SheafOfModules.isZero_of_coversTop hcover (Hq2 q)
        (fun idx => (hchart idx).1 q hq)
    exact ⟨Hq2, hBridgeQ, hpos2, fun idx => (hchart idx).2⟩
  obtain ⟨Hq2, hBridgeQ, hpos2, hchartFin⟩ := hData
  have hpos1 : ∀ q : ℤ, q ≠ 0 → Limits.IsZero (Hq q) := by
    intro q hq
    obtain ⟨e⟩ := hBridgeQ q
    exact e.isZero_iff.mpr (hpos2 q hq)
  obtain ⟨iDeg0, _hnat⟩ := stackDegreeZeroIsoFamily π hC hM
  let eDeg0 := iDeg0 F hpos1
  let Mmod : ModEt[M.X] := (Sheaf.moduleDirectImage φ).obj F
  let eH0 : (DerivedCategory.homologyFunctor (ModEt[M.X]) 0).obj
      ((DerivedCategory.singleFunctor (ModEt[M.X]) 0).obj Mmod) ≅ Mmod :=
    (DerivedCategory.singleFunctorCompHomologyFunctorIso (ModEt[M.X]) 0).app Mmod
  let eM : Mmod ≅ Hq 0 :=
    eH0.symm ≪≫ (DerivedCategory.homologyFunctor (ModEt[M.X]) 0).mapIso eDeg0
  let eM2 : Mmod ≅ Hq2 0 := eM ≪≫ Classical.choice (hBridgeQ 0)
  have hFinOver : ∀ idx : Idx,
      SheafOfModules.isFiniteLocallyFree
        (ringCatSheaf ((structureSheafCommRing M.X.toSchPseudofunctor).over (chartObj idx)))
        (Mmod.over (chartObj idx)) := by
    intro idx
    let Vobj := chartObj idx
    let Xover2 := (Hq2 0).over Vobj
    let Fnorm := normalChartSliceModules hM Vobj
    haveI : Fnorm.IsEquivalence := normalChartSliceModules_isEquivalence_general hM Vobj
    have hFinChart2 : SheafOfModules.isFiniteLocallyFree
        (ringCatSheaf (structureSheafCommRing (ofAlgSpace Vobj.V).toSchPseudofunctor))
        (Fnorm.obj Xover2) := hchartFin idx
    have hInv : SheafOfModules.isFiniteLocallyFree
        (ringCatSheaf ((structureSheafCommRing M.X.toSchPseudofunctor).over Vobj))
        (Fnorm.asEquivalence.inverse.obj (Fnorm.obj Xover2)) :=
      normalChartSliceModules_inverse_isFiniteLocallyFree_early hM Vobj
        (Fnorm.obj Xover2) hFinChart2
    have eUnit : Xover2 ≅ Fnorm.asEquivalence.inverse.obj (Fnorm.obj Xover2) :=
      Fnorm.asEquivalence.unitIso.app Xover2
    have hFinX : SheafOfModules.isFiniteLocallyFree
        (ringCatSheaf ((structureSheafCommRing M.X.toSchPseudofunctor).over Vobj))
        Xover2 :=
      ObjectProperty.prop_of_iso
        (P := SheafOfModules.isFiniteLocallyFree
          (ringCatSheaf ((structureSheafCommRing M.X.toSchPseudofunctor).over Vobj)))
        eUnit.symm hInv
    have eMo : Xover2 ≅ Mmod.over Vobj :=
      (SheafOfModules.overFunctor (Oet[M.X]) Vobj).mapIso eM2 |>.symm
    exact ObjectProperty.prop_of_iso
      (P := SheafOfModules.isFiniteLocallyFree
        (ringCatSheaf ((structureSheafCommRing M.X.toSchPseudofunctor).over (chartObj idx))))
      eMo hFinX
  let chartObjL : ULift.{1, 0} Idx → AlgebraicSpaceEtaleObject M.X.toSchPseudofunctor :=
    fun j => chartObj j.down
  have hcoverL : (etaleTopology M.X.toSchPseudofunctor).CoversTop chartObjL :=
    Stacks.CategoryTheory.GrothendieckTopology.CoversTop.of_exists_hom
      (J := etaleTopology M.X.toSchPseudofunctor) (Y := chartObj) (Y' := chartObjL)
      hcover (fun idx => ⟨ULift.up idx, ⟨𝟙 (chartObj idx)⟩⟩)
  have hFinLoc : Mmod.IsLocallyFree := by
    haveI hlocAll : ∀ j : ULift.{1, 0} Idx,
        (Mmod.over (chartObjL j)).IsLocallyFree := by
      intro j
      exact (hFinOver j.down).1
    exact SheafOfModules.IsLocallyFree.of_coversTop (M := Mmod) chartObjL hcoverL
  have hFinPres : Mmod.IsFinitePresentation := by
    haveI hpresAll : ∀ j : ULift.{1, 0} Idx,
        (Mmod.over (chartObjL j)).IsFinitePresentation := by
      intro j
      exact (hFinOver j.down).2
    exact SheafOfModules.IsFinitePresentation.of_coversTop Mmod chartObjL hcoverL
  have hFin : SheafOfModules.isFiniteLocallyFree (Oet[M.X]) Mmod :=
    ⟨hFinLoc, hFinPres⟩
  exact ⟨hFin, hpos1⟩

end HodgeAtoms.Stack
