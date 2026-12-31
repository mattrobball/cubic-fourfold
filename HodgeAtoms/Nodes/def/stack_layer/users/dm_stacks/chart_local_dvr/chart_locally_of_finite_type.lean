module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.atlas_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.etale_presentation_independence.etale_source_locality.locally_of_finite_presentation.ring_source_descent_finite_presentation.faithfully_flat_finite_presentation_approximation
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

/-!
# An étale chart of a finite-type stack is locally of finite type over the base
-/

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry Limits TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans TensorProduct

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- Let `S` be a stack of finite type over a scheme `B`, and `p : h_U ⟶ S` a representable étale
morphism from a scheme. Then the structure morphism `U ⟶ B` is locally of finite type. -/
@[blueprint "def.stack_layer.users.dm_stacks.chart_local_dvr.chart_locally_of_finite_type"]
theorem chart_locallyOfFiniteType {B : Scheme.{u}} (S : StackOver B)
    (hS : dmFiniteTypeProperStacks.IsFiniteTypeStack S) (U : Scheme.{u})
    (p : StackInGroupoids.Hom (schemeStack U) S.X)
    (hpe : IsRepresentableWith (HoldsViaSome @Etale) p) :
    LocallyOfFiniteType (S.str ((p.app (.mk (op U))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))) := by
  classical
  have hE : ∀ {S : Scheme.{u}} {b : Scheme.{u}ᵒᵖ}
      (M : ((schemeStack S).toSchPseudofunctor.obj ⟨b⟩)),
      Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S) b M = pt (yoneda.obj S) M := by
    intro S b M
    rfl
  rcases hS with ⟨hAlg, A, hqcA, hlftA⟩
  let fU : U ⟶ B := S.str ((p.app (.mk (op U))).toFunctor.obj
    (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))
  let fA : A.U ⟶ B := S.str ((A.map.app (.mk (op A.U))).toFunctor.obj
    (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))
  -- Step 1: obtain a scheme W with maps wU : W ⟶ U and wA : W ⟶ A.U such that
  -- wU is smooth and surjective, wA is étale, and wU ≫ fU = wA ≫ fA.
  have hcover : ∃ (W : Scheme.{u}) (wU : W ⟶ U) (wA : W ⟶ A.U),
      Smooth wU ∧ Surjective wU ∧ Etale wA ∧ wU ≫ fU = wA ≫ fA := by
    obtain ⟨R₁, ⟨π₁, hπ₁_smooth⟩⟩ := A.isSmooth.2.2 U p
    obtain ⟨R₂, ⟨π₂, hπ₂_surj⟩⟩ := A.isSurjective.2.2 U p
    obtain ⟨e₁₂, he₁₂⟩ := space_representation_iso_over_base R₁ R₂
    let π₂' : EtalePresentation R₁.space :=
      ⟨π₂.U, π₂.a ≫ e₁₂.inv, π₂.isEtaleAtlas.comp_iso e₁₂.symm⟩
    have hπ₂'_base : π₂'.a ≫ R₁.toBase = π₂.a ≫ R₂.toBase := by
      simp [π₂', Category.assoc, ← he₁₂]
    have hπ₂'_surj : Surjective (yoneda.preimage (π₂'.a ≫ R₁.toBase)) := by
      rw [hπ₂'_base]; exact hπ₂_surj
    obtain ⟨R₃, ⟨π₃, hπ₃_etale⟩⟩ := hpe.2.2 A.U A.map
    obtain ⟨R₁', hspace, hswap⟩ :=
      atlas_pair_common_smooth_refinement_chart_projection_swapped_representation A.map p R₁
    obtain ⟨e₁₃, he₁₃⟩ := space_representation_iso_over_base R₁' R₃
    have hsrc : (eqToIso hspace).hom ≫ R₁.toSource = R₁'.toBase := by
      cases R₁' with
      | mk sp isAlg eqv isEqv nat =>
        dsimp at hspace hswap
        subst hspace
        ext b x
        simpa [SpaceRep.toSource, SpaceRep.toBase, hE] using hswap b x
    let e31 : R₃.space ≅ R₁.space := e₁₃.symm ≪≫ eqToIso hspace
    let π₃' : EtalePresentation R₁.space :=
      ⟨π₃.U, π₃.a ≫ e31.hom, π₃.isEtaleAtlas.comp_iso e31⟩
    have hπ₃'_src : π₃'.a ≫ R₁.toSource = π₃.a ≫ R₃.toBase := by
      calc π₃'.a ≫ R₁.toSource
          = π₃.a ≫ e₁₃.inv ≫ ((eqToIso hspace).hom ≫ R₁.toSource) := by
            simp [π₃', e31, Category.assoc]
        _ = π₃.a ≫ e₁₃.inv ≫ R₁'.toBase := by rw [hsrc]
        _ = π₃.a ≫ R₃.toBase := by rw [← he₁₃]; simp
    have hπ₃'_etale : Etale (yoneda.preimage (π₃'.a ≫ R₁.toSource)) := by
      rw [hπ₃'_src]; exact hπ₃_etale
    -- Common étale refinement W of π₁, π₂', π₃' over R₁.space
    have hrep₂ := π₂'.isEtaleAtlas.relativelyRepresentable
    let W₁₂ : Scheme.{u} := hrep₂.pullback π₁.a
    let r₁ : W₁₂ ⟶ π₁.U := hrep₂.snd π₁.a
    let r₂ : W₁₂ ⟶ π₂'.U := hrep₂.fst' π₁.a
    have hpb₁₂ : IsPullback (yoneda.map r₂) (yoneda.map r₁) π₂'.a π₁.a := hrep₂.isPullback' π₁.a
    have hr₁_etale : Etale r₁ := π₂'.isEtaleAtlas.etale_snd π₁.a
    have hr₁_surj : Surjective r₁ := π₂'.isEtaleAtlas.surjective_snd π₁.a
    have hr₂_surj : Surjective r₂ := by
      have h := (MorphismProperty.relative_isStableUnderBaseChange (P := @Surjective)
        (F := yoneda)).of_isPullback hpb₁₂.flip π₁.isEtaleAtlas.surjective
      exact (MorphismProperty.relative_map_iff (P := @Surjective) (F := yoneda)).mp h
    let a₁₂ : yoneda.obj W₁₂ ⟶ R₁.space := yoneda.map r₁ ≫ π₁.a
    have ha₁₂_atlas : EtaleAtlas a₁₂ := π₁.isEtaleAtlas.yoneda_map_comp r₁
    have hrep₃ := π₃'.isEtaleAtlas.relativelyRepresentable
    let W : Scheme.{u} := hrep₃.pullback a₁₂
    let s₁₂ : W ⟶ W₁₂ := hrep₃.snd a₁₂
    let q₃ : W ⟶ π₃'.U := hrep₃.fst' a₁₂
    have hpb₃ : IsPullback (yoneda.map q₃) (yoneda.map s₁₂) π₃'.a a₁₂ := hrep₃.isPullback' a₁₂
    have hs₁₂_etale : Etale s₁₂ := π₃'.isEtaleAtlas.etale_snd a₁₂
    have hs₁₂_surj : Surjective s₁₂ := π₃'.isEtaleAtlas.surjective_snd a₁₂
    have hq₃_etale : Etale q₃ := by
      have h := (MorphismProperty.relative_isStableUnderBaseChange (P := @Etale)
        (F := yoneda)).of_isPullback hpb₃.flip ha₁₂_atlas.etale
      exact (MorphismProperty.relative_map_iff (P := @Etale) (F := yoneda)).mp h
    let q₁ : W ⟶ π₁.U := s₁₂ ≫ r₁
    let q₂ : W ⟶ π₂'.U := s₁₂ ≫ r₂
    let g₁ : π₁.U ⟶ U := yoneda.preimage (π₁.a ≫ R₁.toBase)
    let g₂ : π₂'.U ⟶ U := yoneda.preimage (π₂'.a ≫ R₁.toBase)
    let h₃ : π₃'.U ⟶ A.U := yoneda.preimage (π₃'.a ≫ R₁.toSource)
    let wU : W ⟶ U := q₁ ≫ g₁
    let wA : W ⟶ A.U := q₃ ≫ h₃
    have hq₁_etale : Etale q₁ := inferInstance
    have hq₂_surj : Surjective q₂ := inferInstance
    have hwU_smooth : Smooth wU := inferInstance
    have hwU_eq : wU = q₂ ≫ g₂ := by
      apply yoneda.map_injective
      calc yoneda.map wU
          = yoneda.map s₁₂ ≫ yoneda.map r₁ ≫ (π₁.a ≫ R₁.toBase) := by
            simp [wU, q₁, g₁, Category.assoc]
        _ = yoneda.map s₁₂ ≫ (yoneda.map r₁ ≫ π₁.a) ≫ R₁.toBase := by
            simp [Category.assoc]
        _ = yoneda.map s₁₂ ≫ (yoneda.map r₂ ≫ π₂'.a) ≫ R₁.toBase := by
            rw [hpb₁₂.w]
        _ = yoneda.map (q₂ ≫ g₂) := by
            simp [q₂, g₂, Category.assoc]
    have hwU_surj : Surjective wU := by
      rw [hwU_eq]; infer_instance
    have hwA_etale : Etale wA := inferInstance
    -- Naturality of S.str along scheme morphisms
    have hstr_nat : ∀ {T : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) S.X)
        (v : W ⟶ T),
        S.str ((t.app (.mk (op W))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (W ⟶ T)) from ⟨⟨v⟩⟩)) =
        v ≫ S.str ((t.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) := by
      intro T t v
      let xT := (t.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)
      let i₁ := (Cat.Hom.toNatIso (t.naturality v.op.toLoc)).app
        (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)
      let i₂ := (Cat.Hom.toNatIso (S.toBase.naturality v.op.toLoc)).app xT
      let i₀ : ((schemeStack T).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩) ≅
          (show ULift.{u + 1} (Discrete (W ⟶ T)) from ⟨⟨v⟩⟩) :=
        eqToIso (by
          change (⟨⟨v ≫ 𝟙 T⟩⟩ : ULift.{u + 1} (Discrete (W ⟶ T))) = ⟨⟨v⟩⟩
          rw [Category.comp_id])
      let iso := i₂.symm ≪≫ (S.toBase.app (.mk (op W))).toFunctor.mapIso (i₁.symm ≪≫
        (t.app (.mk (op W))).toFunctor.mapIso i₀)
      exact (hom_eq (yoneda.obj B) iso.hom).symm
    -- Compatibility wU ≫ fU = wA ≫ fA via R₁
    let aW : yoneda.obj W ⟶ R₁.space := yoneda.map s₁₂ ≫ a₁₂
    have haW_base : aW ≫ R₁.toBase = yoneda.map wU := by
      simp [aW, a₁₂, wU, q₁, g₁, Category.assoc]
    have haW_src : aW ≫ R₁.toSource = yoneda.map wA := by
      calc aW ≫ R₁.toSource
          = (yoneda.map s₁₂ ≫ a₁₂) ≫ R₁.toSource := rfl
        _ = (yoneda.map q₃ ≫ π₃'.a) ≫ R₁.toSource := by rw [hpb₃.w]
        _ = yoneda.map wA := by simp [wA, h₃, Category.assoc]
    let xW : R₁.space.obj (op W) := aW.app (op W) (𝟙 W)
    let c := (R₁.equiv (op W)).obj (show ULift.{u + 1} (Discrete (R₁.space.obj (op W))) from ⟨⟨xW⟩⟩)
    have hcfst : pt (yoneda.obj A.U) c.fst = wA := by
      have h := congrArg (fun φ : yoneda.obj W ⟶ yoneda.obj A.U => φ.app (op W) (𝟙 W)) haW_src
      exact h
    have hcsnd : pt (yoneda.obj U) c.snd = wU := by
      have h := congrArg (fun φ : yoneda.obj W ⟶ yoneda.obj U => φ.app (op W) (𝟙 W)) haW_base
      simpa [SpaceRep.toBase, hE, xW, c] using h
    have hcomm : wU ≫ fU = wA ≫ fA := by
      have h1 : S.str ((A.map.app (.mk (op W))).toFunctor.obj c.fst) =
          S.str ((p.app (.mk (op W))).toFunctor.obj c.snd) :=
        hom_eq (yoneda.obj B) ((S.toBase.app (.mk (op W))).toFunctor.map c.iso.hom)
      have hfst_eq : c.fst = (show ULift.{u + 1} (Discrete (W ⟶ A.U)) from ⟨⟨wA⟩⟩) := by
        rcases h : c.fst with ⟨⟨m⟩⟩
        rw [h] at hcfst
        exact congrArg (fun z : W ⟶ A.U => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (W ⟶ A.U)))) hcfst
      have hsnd_eq : c.snd = (show ULift.{u + 1} (Discrete (W ⟶ U)) from ⟨⟨wU⟩⟩) := by
        rcases h : c.snd with ⟨⟨m⟩⟩
        rw [h] at hcsnd
        exact congrArg (fun z : W ⟶ U => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (W ⟶ U)))) hcsnd
      rw [hfst_eq, hsnd_eq, hstr_nat A.map wA, hstr_nat p wU] at h1
      exact h1.symm
    exact ⟨W, wU, wA, hwU_smooth, hwU_surj, hwA_etale, hcomm⟩
  rcases hcover with ⟨W, wU, wA, hwU_smooth, hwU_surj, hwA_etale, hcomm⟩
  -- Step 2: wU ≫ fU = wA ≫ fA is locally of finite type.
  have hcomp : LocallyOfFiniteType (wU ≫ fU) := by
    rw [hcomm]
    infer_instance
  -- Step 3: LocallyOfFiniteType descends along the smooth surjection wU : W ⟶ U.
  have flatGeneralizing : ∀ {X Y : Scheme.{u}} (g : X ⟶ Y) [Flat g], GeneralizingMap g := by
    intro X Y g _
    have hRingHomGeneralizing :=
      HasRingHomProperty.of_isZariskiLocalAtSource_of_isZariskiLocalAtTarget
        (topologically GeneralizingMap)
    change topologically GeneralizingMap g
    rw [HasRingHomProperty.iff_appLE (P := topologically GeneralizingMap)]
    intro U' V' h
    algebraize [(g.appLE U' V' h).hom]
    apply Algebra.HasGoingDown.iff_generalizingMap_primeSpectrumComap.mp
    convert! Algebra.HasGoingDown.of_flat
    exact HasRingHomProperty.appLE @Flat g ‹_› U' V' h
  have openMapAffine : ∀ {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
      (g : X ⟶ Y) [Flat g] [LocallyOfFinitePresentation g], IsOpenMap g := by
    intro X Y _ _ g _ _
    let g' := X.isoSpec.inv ≫ g ≫ Y.isoSpec.hom
    have hFlat' : Flat g' := by infer_instance
    have hLFP' : LocallyOfFinitePresentation g' := by infer_instance
    have hOpen' : IsOpenMap g' := by
      obtain ⟨φ, hφ⟩ := Spec.map_surjective g'
      have hFlatSpec : Flat (Spec.map φ) := by rw [hφ]; exact hFlat'
      have hLFPspec : LocallyOfFinitePresentation (Spec.map φ) := by rw [hφ]; exact hLFP'
      algebraize [φ.hom]
      rw [← hφ]
      convert! PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation
      · rw [Algebra.HasGoingDown.iff_generalizingMap_primeSpectrumComap]
        exact flatGeneralizing (Spec.map φ)
      · apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mp hLFPspec
    have hIsoX : IsOpenMap X.isoSpec.hom := X.isoSpec.hom.homeomorph.isOpenMap
    have hIsoY : IsOpenMap Y.isoSpec.inv := Y.isoSpec.inv.homeomorph.isOpenMap
    have hOpenComp : IsOpenMap (X.isoSpec.hom ≫ g') :=
      IsOpenMap.comp (f := X.isoSpec.hom) (g := g') hOpen' hIsoX
    have hOpenFull : IsOpenMap (X.isoSpec.hom ≫ g' ≫ Y.isoSpec.inv) :=
      IsOpenMap.comp (f := X.isoSpec.hom ≫ g') (g := Y.isoSpec.inv) hIsoY hOpenComp
    have hEq : X.isoSpec.hom ≫ g' ≫ Y.isoSpec.inv = g := by simp [g']
    rwa [hEq] at hOpenFull
  have affineDescent : ∀ {X Y Z : Scheme.{u}} [IsAffine X] [IsAffine Y] [IsAffine Z]
      (e : X ⟶ Y) (f : Y ⟶ Z) [Flat e] [LocallyOfFinitePresentation e] [Surjective e]
      [LocallyOfFiniteType (e ≫ f)], LocallyOfFiniteType f := by
    intro X Y Z _ _ _ e f _ _ _ _
    rw [HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)]
    let R := Γ(Z, ⊤)
    let S' := Γ(Y, ⊤)
    let T := Γ(X, ⊤)
    let φ : R ⟶ S' := f.appTop
    let ψ : S' ⟶ T := e.appTop
    have hfp : ψ.hom.FinitePresentation :=
      HasRingHomProperty.appTop (P := @LocallyOfFinitePresentation) (f := e) inferInstance
    have hft_comp : (φ ≫ ψ).hom.FiniteType := by
      have h : (e ≫ f).appTop = φ ≫ ψ := by simp [φ, ψ, Scheme.Hom.appTop]
      rw [← h]
      exact HasRingHomProperty.appTop (P := @LocallyOfFiniteType) (f := e ≫ f) inferInstance
    have hff : ψ.hom.FaithfullyFlat :=
      (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine (f := e)).mp
        ⟨inferInstance, inferInstance⟩
    obtain ⟨A₀, B₀, f₀, i, j, k, hfi, hjk, hf₀_fp, hj_ff, _, eAlg, _⟩ :=
      faithfully_flat_finite_presentation_approximation R S' T φ ψ hff hfp
    have hk_ft : k.hom.FiniteType := by
      have hcomp_eq : (f₀ ≫ j) ≫ k = φ ≫ ψ := by
        rw [Category.assoc, hjk, ← Category.assoc, hfi]
      rw [← hcomp_eq] at hft_comp
      exact RingHom.FiniteType.of_comp_finiteType hft_comp
    let : Algebra A₀ B₀ := j.hom.toAlgebra
    let : Algebra A₀ S' := i.hom.toAlgebra
    let : Algebra B₀ T := k.hom.toAlgebra
    have hBT : Algebra.FiniteType B₀ T := by
      rwa [← RingHom.finiteType_algebraMap]
    have hBtensor : Algebra.FiniteType B₀ (B₀ ⊗[A₀] S') :=
      Algebra.FiniteType.equiv hBT eAlg.symm
    have hff_alg : Module.FaithfullyFlat A₀ B₀ :=
      (RingHom.faithfullyFlat_algebraMap_iff (R := A₀) (S := B₀)).mp hj_ff
    have hAS : Algebra.FiniteType A₀ S' :=
      Algebra.FiniteType.of_finiteType_tensorProduct_of_faithfullyFlat B₀
    have hi_ft : i.hom.FiniteType :=
      (RingHom.finiteType_algebraMap (A := A₀) (B := S')).mpr hAS
    have hf₀_ft : f₀.hom.FiniteType := by
      let : Algebra R A₀ := f₀.hom.toAlgebra
      have : Algebra.FinitePresentation R A₀ := hf₀_fp
      exact (RingHom.finiteType_algebraMap (A := R) (B := A₀)).mpr inferInstance
    have hφ_ft : φ.hom.FiniteType := by
      rw [← hfi]
      exact hi_ft.comp hf₀_ft
    exact hφ_ft
  have : IsZariskiLocalAtSource @Flat :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Flat)
  have : IsZariskiLocalAtSource @LocallyOfFinitePresentation :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFinitePresentation)
  have : IsZariskiLocalAtSource @LocallyOfFiniteType :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFiniteType)
  have : IsZariskiLocalAtTarget @LocallyOfFiniteType :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (P := @LocallyOfFiniteType)
  have affineTargetSource : ∀ {X Y Z : Scheme.{u}} [IsAffine Y] [IsAffine Z]
      (e : X ⟶ Y) (f : Y ⟶ Z) [Flat e] [LocallyOfFinitePresentation e] [Surjective e]
      [LocallyOfFiniteType (e ≫ f)], LocallyOfFiniteType f := by
    intro X Y Z _ _ e f _ _ hs hp
    let 𝒰 := X.affineCover
    let g (i : 𝒰.I₀) : 𝒰.X i ⟶ Y := 𝒰.f i ≫ e
    have hopen (i : 𝒰.I₀) : IsOpen (Set.range (g i)) := by
      have : Flat (g i) := by dsimp [g]; infer_instance
      have : LocallyOfFinitePresentation (g i) := by dsimp [g]; infer_instance
      exact (openMapAffine (g i)).isOpen_range
    have hcover' : Set.univ ⊆ ⋃ i, Set.range (g i) := by
      intro x _
      obtain ⟨w, hw⟩ := hs.surj x
      obtain ⟨i, y, hy⟩ := 𝒰.exists_eq w
      refine Set.mem_iUnion.mpr ⟨i, ⟨y, ?_⟩⟩
      change e (𝒰.f i y) = x
      rw [hy, hw]
    obtain ⟨t, ht⟩ :=
      isCompact_univ.elim_finite_subcover (fun i : 𝒰.I₀ => Set.range (g i)) hopen hcover'
    let J := {i : 𝒰.I₀ // i ∈ t}
    have hFiniteJ : Finite J := inferInstance
    let a : (∐ fun i : J => 𝒰.X i.1) ⟶ Y :=
      Limits.Sigma.desc fun i : J => g i.1
    have hAffineA : IsAffine (∐ fun i : J => 𝒰.X i.1) := inferInstance
    have hrange : ⋃ i : J, Set.range (g i.1) = Set.univ := by
      apply Set.eq_univ_iff_forall.mpr
      intro x
      have hx := ht (Set.mem_univ x)
      simp only [Set.mem_iUnion] at hx
      rcases hx with ⟨i, hi, y, hy⟩
      exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, ⟨y, hy⟩⟩
    have haS : Surjective a := Surjective.sigmaDesc_of_union_range_eq_univ hrange
    have haFlat : Flat a := by
      apply IsZariskiLocalAtSource.sigmaDesc
      intro i
      dsimp [g]; infer_instance
    have haLFP : LocallyOfFinitePresentation a := by
      apply IsZariskiLocalAtSource.sigmaDesc
      intro i
      dsimp [g]; infer_instance
    have haLFT : LocallyOfFiniteType (a ≫ f) := by
      have hSigma : LocallyOfFiniteType (Limits.Sigma.desc fun i : J => g i.1 ≫ f) := by
        apply IsZariskiLocalAtSource.sigmaDesc
        intro i
        exact IsZariskiLocalAtSource.comp hp (𝒰.f i.1)
      have hEq : a ≫ f = Limits.Sigma.desc (fun i : J => g i.1 ≫ f) := by
        apply CategoryTheory.Limits.Sigma.hom_ext
        intro i
        simp [a, g, Category.assoc]
      rwa [hEq]
    exact affineDescent a f
  -- General reduction to affine source and target
  change LocallyOfFiniteType fU
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @LocallyOfFiniteType)
    (fun i : B.affineOpens => i.1) (iSup_affineOpens_eq_top B)]
  intro v
  let f₁ := fU ∣_ v.1
  let e₁ := wU ∣_ (fU ⁻¹ᵁ v.1)
  have he₁_flat : Flat e₁ := by dsimp [e₁]; infer_instance
  have he₁_lfp : LocallyOfFinitePresentation e₁ := by dsimp [e₁]; infer_instance
  have hs₁ : Surjective e₁ := IsZariskiLocalAtTarget.restrict hwU_surj (fU ⁻¹ᵁ v.1)
  have hp₁ : LocallyOfFiniteType (e₁ ≫ f₁) := by
    have hcomp' : (wU ≫ fU) ∣_ v.1 = e₁ ≫ f₁ := by
      dsimp [e₁, f₁]
      rw [morphismRestrict_comp]
    rw [← hcomp']
    exact IsZariskiLocalAtTarget.restrict hcomp v.1
  let X := (fU ⁻¹ᵁ v.1).toScheme
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyOfFiniteType) X.affineCover]
  intro i
  let j := X.affineCover.f i
  let U₂ := j.opensRange
  let e₂ := e₁ ∣_ U₂
  let f₂ := U₂.ι ≫ f₁
  have he₂_flat : Flat e₂ := by dsimp [e₂]; infer_instance
  have he₂_lfp : LocallyOfFinitePresentation e₂ := by dsimp [e₂]; infer_instance
  have hs₂ : Surjective e₂ := IsZariskiLocalAtTarget.restrict hs₁ U₂
  have hAff₂ : IsAffine U₂.toScheme := isAffineOpen_opensRange j
  have hp₂ : LocallyOfFiniteType (e₂ ≫ f₂) := by
    have hcomp' : e₂ ≫ f₂ = (e₁ ⁻¹ᵁ U₂).ι ≫ e₁ ≫ f₁ := by
      calc e₂ ≫ f₂ = (e₁ ∣_ U₂ ≫ U₂.ι) ≫ f₁ := by simp [e₂, f₂, Category.assoc]
        _ = ((e₁ ⁻¹ᵁ U₂).ι ≫ e₁) ≫ f₁ := by rw [morphismRestrict_ι]
        _ = (e₁ ⁻¹ᵁ U₂).ι ≫ e₁ ≫ f₁ := by simp [Category.assoc]
    rw [hcomp']
    simpa [Category.assoc] using (IsZariskiLocalAtSource.comp hp₁ (e₁ ⁻¹ᵁ U₂).ι)
  have hP₂ : LocallyOfFiniteType f₂ := affineTargetSource e₂ f₂
  have hrange : Set.range j = Set.range U₂.ι := by
    rw [Scheme.Opens.range_ι]
    rfl
  let k := IsOpenImmersion.isoOfRangeEq j U₂.ι hrange
  have hj : j = k.hom ≫ U₂.ι := by simp [k]
  change LocallyOfFiniteType (j ≫ f₁)
  rw [hj]
  simpa [f₂, Category.assoc] using IsZariskiLocalAtSource.comp hP₂ k.hom

end HodgeAtoms.Stack.IntegralSubstack
