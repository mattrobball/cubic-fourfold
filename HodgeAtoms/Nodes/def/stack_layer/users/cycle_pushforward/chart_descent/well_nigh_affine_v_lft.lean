module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.atlas_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.map_with_fixed_target
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.lft_descends_along_flat_lfp_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.is_proper_stack_comp_lft.composition_representable_lft

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- The composite of a well-nigh affine presentation `v : h_V ⟶ W` (representable by algebraic
spaces with finite, flat, locally finitely presented, surjective projections) with a morphism
`g : W ⟶ X` representable by algebraic spaces that are étale on some étale presentation, where `X`
is a stack of finite type over a locally Noetherian scheme `S`, has locally of finite type
underlying morphism of schemes `V ⟶ S`. Étaleness of an étale presentation `h_P ⟶ W` pulls back
along `v` to a finite, flat, locally finitely presented, surjective morphism `V ×_W P ⟶ P`;
`V ×_W P ⟶ X` is locally of finite type, and local finite type descends along the flat, locally
finitely presented, surjective map `V ×_W P ⟶ V` (Stacks Project, Tag 02FV; Conrad, The Keel-Mori
Theorem via Stacks, Theorem 1.1(1)). -/
@[blueprint "well_nigh_affine_v_lft"]
theorem wellNighAffine_v_locallyOfFiniteType {S : Scheme.{u}}
    {X : StackOver S} (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    {W : StackOver S}
    (g : StackOver.Hom W X) (hEt : IsRepresentableWith (HoldsViaSome @Etale) g.left)
    (V : Scheme.{u})
    (v : StackInGroupoids.Hom (schemeStack V) W.X)
    (hv : IsRepresentableWith
      (fun _ _ q => MorphismProperty.map
        (@IsFinite ⊓ @Flat ⊓ @LocallyOfFinitePresentation ⊓ @Surjective) yoneda q) v) :
    LocallyOfFiniteType
      (yoneda.preimage (homOfStrongTrans (X := yoneda.obj V) (Y := yoneda.obj S)
        ((v.vcomp g.left).vcomp X.toBase))) := by
  classical
  -- Upgrade `v` from the mapped finite-flat-lfp-surjective property to locally finite type
  -- on some étale presentation, using the presenting scheme as its own étale chart.
  have hvLFT : IsRepresentableWith (HoldsViaSome @LocallyOfFiniteType) v := by
    refine ⟨hv.1, hv.2.1, ?_⟩
    intro T t
    obtain ⟨R, hR⟩ := hv.2.2 T t
    obtain ⟨Z, e, p, he, -, -, hLfp, -⟩ := exists_scheme_cover_of_yoneda_map hR
    have : LocallyOfFinitePresentation p := hLfp
    refine ⟨R, ⟨Z, e.hom, EtaleAtlas.of_isIso e.hom⟩, ?_⟩
    rw [he]
    simp
    infer_instance
  -- Upgrade `g` from étale to locally finite type on the same étale presentation.
  have hgLFT : IsRepresentableWith (HoldsViaSome @LocallyOfFiniteType) g.left := by
    refine ⟨hEt.1, hEt.2.1, ?_⟩
    intro T t
    obtain ⟨R, π, hπ⟩ := hEt.2.2 T t
    refine ⟨R, π, ?_⟩
    have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
    infer_instance
  have hfLFT : IsRepresentableWith (HoldsViaSome @LocallyOfFiniteType) (v.vcomp g.left) :=
    compositionRepresentableLocallyOfFiniteType v g.left hvLFT hgLFT
  -- The structure morphism of the composite is the morphism in the goal.
  have htarget : X.str (((v.vcomp g.left).app (.mk (op V))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (V ⟶ V)) from ⟨⟨𝟙 V⟩⟩)) =
      yoneda.preimage (homOfStrongTrans (X := yoneda.obj V) (Y := yoneda.obj S)
        ((v.vcomp g.left).vcomp X.toBase)) := by
    apply Functor.map_injective yoneda
    rw [yoneda.map_preimage]
    ext U gg
    let φ := homOfStrongTrans ((v.vcomp g.left).vcomp X.toBase)
    change gg ≫ φ.app (op V) (𝟙 V) = φ.app U gg
    have hnat := NatTrans.naturality_apply φ gg.op (𝟙 V)
    have hid : (yoneda.obj V).map gg.op (𝟙 V) = gg := Category.comp_id gg
    rw [hid] at hnat
    exact hnat.symm
  have key : LocallyOfFiniteType (X.str (((v.vcomp g.left).app (.mk (op V))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (V ⟶ V)) from ⟨⟨𝟙 V⟩⟩))) := by
    have hE : ∀ {T0 : Scheme.{u}} {b : Scheme.{u}ᵒᵖ}
        (M : ((schemeStack T0).toSchPseudofunctor.obj ⟨b⟩)),
        Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T0) b M = pt (yoneda.obj T0) M := by
      intro T0 b M
      rfl
    obtain ⟨hAlg, A, hqcA, hlftA⟩ :=
      (dmFiniteTypeProperStacks_isFiniteTypeStack_iff X).mp hFT
    let fU : V ⟶ S := X.str (((v.vcomp g.left).app (.mk (op V))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (V ⟶ V)) from ⟨⟨𝟙 V⟩⟩))
    let fA : A.U ⟶ S := X.str ((A.map.app (.mk (op A.U))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))
    have hlftA' : LocallyOfFiniteType fA := hlftA
    -- Common étale refinement of `V ×_X A.U`: a scheme `W` mapping smoothly and surjectively
    -- to `V` and locally of finite type to `A.U`, compatibly over `S`.
    have hcover : ∃ (W : Scheme.{u}) (wU : W ⟶ V) (wA : W ⟶ A.U),
        Smooth wU ∧ Surjective wU ∧ LocallyOfFiniteType wA ∧ wU ≫ fU = wA ≫ fA := by
      obtain ⟨R₁, ⟨π₁, hπ₁_smooth⟩⟩ := A.isSmooth.2.2 V (v.vcomp g.left)
      obtain ⟨R₂, ⟨π₂, hπ₂_surj⟩⟩ := A.isSurjective.2.2 V (v.vcomp g.left)
      obtain ⟨e₁₂, he₁₂⟩ := space_representation_iso_over_base R₁ R₂
      let π₂' : EtalePresentation R₁.space :=
        ⟨π₂.U, π₂.a ≫ e₁₂.inv, π₂.isEtaleAtlas.comp_iso e₁₂.symm⟩
      have hπ₂'_base : π₂'.a ≫ R₁.toBase = π₂.a ≫ R₂.toBase := by
        simp [π₂', Category.assoc, ← he₁₂]
      have hπ₂'_surj : Surjective (yoneda.preimage (π₂'.a ≫ R₁.toBase)) := by
        rw [hπ₂'_base]; exact hπ₂_surj
      obtain ⟨R₃, ⟨π₃, hπ₃_lft⟩⟩ := hfLFT.2.2 A.U A.map
      obtain ⟨R₁', hspace, hswap⟩ :=
        atlas_pair_common_smooth_refinement_chart_projection_swapped_representation
          A.map (v.vcomp g.left) R₁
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
          _ = π₃.a ≫ R₃.toBase := by
            rw [← he₁₃]
            simp only [Iso.inv_hom_id_assoc]
            exact Eq.refl _
      have hπ₃'_lft : LocallyOfFiniteType (yoneda.preimage (π₃'.a ≫ R₁.toSource)) := by
        rw [hπ₃'_src]; exact hπ₃_lft
      have hrep₂ := π₂'.isEtaleAtlas.relativelyRepresentable
      let W₁₂ : Scheme.{u} := hrep₂.pullback π₁.a
      let r₁ : W₁₂ ⟶ π₁.U := hrep₂.snd π₁.a
      let r₂ : W₁₂ ⟶ π₂'.U := hrep₂.fst' π₁.a
      have hpb₁₂ : IsPullback (yoneda.map r₂) (yoneda.map r₁) π₂'.a π₁.a :=
        hrep₂.isPullback' π₁.a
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
      have hpb₃ : IsPullback (yoneda.map q₃) (yoneda.map s₁₂) π₃'.a a₁₂ :=
        hrep₃.isPullback' a₁₂
      have hs₁₂_etale : Etale s₁₂ := π₃'.isEtaleAtlas.etale_snd a₁₂
      have hs₁₂_surj : Surjective s₁₂ := π₃'.isEtaleAtlas.surjective_snd a₁₂
      have hq₃_etale : Etale q₃ := by
        have h := (MorphismProperty.relative_isStableUnderBaseChange (P := @Etale)
          (F := yoneda)).of_isPullback hpb₃.flip ha₁₂_atlas.etale
        exact (MorphismProperty.relative_map_iff (P := @Etale) (F := yoneda)).mp h
      let q₁ : W ⟶ π₁.U := s₁₂ ≫ r₁
      let q₂ : W ⟶ π₂'.U := s₁₂ ≫ r₂
      let g₁ : π₁.U ⟶ V := yoneda.preimage (π₁.a ≫ R₁.toBase)
      let g₂ : π₂'.U ⟶ V := yoneda.preimage (π₂'.a ≫ R₁.toBase)
      let h₃ : π₃'.U ⟶ A.U := yoneda.preimage (π₃'.a ≫ R₁.toSource)
      let wU : W ⟶ V := q₁ ≫ g₁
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
      have hwA_lft : LocallyOfFiniteType wA := by
        have hq₃lft : LocallyOfFiniteType q₃ := by
          have : Etale q₃ := hq₃_etale
          infer_instance
        have hh₃ : LocallyOfFiniteType h₃ := hπ₃'_lft
        infer_instance
      have hstr_nat : ∀ {T : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) X.X)
          (vv : W ⟶ T),
          X.str ((t.app (.mk (op W))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (W ⟶ T)) from ⟨⟨vv⟩⟩)) =
          vv ≫ X.str ((t.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) := by
        intro T t vv
        let xT := (t.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)
        let i₁ := (Cat.Hom.toNatIso (t.naturality vv.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)
        let i₂ := (Cat.Hom.toNatIso (X.toBase.naturality vv.op.toLoc)).app xT
        let i₀ : ((schemeStack T).toSchPseudofunctor.map vv.op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩) ≅
            (show ULift.{u + 1} (Discrete (W ⟶ T)) from ⟨⟨vv⟩⟩) :=
          eqToIso (by
            change (⟨⟨vv ≫ 𝟙 T⟩⟩ : ULift.{u + 1} (Discrete (W ⟶ T))) = ⟨⟨vv⟩⟩
            rw [Category.comp_id])
        let iso := i₂.symm ≪≫ (X.toBase.app (.mk (op W))).toFunctor.mapIso (i₁.symm ≪≫
          (t.app (.mk (op W))).toFunctor.mapIso i₀)
        exact (hom_eq (yoneda.obj S) iso.hom).symm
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
      have hcsnd : pt (yoneda.obj V) c.snd = wU := by
        have h := congrArg (fun φ : yoneda.obj W ⟶ yoneda.obj V => φ.app (op W) (𝟙 W)) haW_base
        simpa [SpaceRep.toBase, hE, xW, c] using h
      have hcomm : wU ≫ fU = wA ≫ fA := by
        have h1 : X.str ((A.map.app (.mk (op W))).toFunctor.obj c.fst) =
            X.str (((v.vcomp g.left).app (.mk (op W))).toFunctor.obj c.snd) :=
          hom_eq (yoneda.obj S) ((X.toBase.app (.mk (op W))).toFunctor.map c.iso.hom)
        have hfst_eq : c.fst = (show ULift.{u + 1} (Discrete (W ⟶ A.U)) from ⟨⟨wA⟩⟩) := by
          rcases h : c.fst with ⟨⟨m⟩⟩
          rw [h] at hcfst
          exact congrArg (fun z : W ⟶ A.U => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (W ⟶ A.U)))) hcfst
        have hsnd_eq : c.snd = (show ULift.{u + 1} (Discrete (W ⟶ V)) from ⟨⟨wU⟩⟩) := by
          rcases h : c.snd with ⟨⟨m⟩⟩
          rw [h] at hcsnd
          exact congrArg (fun z : W ⟶ V => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (W ⟶ V)))) hcsnd
        rw [hfst_eq, hsnd_eq] at h1
        calc wU ≫ fU = X.str (((v.vcomp g.left).app (.mk (op W))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (W ⟶ V)) from ⟨⟨wU⟩⟩)) :=
            (hstr_nat (v.vcomp g.left) wU).symm
          _ = X.str ((A.map.app (.mk (op W))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (W ⟶ A.U)) from ⟨⟨wA⟩⟩)) := h1.symm
          _ = wA ≫ fA := hstr_nat A.map wA
      exact ⟨W, wU, wA, hwU_smooth, hwU_surj, hwA_lft, hcomm⟩
    rcases hcover with ⟨W, wU, wA, hwU_smooth, hwU_surj, hwA_lft, hcomm⟩
    have hcomp : LocallyOfFiniteType (wU ≫ fU) := by
      rw [hcomm]
      have : LocallyOfFiniteType wA := hwA_lft
      have : LocallyOfFiniteType fA := hlftA'
      infer_instance
    have : Flat wU := by
      have : Smooth wU := hwU_smooth
      infer_instance
    have : LocallyOfFinitePresentation wU := by
      have : Smooth wU := hwU_smooth
      infer_instance
    have : Surjective wU := hwU_surj
    exact lft_descends_along_flat_lfp_surjective wU fU hcomp
  rw [← htarget]
  exact key

end HodgeAtoms.Stack
