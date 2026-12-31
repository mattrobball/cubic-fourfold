module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».c.square_zero_thickening
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
import HodgeAtoms.Nodes.«def».c.square_zero_thickening.api
import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import TauCeti.AlgebraicGeometry.AlgebraicSpace.AtlasRelation
import TauCeti.CategoryTheory.EquivalenceRelation
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.def.stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.strongTrans_eq_of_modification_ofAlgSpace
import HodgeAtoms.Nodes.def.stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.def.stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.algebraic_space_etale_nilpotent_thickening_lift
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.chart_descent.etale_equiv_rel_quotient.stacks_02WW_general
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.chart_descent.etale_equiv_rel_coequalizer
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_private.helpers_0
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_of_comp
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.iso_isEtaleSpaceHom
import HodgeAtoms.Nodes.def.stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.section_pair_local_cover_lifting.etale_comp_atlas
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.finite_product_locally_finite_type
import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.chart_etale_object_data
import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.child1_2
import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.inverse_image_exact.common_predecessor
import HodgeAtoms.Nodes.def.stack_layer.users.prestable_curves.atlas_common_refinement.etale_atlas_base_change
import HodgeAtoms.Nodes.def.stack_layer.etale_atlas_hom_ext
import Mathlib.AlgebraicGeometry.PullbackCarrier
import HodgeAtoms.Nodes.Concepts.EtaleNilpotentThickeningMapLift
import HodgeAtoms.Nodes.Concepts.EtaleNilpotentThickeningObjectLift

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

local notation "Charts" => (fun X : AlgSpace =>
  InducedCategory (AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor (ofAlgSpace X)))
    (SchemeChartEtaleObjectData.object (X := StackInGroupoids.toSchPseudofunctor (ofAlgSpace X))))

/-- The structure map of an étale chart is an étale morphism of algebraic spaces. -/
theorem thickeningEtaleSpaceHom_v {Y : AlgSpace.{u}}
    (U : AlgebraicSpaceEtaleObject (ofAlgSpace Y).toSchPseudofunctor) :
    IsEtaleSpaceHom (⟨homOfStrongTrans U.v⟩ : U.V ⟶ Y) := by
  rw [isEtaleSpaceHom_iff]
  have hU : ofPresheafHom (homOfStrongTrans U.v) = U.v := by
    letI (B : Type u) : Category (ULift.{u + 1} (Discrete B)) :=
      CategoryTheory.uliftCategory (Discrete B)
    exact HodgeAtoms.Stack.strongTrans_eq_of_modification_ofAlgSpace
      ⟨(HodgeAtoms.Stack.mapNatTransHomOfStrongTransIso U.v).hom.as⟩
  exact hU ▸ U.isEtale

/-- The nilpotent-closed-immersion presheaf property of a square-zero thickening. -/
theorem thickeningEtaleNilpotentPresheaf {X X' : AlgSpace.{u}} (j : X ⟶ X')
    (hj : MorphismProperty.presheaf
      (@HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening) j.hom) :
    MorphismProperty.presheaf
      (fun _ _ i => AlgebraicGeometry.IsClosedImmersion i ∧
        IsNilpotent (Scheme.Hom.ker i)) j.hom := by
  have hle :
      (@HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening) ≤
        (fun _ _ i => AlgebraicGeometry.IsClosedImmersion i ∧
          IsNilpotent (Scheme.Hom.ker i)) := by
    intro A B i hi
    have hi' :=
      (HodgeAtoms.Nodes.«def».c.square_zero_thickening.isSquareZeroThickening_iff i).1 hi
    exact ⟨hi'.1, ⟨2, hi'.2⟩⟩
  exact MorphismProperty.relative_monotone hle j.hom hj

set_option backward.isDefEq.respectTransparency false in
/-- Sections of an étale-on-a-presentation algebraic-space map to a scheme lift uniquely
along a square-zero thickening of schemes. -/
theorem thickeningEtaleSectionBijective {T T' : Scheme.{u}} (imm : T ⟶ T')
    (hi : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening imm)
    (P : AlgSpace.{u}) (q : P ⟶ AlgSpace.ofScheme.obj T')
    (hq : HoldsViaSome @Etale q.hom) :
    Function.Bijective
      (fun s : { s' : P.obj.obj (op T') //
          q.hom.app (op T') s' = (𝟙 T' : (yoneda.obj T').obj (op T')) } =>
        (⟨P.obj.map imm.op s.1, by
          change q.hom.app (op T) (P.obj.map imm.op s.1) =
            (imm : (yoneda.obj T').obj (op T))
          have hnat := NatTrans.naturality_apply q.hom imm.op s.1
          change q.hom.app (op T) (P.obj.map imm.op s.1) =
            (yoneda.obj T').map imm.op (q.hom.app (op T') s.1) at hnat
          rw [hnat, s.2]
          exact Category.comp_id imm⟩ :
          { s : P.obj.obj (op T) //
            q.hom.app (op T) s = (imm : (yoneda.obj T').obj (op T)) })) := by
  obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists q.hom).mp hq
  set g : π.U ⟶ T' := yoneda.preimage (π.a ≫ q.hom) with hgdef
  have hgmap : yoneda.map g = π.a ≫ q.hom := by
    rw [hgdef]
    exact yoneda.map_preimage _
  haveI : Etale g := hπ
  have hsqz_eq :
      (fun (_ _ : Scheme.{u}) (k : _ ⟶ _) =>
        HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening k :
        MorphismProperty Scheme.{u}) =
      @TauCeti.AlgebraicGeometry.IsFirstOrderThickening.{u} :=
    MorphismProperty.ext _ _ fun _ _ k => by
      rw [HodgeAtoms.Nodes.«def».c.square_zero_thickening.isSquareZeroThickening_iff,
        TauCeti.AlgebraicGeometry.isFirstOrderThickening_iff, pow_two,
        Scheme.IdealSheafData.zero_eq_bot]
  have hsqz_bc : MorphismProperty.IsStableUnderBaseChange
      (fun (_ _ : Scheme.{u}) (k : _ ⟶ _) =>
        HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening k) := by
    rw [hsqz_eq]
    exact TauCeti.AlgebraicGeometry.IsFirstOrderThickening.isStableUnderBaseChange.{u}
  -- Scheme-level section bijection for `g` and its base changes.
  have hsec : ∀ {T₁ Y : Scheme.{u}} {h : Y ⟶ T₁} [Etale h] {S₀ S : Scheme.{u}}
      (immS : S₀ ⟶ S) [IsClosedImmersion immS] (himmS : IsNilpotent immS.ker)
      (e : S ⟶ T₁) (σ₀ : S₀ ⟶ Y),
      σ₀ ≫ h = immS ≫ e → ∃! σ : S ⟶ Y, σ ≫ h = e ∧ immS ≫ σ = σ₀ := by
    intro T₁ Y h _ S₀ S immS _ himmS e σ₀ hσ₀
    let V : S₀.Etale := Scheme.Etale.mk (𝟙 S₀)
    let W : S₀.Etale := Scheme.Etale.mk (pullback.snd h (immS ≫ e))
    let V' : S.Etale := Scheme.Etale.mk (𝟙 S)
    let W' : S.Etale := Scheme.Etale.mk (pullback.snd h e)
    let cW : (pullback h (immS ≫ e)) ⟶ (pullback h e) :=
      pullback.lift (pullback.fst h (immS ≫ e)) (pullback.snd h (immS ≫ e) ≫ immS)
        pullback.condition
    have hV : IsPullback immS (𝟙 S₀) (𝟙 S) immS := IsPullback.of_vert_isIso ⟨by simp⟩
    have hcWfst : cW ≫ pullback.fst h e = pullback.fst h (immS ≫ e) :=
      pullback.lift_fst _ _ _
    have hcWsnd : cW ≫ pullback.snd h e = pullback.snd h (immS ≫ e) ≫ immS :=
      pullback.lift_snd _ _ _
    have hW : IsPullback cW (pullback.snd h (immS ≫ e)) (pullback.snd h e) immS := by
      refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk (pullback.lift_snd _ _ _)
        (fun s => pullback.lift (s.fst ≫ pullback.fst h e) s.snd (by
          rw [Category.assoc, pullback.condition, ← Category.assoc, s.condition,
            Category.assoc]))
        (fun s => ?_) (fun s => pullback.lift_snd _ _ _) (fun s m h1 h2 => ?_))
      · apply pullback.hom_ext
        · rw [Category.assoc, hcWfst, pullback.lift_fst]
        · rw [Category.assoc, hcWsnd, ← Category.assoc, pullback.lift_snd]
          exact s.condition.symm
      · apply pullback.hom_ext
        · rw [pullback.lift_fst]
          calc m ≫ pullback.fst h (immS ≫ e) = (m ≫ cW) ≫ pullback.fst h e := by
                rw [Category.assoc, hcWfst]
            _ = s.fst ≫ pullback.fst h e := by rw [h1]
        · rw [h2, pullback.lift_snd]
    let iLift : S₀ ⟶ (pullback h (immS ≫ e)) := pullback.lift σ₀ (𝟙 S₀) (by
      rw [Category.id_comp]; exact hσ₀)
    let iSI : V ⟶ W := (Scheme.Etale.forget S₀).preimage (Over.homMk
      (U := Over.mk (𝟙 S₀)) (V := Over.mk (pullback.snd h (immS ≫ e))) iLift
      (pullback.lift_snd _ _ _))
    have hiL : iSI.left = iLift := by
      have h := congrArg Over.Hom.left ((Scheme.Etale.forget S₀).map_preimage (X := V) (Y := W)
        (Over.homMk (U := Over.mk (𝟙 S₀)) (V := Over.mk (pullback.snd h (immS ≫ e)))
          iLift (pullback.lift_snd _ _ _)))
      exact h
    obtain ⟨k, hk, hkuniq⟩ :=
      HodgeAtoms.existsUnique_etale_nilpotent_thickening_map_lift (V' := Scheme.Etale.mk (𝟙 S)) (W' := Scheme.Etale.mk (pullback.snd h e)) immS himmS iSI immS cW hV hW
    have kw : k.left ≫ pullback.snd h e = 𝟙 S := k.w
    refine ⟨k.left ≫ pullback.fst h e, ⟨?_, ?_⟩, ?_⟩
    · calc (k.left ≫ pullback.fst h e) ≫ h
          = k.left ≫ pullback.snd h e ≫ e := by rw [Category.assoc, pullback.condition]
        _ = e := by rw [← Category.assoc, kw]; exact Category.id_comp e
    · calc immS ≫ (k.left ≫ pullback.fst h e)
          = (immS ≫ k.left) ≫ pullback.fst h e := (Category.assoc _ _ _).symm
        _ = (iSI.left ≫ cW) ≫ pullback.fst h e := by rw [hk]
        _ = iSI.left ≫ pullback.fst h (immS ≫ e) := by
            rw [Category.assoc, pullback.lift_fst]
        _ = σ₀ := by
            rw [hiL]
            exact pullback.lift_fst _ _ _
    · intro σ' hσ'
      let k' : V' ⟶ W' := (Scheme.Etale.forget S).preimage (Over.homMk
        (U := Over.mk (𝟙 S)) (V := Over.mk (pullback.snd h e))
        (pullback.lift σ' (𝟙 S) (by simpa using hσ'.1))
        (pullback.lift_snd _ _ _))
      have hk'L : k'.left = pullback.lift σ' (𝟙 S)
          (by rw [Category.id_comp]; exact hσ'.1) := by
        have h := congrArg Over.Hom.left ((Scheme.Etale.forget S).map_preimage (X := V') (Y := W')
          (Over.homMk (U := Over.mk (𝟙 S)) (V := Over.mk (pullback.snd h e))
            (pullback.lift σ' (𝟙 S)
            (by simpa using hσ'.1)) (pullback.lift_snd _ _ _)))
        exact h
      have hk'eq : iSI.left ≫ cW = immS ≫ k'.left := by
        apply pullback.hom_ext
        · calc (iSI.left ≫ cW) ≫ pullback.fst h e = σ₀ := by
                rw [Category.assoc, hcWfst, hiL, pullback.lift_fst]
            _ = immS ≫ σ' := hσ'.2.symm
            _ = (immS ≫ k'.left) ≫ pullback.fst h e := by
                rw [Category.assoc, hk'L, pullback.lift_fst]
        · calc (iSI.left ≫ cW) ≫ pullback.snd h e = immS := by
                rw [Category.assoc, hcWsnd, ← Category.assoc, hiL, pullback.lift_snd]
                exact Category.id_comp immS
            _ = (immS ≫ k'.left) ≫ pullback.snd h e := by
                rw [Category.assoc, hk'L, pullback.lift_snd]
                exact (Category.comp_id immS).symm
      have hk' : k' = k := hkuniq k' hk'eq
      calc σ' = k'.left ≫ pullback.fst h e := by
            rw [hk'L]
            exact (pullback.lift_fst _ _ _).symm
        _ = k.left ≫ pullback.fst h e :=
            congrArg (fun κ : V' ⟶ W' => κ.left ≫ pullback.fst h e) hk'
  have huniq : ∀ {T₀ T₁ : Scheme.{u}} (imm₁ : T₀ ⟶ T₁)
      (hi₁ : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening imm₁)
      (P₁ : AlgSpace.{u}) (q₁ : P₁ ⟶ AlgSpace.ofScheme.obj T₁)
      (hq₁ : HoldsViaSome @Etale q₁.hom) (s₁' s₂' : P₁.obj.obj (op T₁))
      (h₁' : q₁.hom.app (op T₁) s₁' = (𝟙 T₁ : (yoneda.obj T₁).obj (op T₁)))
      (h₂' : q₁.hom.app (op T₁) s₂' = (𝟙 T₁ : (yoneda.obj T₁).obj (op T₁)))
      (hres : P₁.obj.map imm₁.op s₁' = P₁.obj.map imm₁.op s₂'), s₁' = s₂' := by
    intro T₀ T₁ imm₁ hi₁ P₁ q₁ hq₁ s₁' s₂' h₁' h₂' hres
    obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists q₁.hom).mp hq₁
    set g : π.U ⟶ T₁ := yoneda.preimage (π.a ≫ q₁.hom) with hgdef
    have hgmap : yoneda.map g = π.a ≫ q₁.hom := by
      rw [hgdef]
      exact yoneda.map_preimage _
    haveI : Etale g := hπ
    let hr := π.isEtaleAtlas.relativelyRepresentable
    set R : Scheme.{u} := hr.pullback π.a with hRdef
    set sR : R ⟶ π.U := hr.snd π.a with hsRdef
    set tR : R ⟶ π.U := hr.fst' π.a with htRdef
    have hpb : IsPullback (yoneda.map tR) (yoneda.map sR) π.a π.a := hr.isPullback' π.a
    haveI : Etale sR := π.isEtaleAtlas.etale_snd π.a
    haveI : Etale tR := (EtaleEquivRel.of_etaleAtlas π.isEtaleAtlas).etale_t
    have hPsheaf₁ : Presieve.IsSheaf Scheme.fppfTopology P₁.obj :=
      (isSheaf_iff_isSheaf_of_type _ _).1 P₁.property.isSheaf
    set s₁'map : yoneda.obj T₁ ⟶ P₁.obj := yonedaEquiv.symm s₁' with hs₁'def
    set s₂'map : yoneda.obj T₁ ⟶ P₁.obj := yonedaEquiv.symm s₂' with hs₂'def
    have hs₁'q : s₁'map ≫ q₁.hom = 𝟙 (yoneda.obj T₁) := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, hs₁'def, Equiv.apply_symm_apply]
      exact h₁'
    have hs₂'q : s₂'map ≫ q₁.hom = 𝟙 (yoneda.obj T₁) := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, hs₂'def, Equiv.apply_symm_apply]
      exact h₂'
    set Z₁ : Scheme.{u} := hr.pullback s₁'map with hZ₁def
    set snd₁ : Z₁ ⟶ T₁ := hr.snd s₁'map with hsnd₁def
    set fst₁ : Z₁ ⟶ π.U := hr.fst' s₁'map with hfst₁def
    have hZ₁ : IsPullback (yoneda.map fst₁) (yoneda.map snd₁) π.a s₁'map :=
      hr.isPullback' s₁'map
    haveI : Etale snd₁ := π.isEtaleAtlas.etale_snd s₁'map
    haveI : Surjective snd₁ := π.isEtaleAtlas.surjective_snd s₁'map
    set s₂'Z₁ : yoneda.obj Z₁ ⟶ P₁.obj := yoneda.map snd₁ ≫ s₂'map with hs₂'Z₁def
    set W : Scheme.{u} := hr.pullback s₂'Z₁ with hWdef
    set sndW : W ⟶ Z₁ := hr.snd s₂'Z₁ with hsndWdef
    set fstW : W ⟶ π.U := hr.fst' s₂'Z₁ with hfstWdef
    have hWpb : IsPullback (yoneda.map fstW) (yoneda.map sndW) π.a s₂'Z₁ :=
      hr.isPullback' s₂'Z₁
    haveI : Etale sndW := π.isEtaleAtlas.etale_snd s₂'Z₁
    haveI : Surjective sndW := π.isEtaleAtlas.surjective_snd s₂'Z₁
    haveI : Etale (sndW ≫ snd₁) := by infer_instance
    haveI : Surjective (sndW ≫ snd₁) := by infer_instance
    set τ₁ : W ⟶ π.U := sndW ≫ fst₁ with hτ₁def
    set τ₂ : W ⟶ π.U := fstW with hτ₂def
    have hτ₁g : τ₁ ≫ g = sndW ≫ snd₁ := by
      apply yoneda.map_injective
      calc yoneda.map (τ₁ ≫ g)
            = ((yoneda.map sndW ≫ yoneda.map fst₁) ≫ π.a) ≫ q₁.hom := by
            rw [hτ₁def, yoneda.map_comp, yoneda.map_comp, hgmap, ← Category.assoc]
        _ = yoneda.map sndW ≫ ((yoneda.map fst₁ ≫ π.a) ≫ q₁.hom) := by
            rw [Category.assoc (yoneda.map sndW) (yoneda.map fst₁) π.a,
              Category.assoc (yoneda.map sndW) (yoneda.map fst₁ ≫ π.a) q₁.hom]
        _ = yoneda.map sndW ≫ yoneda.map snd₁ := by
            have e : (yoneda.map fst₁ ≫ π.a) ≫ q₁.hom =
                yoneda.map snd₁ ≫ (𝟙 (yoneda.obj T₁)) := by
              rw [hZ₁.w, Category.assoc, hs₁'q]
            rw [e, Category.comp_id]
        _ = yoneda.map (sndW ≫ snd₁) := (yoneda.map_comp _ _).symm
    have hτ₂g : τ₂ ≫ g = sndW ≫ snd₁ := by
      apply yoneda.map_injective
      calc yoneda.map (τ₂ ≫ g) = (yoneda.map fstW ≫ π.a) ≫ q₁.hom := by
            rw [hτ₂def, yoneda.map_comp, hgmap, ← Category.assoc]
        _ = yoneda.map sndW ≫ yoneda.map snd₁ := by
            rw [hWpb.w, hs₂'Z₁def, Category.assoc, Category.assoc, hs₂'q, Category.comp_id]
        _ = yoneda.map (sndW ≫ snd₁) := (yoneda.map_comp _ _).symm
    set W₀ : Scheme.{u} := pullback (sndW ≫ snd₁) imm₁ with hW₀def
    set fst₀ : W₀ ⟶ W := pullback.fst (sndW ≫ snd₁) imm₁ with hfst₀def
    set snd₀ : W₀ ⟶ T₀ := pullback.snd (sndW ≫ snd₁) imm₁ with hsnd₀def
    have hfst₀sq : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening
        fst₀ :=
      hsqz_bc.of_isPullback (IsPullback.of_hasPullback _ _).flip hi₁
    haveI : IsClosedImmersion fst₀ := hfst₀sq.1
    have hτeq : yoneda.map (fst₀ ≫ τ₂) ≫ π.a = yoneda.map (fst₀ ≫ τ₁) ≫ π.a := by
      have e₂ : yoneda.map (fst₀ ≫ τ₂) ≫ π.a =
          yoneda.map snd₀ ≫ yoneda.map imm₁ ≫ s₂'map := by
        calc yoneda.map (fst₀ ≫ τ₂) ≫ π.a
            = yoneda.map fst₀ ≫ yoneda.map sndW ≫ yoneda.map snd₁ ≫ s₂'map := by
              rw [hτ₂def, yoneda.map_comp, Category.assoc, hWpb.w, hs₂'Z₁def]
          _ = yoneda.map snd₀ ≫ yoneda.map imm₁ ≫ s₂'map := by
              calc yoneda.map fst₀ ≫ yoneda.map sndW ≫ yoneda.map snd₁ ≫ s₂'map
                  = yoneda.map (fst₀ ≫ sndW ≫ snd₁) ≫ s₂'map := by
                    simp only [← yoneda.map_comp, ← Category.assoc]
                _ = yoneda.map (snd₀ ≫ imm₁) ≫ s₂'map :=
                    congrArg (fun φ => yoneda.map φ ≫ s₂'map) pullback.condition
                _ = yoneda.map snd₀ ≫ yoneda.map imm₁ ≫ s₂'map := by
                    rw [yoneda.map_comp, Category.assoc]
      have e₁ : yoneda.map (fst₀ ≫ τ₁) ≫ π.a =
          yoneda.map snd₀ ≫ yoneda.map imm₁ ≫ s₁'map := by
        calc yoneda.map (fst₀ ≫ τ₁) ≫ π.a
            = yoneda.map fst₀ ≫ yoneda.map sndW ≫ yoneda.map snd₁ ≫ s₁'map := by
              simp only [hτ₁def, yoneda.map_comp, Category.assoc, hZ₁.w]
          _ = yoneda.map snd₀ ≫ yoneda.map imm₁ ≫ s₁'map := by
              calc yoneda.map fst₀ ≫ yoneda.map sndW ≫ yoneda.map snd₁ ≫ s₁'map
                  = yoneda.map (fst₀ ≫ sndW ≫ snd₁) ≫ s₁'map := by
                    simp only [← yoneda.map_comp, ← Category.assoc]
                _ = yoneda.map (snd₀ ≫ imm₁) ≫ s₁'map :=
                    congrArg (fun φ => yoneda.map φ ≫ s₁'map) pullback.condition
                _ = yoneda.map snd₀ ≫ yoneda.map imm₁ ≫ s₁'map := by
                    rw [yoneda.map_comp, Category.assoc]
      have hmapimm : ∀ s' : P₁.obj.obj (op T₁), yoneda.map imm₁ ≫ yonedaEquiv.symm s' =
          yonedaEquiv.symm (P₁.obj.map imm₁.op s') := by
        intro s'
        apply yonedaEquiv.injective
        rw [← yonedaEquiv_naturality, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rw [e₂, e₁, hs₂'def, hs₁'def, hmapimm s₂', hmapimm s₁', hres]
    set ρ₀map : yoneda.obj W₀ ⟶ yoneda.obj R :=
      hpb.lift (yoneda.map (fst₀ ≫ τ₂)) (yoneda.map (fst₀ ≫ τ₁)) hτeq with hρ₀def
    set ρ₀ : W₀ ⟶ R := yoneda.preimage ρ₀map with hρ₀def'
    have hρ₀map : yoneda.map ρ₀ = ρ₀map := by
      rw [hρ₀def']
      exact yoneda.map_preimage _
    have hρ₀t : ρ₀ ≫ tR = fst₀ ≫ τ₂ := by
      apply yoneda.map_injective
      rw [yoneda.map_comp, hρ₀map]
      exact hpb.lift_fst _ _ _
    have hρ₀s : ρ₀ ≫ sR = fst₀ ≫ τ₁ := by
      apply yoneda.map_injective
      rw [yoneda.map_comp, hρ₀map]
      exact hpb.lift_snd _ _ _
    haveI : Etale (sR ≫ g) := by infer_instance
    obtain ⟨ρ, ⟨hρg, hρres⟩, hρuniq⟩ := hsec (h := sR ≫ g) fst₀ ⟨2, hfst₀sq.2⟩
      (sndW ≫ snd₁) ρ₀ (by rw [← Category.assoc, hρ₀s, Category.assoc, hτ₁g])
    have hρs : ρ ≫ sR = τ₁ := by
      refine (hsec (h := g) fst₀ ⟨2, hfst₀sq.2⟩ (sndW ≫ snd₁) (fst₀ ≫ τ₁) (by
        rw [Category.assoc, hτ₁g])).unique ?_ ⟨hτ₁g, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [Category.assoc]; exact hρg
      · rw [← Category.assoc, hρres]; exact hρ₀s
    have htRg : tR ≫ g = sR ≫ g := by
      apply yoneda.map_injective
      simp only [yoneda.map_comp, hgmap, ← Category.assoc, hpb.w]
    have hρt : ρ ≫ tR = τ₂ := by
      refine (hsec (h := g) fst₀ ⟨2, hfst₀sq.2⟩ (sndW ≫ snd₁) (fst₀ ≫ τ₂) (by
        rw [Category.assoc, hτ₂g])).unique ?_ ⟨hτ₂g, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [Category.assoc, htRg]; exact hρg
      · rw [← Category.assoc, hρres]; exact hρ₀t
    have hπτ : π.a.app (op W) τ₁ = π.a.app (op W) τ₂ := by
      have hnat : yoneda.map τ₁ ≫ π.a = yoneda.map τ₂ ≫ π.a := by
        rw [← hρs, ← hρt, yoneda.map_comp, yoneda.map_comp, Category.assoc, Category.assoc, hpb.w]
      have h := congrArg (fun φ : yoneda.obj W ⟶ P₁.obj => φ.app (op W) (𝟙 W)) hnat
      simpa using h
    have hs₁W : P₁.obj.map (sndW ≫ snd₁).op s₁' = π.a.app (op W) τ₁ := by
      have h := congrArg (fun φ : yoneda.obj Z₁ ⟶ P₁.obj => φ.app (op W) sndW) hZ₁.w
      simpa [hτ₁def, hs₁'def] using h.symm
    have hs₂W : P₁.obj.map (sndW ≫ snd₁).op s₂' = π.a.app (op W) τ₂ := by
      have h := congrArg (fun φ : yoneda.obj W ⟶ P₁.obj => φ.app (op W) (𝟙 W)) hWpb.w
      simpa [hτ₂def, hs₂'def, hs₂'Z₁def] using h.symm
    have hmem : Sieve.generate (Presieve.singleton (sndW ≫ snd₁)) ∈
        Scheme.fppfTopology T₁ :=
      Precoverage.generate_mem_toGrothendieck (sndW ≫ snd₁).singleton_mem_fppfPrecoverage
    have hsep : Presieve.IsSeparatedFor P₁.obj (Presieve.singleton (sndW ≫ snd₁)) :=
      (CategoryTheory.Presieve.isSeparatedFor_iff_generate).mpr (hPsheaf₁ (Sieve.generate (Presieve.singleton (sndW ≫ snd₁))) hmem).isSeparatedFor
    apply hsep.ext
    intro Y f hf
    cases hf
    rw [hs₁W, hs₂W, hπτ]
  have hPsheaf : Presieve.IsSheaf Scheme.fppfTopology P.obj :=
    (isSheaf_iff_isSheaf_of_type _ _).1 P.property.isSheaf
  -- Existence of lifts of sections.
  have hexists : ∀ (s₀ : {s : P.obj.obj (op T) //
        q.hom.app (op T) s = (imm : (yoneda.obj T').obj (op T))}),
      ∃ s' : {s' : P.obj.obj (op T') //
          q.hom.app (op T') s' = (𝟙 T' : (yoneda.obj T').obj (op T'))},
        P.obj.map imm.op s'.1 = s₀.1 := by
    intro s₀
    set s₀map : yoneda.obj T ⟶ P.obj := yonedaEquiv.symm s₀.1 with hs₀def
    have hs₀q : s₀map ≫ q.hom = yoneda.map imm := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, hs₀def, Equiv.apply_symm_apply]
      exact s₀.2
    let hr := π.isEtaleAtlas.relativelyRepresentable
    set Z : Scheme.{u} := hr.pullback s₀map with hZdef
    set sndZ : Z ⟶ T := hr.snd s₀map with hsndZdef
    set fstZ : Z ⟶ π.U := hr.fst' s₀map with hfstZdef
    have hZ : IsPullback (yoneda.map fstZ) (yoneda.map sndZ) π.a s₀map :=
      hr.isPullback' s₀map
    haveI : Etale sndZ := π.isEtaleAtlas.etale_snd s₀map
    haveI : Surjective sndZ := π.isEtaleAtlas.surjective_snd s₀map
    set τ : Z ⟶ π.U := fstZ with hτdef
    have hτg : τ ≫ g = sndZ ≫ imm := by
      apply yoneda.map_injective
      calc yoneda.map (τ ≫ g) = (yoneda.map fstZ ≫ π.a) ≫ q.hom := by
            rw [hτdef, yoneda.map_comp, hgmap, ← Category.assoc]
        _ = yoneda.map sndZ ≫ yoneda.map imm := by
            rw [hZ.w, Category.assoc, hs₀q]
        _ = yoneda.map (sndZ ≫ imm) := (yoneda.map_comp _ _).symm
    haveI : IsClosedImmersion imm := hi.1
    obtain ⟨W', c₀, hc₀⟩ := HodgeAtoms.exists_etale_nilpotent_thickening_object_lift imm
      ⟨2, hi.2⟩ (Scheme.Etale.mk sndZ)
    have hmk : (Scheme.Etale.mk sndZ).hom = sndZ := rfl
    haveI : Etale W'.hom := inferInstance
    set Z₀ : Scheme.{u} := pullback W'.hom imm with hZ₀def
    set fstZ₀ : Z₀ ⟶ W'.left := pullback.fst W'.hom imm with hfstZ₀def
    set sndZ₀ : Z₀ ⟶ T := pullback.snd W'.hom imm with hsndZ₀def
    set isoZ : Z₀ ≅ Z := (IsPullback.of_hasPullback W'.hom imm).isoIsPullback _ _ hc₀
      with hisoZdef
    have hiso_fst : isoZ.hom ≫ c₀ = pullback.fst W'.hom imm := by
      rw [hisoZdef]
      rw [(IsPullback.of_hasPullback W'.hom imm).isoIsPullback_hom_fst _ _ hc₀]
    have hiso_snd : isoZ.hom ≫ (Scheme.Etale.mk sndZ).hom = pullback.snd W'.hom imm := by
      rw [hisoZdef]
      rw [(IsPullback.of_hasPullback W'.hom imm).isoIsPullback_hom_snd _ _ hc₀]
    set σ₀Z : Z₀ ⟶ π.U := isoZ.hom ≫ τ with hσ₀Zdef
    have hσ₀Z : σ₀Z ≫ g = pullback.fst W'.hom imm ≫ W'.hom := by
      calc σ₀Z ≫ g = isoZ.hom ≫ sndZ ≫ imm := by
            rw [hσ₀Zdef, Category.assoc, hτg]
        _ = pullback.fst W'.hom imm ≫ W'.hom := by
            rw [hisoZdef, ← Category.assoc]
            exact (congrArg (· ≫ imm) hiso_snd).trans pullback.condition.symm
    have hfstZ₀sq : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening
        (pullback.fst W'.hom imm) :=
      hsqz_bc.of_isPullback (IsPullback.of_hasPullback _ _).flip hi
    haveI : IsClosedImmersion (pullback.fst W'.hom imm) := hfstZ₀sq.1
    obtain ⟨τ', ⟨hτ'g, hτ'res⟩, -⟩ := hsec (h := g) (pullback.fst W'.hom imm)
      ⟨2, hfstZ₀sq.2⟩ W'.hom σ₀Z hσ₀Z
    set W₂ : Scheme.{u} := pullback W'.hom W'.hom with hW₂def
    set fst₂ : W₂ ⟶ W'.left := pullback.fst W'.hom W'.hom with hfst₂def
    set snd₂ : W₂ ⟶ W'.left := pullback.snd W'.hom W'.hom with hsnd₂def
    set PW₂ : AlgSpace.{u} := ⟨pullback q.hom (yoneda.map (fst₂ ≫ W'.hom)),
      isAlgebraicSpace_pullback q.hom (yoneda.map (fst₂ ≫ W'.hom)) P.property
        (IsAlgebraicSpace.yoneda_obj W₂) (IsAlgebraicSpace.yoneda_obj T')⟩ with hPW₂def
    set qW₂ : PW₂ ⟶ AlgSpace.ofScheme.obj W₂ :=
      ObjectProperty.homMk (pullback.snd q.hom (yoneda.map (fst₂ ≫ W'.hom))) with hqW₂def
    set projPW₂ : PW₂ ⟶ P :=
      ObjectProperty.homMk (pullback.fst q.hom (yoneda.map (fst₂ ≫ W'.hom))) with hprojdef
    have hqEt : IsEtaleSpaceHom q := by
      have h := isEtaleSpaceHom_comp_etaleAtlas (S := P) (C := AlgSpace.ofScheme.obj T')
        q.hom hq (𝟙 (yoneda.obj T')) (EtaleAtlas.of_isIso _)
      convert h using 1
      ext c x
      simp
    have hsqW₂ : IsPullback qW₂.hom projPW₂.hom
        (AlgSpace.ofScheme.map (fst₂ ≫ W'.hom)).hom q.hom := by
      simp only [hqW₂def, hprojdef, ObjectProperty.homMk_hom, AlgSpace.ofScheme_map_hom]
      exact (IsPullback.of_hasPullback _ _).flip
    have hqW₂Et : IsEtaleSpaceHom qW₂ :=
      isEtaleSpaceHom_of_isPullback_fst qW₂ projPW₂ (AlgSpace.ofScheme.map (fst₂ ≫ W'.hom)) q
        hsqW₂ hqEt
    have hqW₂ : HoldsViaSome @Etale qW₂.hom := by
      have hhomW : homOfStrongTrans (Pseudofunctor.ofPresheafMap qW₂.hom) = qW₂.hom := by
        ext c x
        rfl
      exact hhomW ▸ holdsViaSome_homOfStrongTrans _
        ((isEtaleSpaceHom_iff qW₂).mp hqW₂Et)
    have hcompat₁ : (yoneda.map (fst₂ ≫ τ') ≫ π.a) ≫ q.hom =
        𝟙 (yoneda.obj W₂) ≫ yoneda.map (fst₂ ≫ W'.hom) := by
      rw [Category.assoc, ← hgmap, ← yoneda.map_comp, Category.assoc, hτ'g, Category.id_comp]
    have hcompat₂ : (yoneda.map (snd₂ ≫ τ') ≫ π.a) ≫ q.hom =
        𝟙 (yoneda.obj W₂) ≫ yoneda.map (fst₂ ≫ W'.hom) := by
      rw [Category.assoc, ← hgmap, ← yoneda.map_comp, Category.assoc, hτ'g, Category.id_comp,
        pullback.condition]
    set s₁W₂ : PW₂.obj.obj (op W₂) :=
      ((IsPullback.of_hasPullback q.hom (yoneda.map (fst₂ ≫ W'.hom))).lift
        (yoneda.map (fst₂ ≫ τ') ≫ π.a) (𝟙 (yoneda.obj W₂)) hcompat₁).app (op W₂) (𝟙 W₂)
      with hs₁W₂def
    set s₂W₂ : PW₂.obj.obj (op W₂) :=
      ((IsPullback.of_hasPullback q.hom (yoneda.map (fst₂ ≫ W'.hom))).lift
        (yoneda.map (snd₂ ≫ τ') ≫ π.a) (𝟙 (yoneda.obj W₂)) hcompat₂).app (op W₂) (𝟙 W₂)
      with hs₂W₂def
    have hs₁W₂q : qW₂.hom.app (op W₂) s₁W₂ =
        (𝟙 W₂ : (yoneda.obj W₂).obj (op W₂)) := by
      have h := (IsPullback.of_hasPullback q.hom (yoneda.map (fst₂ ≫ W'.hom))).lift_snd
        (yoneda.map (fst₂ ≫ τ') ≫ π.a) (𝟙 (yoneda.obj W₂)) hcompat₁
      exact congrArg (fun φ : yoneda.obj W₂ ⟶ (yoneda.obj W₂) =>
        φ.app (op W₂) (𝟙 W₂)) h
    have hs₂W₂q : qW₂.hom.app (op W₂) s₂W₂ =
        (𝟙 W₂ : (yoneda.obj W₂).obj (op W₂)) := by
      have h := (IsPullback.of_hasPullback q.hom (yoneda.map (fst₂ ≫ W'.hom))).lift_snd
        (yoneda.map (snd₂ ≫ τ') ≫ π.a) (𝟙 (yoneda.obj W₂)) hcompat₂
      exact congrArg (fun φ : yoneda.obj W₂ ⟶ (yoneda.obj W₂) =>
        φ.app (op W₂) (𝟙 W₂)) h
    set W₂₀ : Scheme.{u} := pullback (fst₂ ≫ W'.hom) imm with hW₂₀def
    set fst₀₂ : W₂₀ ⟶ W₂ := pullback.fst (fst₂ ≫ W'.hom) imm with hfst₀₂def
    set snd₀₂ : W₂₀ ⟶ T := pullback.snd (fst₂ ≫ W'.hom) imm with hsnd₀₂def
    have hfst₀₂sq : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening
        fst₀₂ :=
      hsqz_bc.of_isPullback (IsPullback.of_hasPullback _ _).flip hi
    haveI : IsClosedImmersion fst₀₂ := hfst₀₂sq.1
    set θ₁ : W₂₀ ⟶ Z₀ := pullback.lift (fst₀₂ ≫ fst₂) snd₀₂ (by
      rw [Category.assoc, pullback.condition]) with hθ₁def
    set θ₂ : W₂₀ ⟶ Z₀ := pullback.lift (fst₀₂ ≫ snd₂) snd₀₂ (by
      rw [Category.assoc, ← pullback.condition, pullback.condition]) with hθ₂def
    have hθ₁fst : θ₁ ≫ pullback.fst W'.hom imm = fst₀₂ ≫ fst₂ := pullback.lift_fst _ _ _
    have hθ₁snd : θ₁ ≫ pullback.snd W'.hom imm = snd₀₂ := pullback.lift_snd _ _ _
    have hθ₂fst : θ₂ ≫ pullback.fst W'.hom imm = fst₀₂ ≫ snd₂ := pullback.lift_fst _ _ _
    have hθ₂snd : θ₂ ≫ pullback.snd W'.hom imm = snd₀₂ := pullback.lift_snd _ _ _
    have hπaZ₀ : π.a.app (op Z₀) (isoZ.hom ≫ τ) =
        P.obj.map (pullback.snd W'.hom imm).op s₀.1 := by
      calc π.a.app (op Z₀) (isoZ.hom ≫ τ) = P.obj.map (isoZ.hom ≫ sndZ).op s₀.1 := by
            have h := congrArg (fun φ : yoneda.obj Z ⟶ P.obj =>
              φ.app (op Z₀) isoZ.hom) hZ.w
            exact h
        _ = P.obj.map (pullback.snd W'.hom imm).op s₀.1 :=
            congrArg (fun φ => P.obj.map φ.op s₀.1) hiso_snd
    have hresW₂ : PW₂.obj.map fst₀₂.op s₁W₂ = PW₂.obj.map fst₀₂.op s₂W₂ := by
      have hmaps : yoneda.map fst₀₂ ≫ (IsPullback.of_hasPullback q.hom
            (yoneda.map (fst₂ ≫ W'.hom))).lift (yoneda.map (fst₂ ≫ τ') ≫ π.a)
            (𝟙 (yoneda.obj W₂)) hcompat₁ =
          yoneda.map fst₀₂ ≫ (IsPullback.of_hasPullback q.hom
            (yoneda.map (fst₂ ≫ W'.hom))).lift (yoneda.map (snd₂ ≫ τ') ≫ π.a)
            (𝟙 (yoneda.obj W₂)) hcompat₂ := by
        apply (IsPullback.of_hasPullback q.hom (yoneda.map (fst₂ ≫ W'.hom))).hom_ext
        · have e₁ : (yoneda.map fst₀₂ ≫ (IsPullback.of_hasPullback q.hom
                (yoneda.map (fst₂ ≫ W'.hom))).lift (yoneda.map (fst₂ ≫ τ') ≫ π.a)
                (𝟙 (yoneda.obj W₂)) hcompat₁) ≫ pullback.fst q.hom
                (yoneda.map (fst₂ ≫ W'.hom)) = yoneda.map snd₀₂ ≫ s₀map := by
            calc (yoneda.map fst₀₂ ≫ (IsPullback.of_hasPullback q.hom
                    (yoneda.map (fst₂ ≫ W'.hom))).lift (yoneda.map (fst₂ ≫ τ') ≫ π.a)
                    (𝟙 (yoneda.obj W₂)) hcompat₁) ≫ pullback.fst q.hom
                    (yoneda.map (fst₂ ≫ W'.hom))
                = yoneda.map (θ₁ ≫ (isoZ.hom ≫ τ)) ≫ π.a := by
                  rw [Category.assoc,
                    (IsPullback.of_hasPullback q.hom (yoneda.map (fst₂ ≫ W'.hom))).lift_fst,
                    ← Category.assoc, ← yoneda.map_comp]
                  congr 1
                  exact congrArg yoneda.map (by
                    rw [← Category.assoc, ← hθ₁fst, Category.assoc, hτ'res, hσ₀Zdef])
              _ = yoneda.map snd₀₂ ≫ s₀map := by
                  calc yoneda.map (θ₁ ≫ (isoZ.hom ≫ τ)) ≫ π.a
                      = yoneda.map θ₁ ≫ (yoneda.map (isoZ.hom ≫ τ) ≫ π.a) := by
                        rw [yoneda.map_comp, Category.assoc]
                    _ = yoneda.map θ₁ ≫ (yoneda.map isoZ.hom ≫ (yoneda.map τ ≫ π.a)) := by
                        rw [yoneda.map_comp, Category.assoc]
                    _ = yoneda.map θ₁ ≫ (yoneda.map isoZ.hom ≫ (yoneda.map sndZ ≫ s₀map)) := by
                        rw [hτdef, hZ.w]
                    _ = yoneda.map snd₀₂ ≫ s₀map := by
                        rw [← Category.assoc, ← yoneda.map_comp, ← Category.assoc,
                          ← yoneda.map_comp, Category.assoc]
                        exact (congrArg (fun φ => yoneda.map (θ₁ ≫ φ) ≫ s₀map)
                          hiso_snd).trans
                          (congrArg (fun φ => yoneda.map φ ≫ s₀map) hθ₁snd)
          have e₂ : (yoneda.map fst₀₂ ≫ (IsPullback.of_hasPullback q.hom
                (yoneda.map (fst₂ ≫ W'.hom))).lift (yoneda.map (snd₂ ≫ τ') ≫ π.a)
                (𝟙 (yoneda.obj W₂)) hcompat₂) ≫ pullback.fst q.hom
                (yoneda.map (fst₂ ≫ W'.hom)) = yoneda.map snd₀₂ ≫ s₀map := by
            calc (yoneda.map fst₀₂ ≫ (IsPullback.of_hasPullback q.hom
                    (yoneda.map (fst₂ ≫ W'.hom))).lift (yoneda.map (snd₂ ≫ τ') ≫ π.a)
                    (𝟙 (yoneda.obj W₂)) hcompat₂) ≫ pullback.fst q.hom
                    (yoneda.map (fst₂ ≫ W'.hom))
                = yoneda.map (θ₂ ≫ (isoZ.hom ≫ τ)) ≫ π.a := by
                  rw [Category.assoc,
                    (IsPullback.of_hasPullback q.hom (yoneda.map (fst₂ ≫ W'.hom))).lift_fst,
                    ← Category.assoc, ← yoneda.map_comp]
                  congr 1
                  exact congrArg yoneda.map (by
                    rw [← Category.assoc, ← hθ₂fst, Category.assoc, hτ'res, hσ₀Zdef])
              _ = yoneda.map snd₀₂ ≫ s₀map := by
                  calc yoneda.map (θ₂ ≫ (isoZ.hom ≫ τ)) ≫ π.a
                      = yoneda.map θ₂ ≫ (yoneda.map (isoZ.hom ≫ τ) ≫ π.a) := by
                        rw [yoneda.map_comp, Category.assoc]
                    _ = yoneda.map θ₂ ≫ (yoneda.map isoZ.hom ≫ (yoneda.map τ ≫ π.a)) := by
                        rw [yoneda.map_comp, Category.assoc]
                    _ = yoneda.map θ₂ ≫ (yoneda.map isoZ.hom ≫ (yoneda.map sndZ ≫ s₀map)) := by
                        rw [hτdef, hZ.w]
                    _ = yoneda.map snd₀₂ ≫ s₀map := by
                        rw [← Category.assoc, ← yoneda.map_comp, ← Category.assoc,
                          ← yoneda.map_comp, Category.assoc]
                        exact (congrArg (fun φ => yoneda.map (θ₂ ≫ φ) ≫ s₀map)
                          hiso_snd).trans
                          (congrArg (fun φ => yoneda.map φ ≫ s₀map) hθ₂snd)
          rw [e₁, e₂]
        · rw [Category.assoc, Category.assoc, IsPullback.lift_snd, IsPullback.lift_snd,
            Category.comp_id]
      calc PW₂.obj.map fst₀₂.op s₁W₂
          = (yoneda.map fst₀₂ ≫ (IsPullback.of_hasPullback q.hom
              (yoneda.map (fst₂ ≫ W'.hom))).lift (yoneda.map (fst₂ ≫ τ') ≫ π.a)
              (𝟙 (yoneda.obj W₂)) hcompat₁).app (op W₂₀) (𝟙 W₂₀) := by
            rw [hs₁W₂def]
            exact (NatTrans.naturality_apply
              ((IsPullback.of_hasPullback q.hom (yoneda.map (fst₂ ≫ W'.hom))).lift
                (yoneda.map (fst₂ ≫ τ') ≫ π.a) (𝟙 (yoneda.obj W₂)) hcompat₁) fst₀₂.op (𝟙 W₂)).symm
        _ = (yoneda.map fst₀₂ ≫ (IsPullback.of_hasPullback q.hom
              (yoneda.map (fst₂ ≫ W'.hom))).lift (yoneda.map (snd₂ ≫ τ') ≫ π.a)
              (𝟙 (yoneda.obj W₂)) hcompat₂).app (op W₂₀) (𝟙 W₂₀) :=
            congrArg (fun φ : yoneda.obj W₂₀ ⟶ PW₂.obj => φ.app (op W₂₀) (𝟙 W₂₀)) hmaps
        _ = PW₂.obj.map fst₀₂.op s₂W₂ := by
            rw [hs₂W₂def]
            exact NatTrans.naturality_apply
              ((IsPullback.of_hasPullback q.hom (yoneda.map (fst₂ ≫ W'.hom))).lift
                (yoneda.map (snd₂ ≫ τ') ≫ π.a) (𝟙 (yoneda.obj W₂)) hcompat₂) fst₀₂.op (𝟙 W₂)
    have hcompatW₂ : s₁W₂ = s₂W₂ :=
      huniq fst₀₂ hfst₀₂sq PW₂ qW₂ hqW₂ s₁W₂ s₂W₂ hs₁W₂q hs₂W₂q hresW₂
    have hπτ : π.a.app (op W₂) (fst₂ ≫ τ') = π.a.app (op W₂) (snd₂ ≫ τ') := by
      calc π.a.app (op W₂) (fst₂ ≫ τ')
          = (pullback.fst q.hom (yoneda.map (fst₂ ≫ W'.hom))).app (op W₂) s₁W₂ := by
            rw [hs₁W₂def, ← yonedaEquiv_apply, ← yonedaEquiv_comp, (IsPullback.of_hasPullback q.hom (yoneda.map (fst₂ ≫ W'.hom))).lift_fst,
              yonedaEquiv_comp, yonedaEquiv_yoneda_map]
        _ = (pullback.fst q.hom (yoneda.map (fst₂ ≫ W'.hom))).app (op W₂) s₂W₂ :=
            congrArg _ hcompatW₂
        _ = π.a.app (op W₂) (snd₂ ≫ τ') := by
            rw [hs₂W₂def, ← yonedaEquiv_apply, ← yonedaEquiv_comp, (IsPullback.of_hasPullback q.hom (yoneda.map (fst₂ ≫ W'.hom))).lift_fst,
              yonedaEquiv_comp, yonedaEquiv_yoneda_map]
    set sZ' : P.obj.obj (op W'.left) := π.a.app (op W'.left) τ' with hsZ'def
    have hsZ'q : q.hom.app (op W'.left) sZ' = (W'.hom : (yoneda.obj T').obj (op W'.left)) := by
      calc q.hom.app (op W'.left) sZ' = (π.a ≫ q.hom).app (op W'.left) τ' := by
            rw [hsZ'def]
            simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
        _ = (yoneda.map g).app (op W'.left) τ' := by
            simp only [← hgmap]
            rfl
        _ = (W'.hom : (yoneda.obj T').obj (op W'.left)) := hτ'g
    haveI : Surjective W'.hom := by
      have himmSurj : Surjective imm := by
        haveI : TauCeti.AlgebraicGeometry.IsThickening imm :=
          TauCeti.AlgebraicGeometry.isThickening_of_isNilpotent_ker imm ⟨2, hi.2⟩
        infer_instance
      have hcomp : Surjective (sndZ ≫ imm) := by infer_instance
      have hw : c₀ ≫ W'.hom = sndZ ≫ imm := by
        rw [hc₀.w, hmk]
      rw [← hw] at hcomp
      haveI : Surjective (c₀ ≫ W'.hom) := hcomp
      exact Surjective.of_comp c₀ W'.hom
    have hmem_e : Sieve.generate (Presieve.singleton W'.hom) ∈ Scheme.fppfTopology T' :=
      Precoverage.generate_mem_toGrothendieck W'.hom.singleton_mem_fppfPrecoverage
    have hPfam : Presieve.IsSheafFor P.obj (Presieve.singleton W'.hom) :=
      (CategoryTheory.Presieve.isSheafFor_iff_generate _).mpr
        (hPsheaf (Sieve.generate (Presieve.singleton W'.hom)) hmem_e)
    set xfam : (Presieve.singleton W'.hom).FamilyOfElements P.obj := by
      intro Y f hf
      cases hf
      exact sZ' with hxfamdef
    have hxcompat : xfam.Compatible := by
      intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ comm
      cases h₁; cases h₂
      simp only [hxfamdef]
      have hnatW : yoneda.map (fst₂ ≫ τ') ≫ π.a = yoneda.map (snd₂ ≫ τ') ≫ π.a := by
        apply yonedaEquiv.injective
        exact hπτ
      have e₁ : yoneda.map (g₁ ≫ τ') =
          yoneda.map (pullback.lift g₁ g₂ comm) ≫ yoneda.map (fst₂ ≫ τ') := by
        calc yoneda.map (g₁ ≫ τ') = yoneda.map (pullback.lift g₁ g₂ comm ≫ fst₂ ≫ τ') :=
              congrArg yoneda.map (by
                rw [← Category.assoc, pullback.lift_fst])
          _ = yoneda.map (pullback.lift g₁ g₂ comm) ≫ yoneda.map (fst₂ ≫ τ') := by
              rw [yoneda.map_comp]
      have e₂ : yoneda.map (g₂ ≫ τ') =
          yoneda.map (pullback.lift g₁ g₂ comm) ≫ yoneda.map (snd₂ ≫ τ') := by
        calc yoneda.map (g₂ ≫ τ') = yoneda.map (pullback.lift g₁ g₂ comm ≫ snd₂ ≫ τ') :=
              congrArg yoneda.map (by
                rw [← Category.assoc, pullback.lift_snd])
          _ = yoneda.map (pullback.lift g₁ g₂ comm) ≫ yoneda.map (snd₂ ≫ τ') := by
              rw [yoneda.map_comp]
      have hnat' : yoneda.map (g₁ ≫ τ') ≫ π.a = yoneda.map (g₂ ≫ τ') ≫ π.a := by
        rw [e₁, e₂, Category.assoc, Category.assoc, hnatW]
      calc P.obj.map g₁.op sZ' = π.a.app (op Z) (g₁ ≫ τ') :=
            (NatTrans.naturality_apply π.a g₁.op τ').symm
        _ = π.a.app (op Z) (g₂ ≫ τ') := by
            have h := congrArg (fun φ : yoneda.obj Z ⟶ P.obj =>
              φ.app (op Z) (𝟙 Z)) hnat'
            simpa using h
        _ = P.obj.map g₂.op sZ' :=
            NatTrans.naturality_apply π.a g₂.op τ'
    set s' : P.obj.obj (op T') := hPfam.amalgamate xfam hxcompat with hs'def
    have hs' : P.obj.map W'.hom.op s' = sZ' := by
      have h := hPfam.valid_glue hxcompat W'.hom Presieve.singleton.mk
      rw [hs'def]
      exact h
    have hqsec : q.hom.app (op T') s' = (𝟙 T' : (yoneda.obj T').obj (op T')) := by
      have hyoneda : Presieve.IsSheaf Scheme.fppfTopology (yoneda.obj T') := by
        haveI : Scheme.fppfTopology.Subcanonical := inferInstance
        exact GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
      have hsep_y : Presieve.IsSeparatedFor (yoneda.obj T') (Presieve.singleton W'.hom) :=
        (CategoryTheory.Presieve.isSeparatedFor_iff_generate).mpr
          (hyoneda (Sieve.generate (Presieve.singleton W'.hom)) hmem_e).isSeparatedFor
      apply hsep_y.ext
      intro Y f hf
      cases hf
      calc (yoneda.obj T').map W'.hom.op (q.hom.app (op T') s')
          = q.hom.app (op W'.left) (P.obj.map W'.hom.op s') :=
            (NatTrans.naturality_apply q.hom W'.hom.op s').symm
        _ = W'.hom := by rw [hs', hsZ'q]
        _ = (yoneda.obj T').map W'.hom.op (𝟙 T' : (yoneda.obj T').obj (op T')) := by
            exact (Category.comp_id W'.hom).symm
    refine ⟨⟨s', hqsec⟩, ?_⟩
    have hsepZ : Presieve.IsSeparatedFor P.obj (Presieve.singleton sndZ) :=
      (CategoryTheory.Presieve.isSeparatedFor_iff_generate).mpr
        (hPsheaf (Sieve.generate (Presieve.singleton sndZ))
          (Precoverage.generate_mem_toGrothendieck
            sndZ.singleton_mem_fppfPrecoverage)).isSeparatedFor
    haveI : IsClosedImmersion isoZ.hom := by infer_instance
    have hkeriso : IsNilpotent (Scheme.Hom.ker isoZ.hom) := by
      have h1 : (Scheme.Hom.ker isoZ.hom) = ⊥ :=
        (AlgebraicGeometry.IsClosedImmersion.isIso_iff_ker_eq_bot).mp inferInstance
      exact ⟨1, by simp [h1]⟩
    have hc₀τ' : c₀ ≫ τ' = τ := by
      refine (hsec (h := g) isoZ.hom hkeriso (sndZ ≫ imm) σ₀Z (by
        rw [hσ₀Zdef, Category.assoc, hτg])).unique ?_ ⟨hτg, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [Category.assoc, hτ'g, hc₀.w, hmk]
      · rw [← Category.assoc, hiso_fst, hτ'res]
    apply hsepZ.ext
    intro Y f hf
    cases hf
    have hmc : P.obj.map (W'.hom.op ≫ c₀.op) = P.obj.map W'.hom.op ≫ P.obj.map c₀.op :=
      Functor.map_comp P.obj W'.hom.op c₀.op
    calc P.obj.map sndZ.op (P.obj.map imm.op s')
        = P.obj.map (sndZ ≫ imm).op s' := by
          rw [CategoryTheory.op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
      _ = P.obj.map (c₀ ≫ W'.hom).op s' := by
          simp only [hc₀.w, hmk]
          rfl
      _ = P.obj.map c₀.op (P.obj.map W'.hom.op s') := by
          rw [CategoryTheory.op_comp, hmc, ConcreteCategory.comp_apply]
          rfl
      _ = P.obj.map c₀.op sZ' := by rw [hs']
      _ = π.a.app (op Z) (c₀ ≫ τ') :=
          (NatTrans.naturality_apply π.a c₀.op τ').symm
      _ = π.a.app (op Z) τ := by rw [hc₀τ']
      _ = P.obj.map sndZ.op s₀.1 := by
          have h := congrArg (fun φ : yoneda.obj Z ⟶ P.obj =>
            φ.app (op Z) (𝟙 Z)) hZ.w
          simpa [hτdef, hs₀def, yonedaEquiv_symm_app_apply] using h
  refine ⟨?_, ?_⟩
  · intro s₁ s₂ h
    apply Subtype.ext
    exact huniq imm hi P q hq s₁.1 s₂.1 s₁.2 s₂.2 (congrArg Subtype.val h)
  · intro s₀
    obtain ⟨s', hs'⟩ := hexists s₀
    exact ⟨s', Subtype.ext hs'⟩

/-- The presheaf maps of a pullback square of algebraic spaces form a pullback square. -/
private theorem thickeningEtaleIsPullbackHom {P A B C : AlgSpace.{u}} {fst : P ⟶ A}
    {snd : P ⟶ B} {f : A ⟶ C} {g : B ⟶ C} (h : IsPullback fst snd f g) :
    IsPullback fst.hom snd.hom f.hom g.hom := by
  let Palg : AlgSpace.{u} := ⟨pullback f.hom g.hom,
    isAlgebraicSpace_pullback f.hom g.hom A.property B.property C.property⟩
  have hP : IsPullback (pullback.fst f.hom g.hom) (pullback.snd f.hom g.hom) f.hom g.hom :=
    IsPullback.of_hasPullback _ _
  have hPalg : IsPullback (ObjectProperty.homMk (pullback.fst f.hom g.hom) : Palg ⟶ A)
      (ObjectProperty.homMk (pullback.snd f.hom g.hom) : Palg ⟶ B) f g :=
    IsPullback.of_map AlgSpace.toPresheaf (by ext1; exact pullback.condition) hP
  let e : P ≅ Palg := h.isoIsPullback _ _ hPalg
  have he1 : e.hom.hom ≫ pullback.fst f.hom g.hom = fst.hom :=
    congrArg (fun k => k.hom) (h.isoIsPullback_hom_fst _ _ hPalg)
  have he2 : e.hom.hom ≫ pullback.snd f.hom g.hom = snd.hom :=
    congrArg (fun k => k.hom) (h.isoIsPullback_hom_snd _ _ hPalg)
  have hinv : e.inv.hom ≫ e.hom.hom = 𝟙 _ := congrArg (fun k => k.hom) e.inv_hom_id
  refine hP.of_iso (AlgSpace.toPresheaf.mapIso e.symm) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ?_ ?_ ?_ ?_
  · show pullback.fst f.hom g.hom ≫ 𝟙 _ = e.inv.hom ≫ fst.hom
    rw [Category.comp_id, ← he1, ← Category.assoc, hinv, Category.id_comp]
  · show pullback.snd f.hom g.hom ≫ 𝟙 _ = e.inv.hom ≫ snd.hom
    rw [Category.comp_id, ← he2, ← Category.assoc, hinv, Category.id_comp]
  · simp
  · simp

/-- A pullback square stays a pullback square after an isomorphism on the right column. -/
private theorem thickeningEtaleIsPullbackIso {P X Y Z X' : SchemePresheaf.{u}} {fst : P ⟶ X}
    {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback fst snd f g) (e : X ≅ X') :
    IsPullback (fst ≫ e.hom) snd (e.inv ≫ f) g :=
  h.of_iso (Iso.refl _) e (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp) (by simp)

/-- An étale morphism of algebraic spaces to a scheme is étale on some étale presentation. -/
private theorem thickeningEtaleHoldsViaSome {Z : AlgSpace.{u}} {T : Scheme.{u}}
    (q : Z ⟶ AlgSpace.ofScheme.obj T) (h : IsEtaleSpaceHom q) :
    HoldsViaSome @Etale q.hom := by
  have hhom : homOfStrongTrans (Pseudofunctor.ofPresheafMap q.hom) = q.hom := by
    ext c x
    rfl
  exact hhom ▸ holdsViaSome_homOfStrongTrans _ ((isEtaleSpaceHom_iff q).mp h)

/-- A morphism of schemes whose morphism of algebraic spaces is étale is étale. -/
private theorem thickeningEtaleSchemeEtale {A B : Scheme.{u}} (f : A ⟶ B)
    (g : AlgSpace.ofScheme.obj A ⟶ AlgSpace.ofScheme.obj B) (hg : g.hom = yoneda.map f)
    (h : IsEtaleSpaceHom g) : Etale f := by
  have hv := thickeningEtaleHoldsViaSome g h
  rw [hg] at hv
  exact (holdsViaSome_etale_iff_scheme_etale_component f).mp hv

/-- Sections over a square-zero thickening of a scheme, in Yoneda form: a section over the
small scheme of an étale-on-a-presentation map lifts uniquely to the big scheme. -/
private theorem thickeningEtaleSectionLift {T₀ T : Scheme.{u}} (i : T₀ ⟶ T)
    (hi : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening i)
    (P : AlgSpace.{u}) (qP : P ⟶ AlgSpace.ofScheme.obj T)
    (hq : HoldsViaSome @Etale qP.hom) (σ₀ : yoneda.obj T₀ ⟶ P.obj)
    (hσ₀ : σ₀ ≫ qP.hom = yoneda.map i) :
    ∃! σ : yoneda.obj T ⟶ P.obj, σ ≫ qP.hom = 𝟙 _ ∧ yoneda.map i ≫ σ = σ₀ := by
  have hbij := thickeningEtaleSectionBijective i hi P qP hq
  have key2 : ∀ x : P.obj.obj (op T),
      yonedaEquiv.symm (P.obj.map i.op x) = yoneda.map i ≫ yonedaEquiv.symm x :=
    fun x => yonedaEquiv_symm_map i.op x
  have key : ∀ σ : yoneda.obj T ⟶ P.obj,
      yonedaEquiv.symm (P.obj.map i.op (yonedaEquiv σ)) = yoneda.map i ≫ σ := fun σ => by
    rw [key2, Equiv.symm_apply_apply]
  have hsec : ∀ σ : yoneda.obj T ⟶ P.obj, σ ≫ qP.hom = 𝟙 _ →
      qP.hom.app (op T) (yonedaEquiv σ) = (𝟙 T : (yoneda.obj T).obj (op T)) := by
    intro σ hσ
    rw [← yonedaEquiv_comp, hσ]
    rfl
  have hs₀ : qP.hom.app (op T₀) (yonedaEquiv σ₀) = (i : (yoneda.obj T).obj (op T₀)) := by
    rw [← yonedaEquiv_comp, hσ₀]
    exact yonedaEquiv_yoneda_map i
  obtain ⟨s, hs⟩ := hbij.2 ⟨yonedaEquiv σ₀, hs₀⟩
  have hs' : P.obj.map i.op s.1 = yonedaEquiv σ₀ := congrArg Subtype.val hs
  refine ⟨yonedaEquiv.symm s.1, ⟨?_, ?_⟩, ?_⟩
  · apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, s.2]
    rfl
  · rw [← key2, hs', Equiv.symm_apply_apply]
  · rintro σ ⟨h1, h2⟩
    have hσs : (⟨yonedaEquiv σ, hsec σ h1⟩ : { s' : P.obj.obj (op T) //
        qP.hom.app (op T) s' = (𝟙 T : (yoneda.obj T).obj (op T)) }) = s := by
      apply hbij.1
      apply Subtype.ext
      show P.obj.map i.op (yonedaEquiv σ) = P.obj.map i.op s.1
      rw [hs']
      apply yonedaEquiv.symm.injective
      rw [key, h2, Equiv.symm_apply_apply]
    have hv : yonedaEquiv σ = s.1 := congrArg Subtype.val hσs
    rw [← hv, Equiv.symm_apply_apply]

/-- Maps from a square-zero thickening of a scheme lift uniquely along an étale morphism
of algebraic spaces, once the lift over the small scheme and the map to the target are
fixed. -/
private theorem thickeningEtaleLiftAlong {A Y : AlgSpace.{u}} (p : A ⟶ Y)
    (hp : IsEtaleSpaceHom p) {T₀ T : Scheme.{u}} (i : T₀ ⟶ T)
    (hi : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening i)
    (x : yoneda.obj T ⟶ Y.obj) (b : yoneda.obj T₀ ⟶ A.obj)
    (hb : b ≫ p.hom = yoneda.map i ≫ x) :
    ∃! a : yoneda.obj T ⟶ A.obj, a ≫ p.hom = x ∧ yoneda.map i ≫ a = b := by
  let ZAlg : AlgSpace.{u} := ⟨pullback x p.hom,
    isAlgebraicSpace_pullback x p.hom (IsAlgebraicSpace.yoneda_obj T) A.property Y.property⟩
  let qZ : ZAlg ⟶ AlgSpace.ofScheme.obj T := ObjectProperty.homMk (pullback.fst x p.hom)
  let sndZ : ZAlg ⟶ A := ObjectProperty.homMk (pullback.snd x p.hom)
  have hpb : IsPullback (pullback.fst x p.hom) (pullback.snd x p.hom) x p.hom :=
    IsPullback.of_hasPullback _ _
  have hqZEt : IsEtaleSpaceHom qZ :=
    isEtaleSpaceHom_of_isPullback_fst qZ sndZ (ObjectProperty.homMk x) p hpb hp
  have hqZ : HoldsViaSome @Etale qZ.hom := thickeningEtaleHoldsViaSome qZ hqZEt
  obtain ⟨σ, ⟨hσ1, hσ2⟩, hσu⟩ := thickeningEtaleSectionLift i hi ZAlg qZ hqZ
    (hpb.lift (yoneda.map i) b hb.symm) (hpb.lift_fst _ _ _)
  have hσ1' : σ ≫ pullback.fst x p.hom = 𝟙 _ := hσ1
  refine ⟨σ ≫ pullback.snd x p.hom, ⟨?_, ?_⟩, ?_⟩
  · rw [Category.assoc, ← hpb.w, ← Category.assoc, hσ1', Category.id_comp]
  · rw [← Category.assoc, hσ2, hpb.lift_snd]
  · rintro a ⟨ha1, ha2⟩
    have hlift : yoneda.map i ≫ hpb.lift (𝟙 _) a (by rw [Category.id_comp, ha1]) =
        hpb.lift (yoneda.map i) b hb.symm := by
      apply hpb.hom_ext
      · rw [Category.assoc, hpb.lift_fst, Category.comp_id, hpb.lift_fst]
      · rw [Category.assoc, hpb.lift_snd, hpb.lift_snd, ha2]
    have hl := hσu (hpb.lift (𝟙 _) a (by rw [Category.id_comp, ha1]))
      ⟨hpb.lift_fst _ _ _, hlift⟩
    rw [← hl, hpb.lift_snd]

/-- Transfer of an equivalence relation along a square-zero thickening: if `(t', s')` is a
pair of maps over `X'` whose base change to `X` is `(t, s)`, and `(t, s)` is an equivalence
relation on points with values in schemes, then so is `(t', s')`. -/
private theorem thickeningEtaleRelationLift {X X' : AlgSpace.{u}} (j : X ⟶ X')
    (hj : MorphismProperty.presheaf
      (@HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening) j.hom)
    {W R : SchemePresheaf.{u}} (t s : R ⟶ W) (w : W ⟶ X.obj) (hw : t ≫ w = s ≫ w)
    {W' R' : AlgSpace.{u}} (w' : W' ⟶ X') (t' s' : R' ⟶ W')
    (hw' : IsEtaleSpaceHom w') (ht' : IsEtaleSpaceHom t')
    (hts' : t'.hom ≫ w'.hom = s'.hom ≫ w'.hom)
    (cW : W ⟶ W'.obj) (cR : R ⟶ R'.obj)
    (hW : IsPullback cW w w'.hom j.hom)
    (hR : IsPullback cR (t ≫ w) (t'.hom ≫ w'.hom) j.hom)
    (ht : t ≫ cW = cR ≫ t'.hom) (hs : s ≫ cW = cR ≫ s'.hom)
    (hmono : ∀ (T : Scheme.{u}) (r₁ r₂ : yoneda.obj T ⟶ R),
      r₁ ≫ t = r₂ ≫ t → r₁ ≫ s = r₂ ≫ s → r₁ = r₂)
    (hequiv : ∀ T : Scheme.{u},
      Equivalence (fun a b : yoneda.obj T ⟶ W => ∃ r, r ≫ t = a ∧ r ≫ s = b)) :
    (∀ (T : Scheme.{u}) (r₁ r₂ : yoneda.obj T ⟶ R'.obj),
      r₁ ≫ t'.hom = r₂ ≫ t'.hom → r₁ ≫ s'.hom = r₂ ≫ s'.hom → r₁ = r₂) ∧
    (∀ T : Scheme.{u},
      Equivalence (fun a b : yoneda.obj T ⟶ W'.obj =>
        ∃ r, r ≫ t'.hom = a ∧ r ≫ s'.hom = b)) := by
  -- Comparison of the two relations over one thickening `T₀ → T`.
  have hrel : ∀ {T₀ T : Scheme.{u}} (i : T₀ ⟶ T),
      HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening i →
      ∀ (x : yoneda.obj T ⟶ X'.obj) (f₀ : yoneda.obj T₀ ⟶ X.obj),
      f₀ ≫ j.hom = yoneda.map i ≫ x →
      ∀ (a b : yoneda.obj T ⟶ W'.obj) (a₀ b₀ : yoneda.obj T₀ ⟶ W),
      a ≫ w'.hom = x → b ≫ w'.hom = x →
      a₀ ≫ cW = yoneda.map i ≫ a → a₀ ≫ w = f₀ →
      b₀ ≫ cW = yoneda.map i ≫ b → b₀ ≫ w = f₀ →
      ((∃ r, r ≫ t'.hom = a ∧ r ≫ s'.hom = b) ↔ ∃ ρ, ρ ≫ t = a₀ ∧ ρ ≫ s = b₀) := by
    intro T₀ T i hi x f₀ hf₀ a b a₀ b₀ hax hbx ha₀ ha₀w hb₀ hb₀w
    constructor
    · rintro ⟨r, hr1, hr2⟩
      have hlw : (yoneda.map i ≫ r) ≫ t'.hom ≫ w'.hom = f₀ ≫ j.hom := by
        rw [hf₀, Category.assoc, ← Category.assoc r, hr1, hax]
      obtain ⟨ρ, hρc, hρw⟩ : ∃ ρ, ρ ≫ cR = yoneda.map i ≫ r ∧ ρ ≫ t ≫ w = f₀ :=
        ⟨hR.lift _ _ hlw, hR.lift_fst _ _ _, hR.lift_snd _ _ _⟩
      refine ⟨ρ, ?_, ?_⟩
      · apply hW.hom_ext
        · rw [Category.assoc, ht, ← Category.assoc, hρc, Category.assoc, hr1, ha₀]
        · rw [Category.assoc, hρw, ha₀w]
      · apply hW.hom_ext
        · rw [Category.assoc, hs, ← Category.assoc, hρc, Category.assoc, hr2, hb₀]
        · rw [Category.assoc, ← hw, hρw, hb₀w]
    · rintro ⟨ρ, hρ1, hρ2⟩
      obtain ⟨r, ⟨hr1, hr2⟩, -⟩ := thickeningEtaleLiftAlong t' ht' i hi a (ρ ≫ cR)
        (by rw [Category.assoc, ← ht, ← Category.assoc, hρ1, ha₀])
      obtain ⟨c, -, hcu⟩ := thickeningEtaleLiftAlong w' hw' i hi x (yoneda.map i ≫ b)
        (by rw [Category.assoc, hbx])
      refine ⟨r, hr1, ?_⟩
      have h1 : r ≫ s'.hom = c := hcu _ ⟨by
          rw [Category.assoc, ← hts', ← Category.assoc, hr1, hax], by
          rw [← Category.assoc, hr2, Category.assoc, ← hs, ← Category.assoc, hρ2, hb₀]⟩
      have h2 : b = c := hcu _ ⟨hbx, rfl⟩
      rw [h1, h2]
  -- Joint injectivity over one thickening.
  have hmono' : ∀ {T₀ T : Scheme.{u}} (i : T₀ ⟶ T),
      HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening i →
      ∀ (x : yoneda.obj T ⟶ X'.obj) (f₀ : yoneda.obj T₀ ⟶ X.obj),
      f₀ ≫ j.hom = yoneda.map i ≫ x →
      ∀ r₁ r₂ : yoneda.obj T ⟶ R'.obj, r₁ ≫ t'.hom ≫ w'.hom = x →
      r₁ ≫ t'.hom = r₂ ≫ t'.hom → r₁ ≫ s'.hom = r₂ ≫ s'.hom → r₁ = r₂ := by
    intro T₀ T i hi x f₀ hf₀ r₁ r₂ hx h1 h2
    have hx₂ : r₂ ≫ t'.hom ≫ w'.hom = x := by
      rw [← Category.assoc, ← h1, Category.assoc, hx]
    have hl : ∀ r : yoneda.obj T ⟶ R'.obj, r ≫ t'.hom ≫ w'.hom = x →
        (yoneda.map i ≫ r) ≫ t'.hom ≫ w'.hom = f₀ ≫ j.hom := by
      intro r hr
      rw [Category.assoc, hr, hf₀]
    obtain ⟨ρ₁, hρ₁c, hρ₁w⟩ : ∃ ρ, ρ ≫ cR = yoneda.map i ≫ r₁ ∧ ρ ≫ t ≫ w = f₀ :=
      ⟨hR.lift _ _ (hl r₁ hx), hR.lift_fst _ _ _, hR.lift_snd _ _ _⟩
    obtain ⟨ρ₂, hρ₂c, hρ₂w⟩ : ∃ ρ, ρ ≫ cR = yoneda.map i ≫ r₂ ∧ ρ ≫ t ≫ w = f₀ :=
      ⟨hR.lift _ _ (hl r₂ hx₂), hR.lift_fst _ _ _, hR.lift_snd _ _ _⟩
    have hρt : ρ₁ ≫ t = ρ₂ ≫ t := by
      apply hW.hom_ext
      · rw [Category.assoc, Category.assoc, ht, ← Category.assoc ρ₁, ← Category.assoc ρ₂,
          hρ₁c, hρ₂c, Category.assoc, Category.assoc, h1]
      · rw [Category.assoc, Category.assoc, hρ₁w, hρ₂w]
    have hρs : ρ₁ ≫ s = ρ₂ ≫ s := by
      apply hW.hom_ext
      · rw [Category.assoc, Category.assoc, hs, ← Category.assoc ρ₁, ← Category.assoc ρ₂,
          hρ₁c, hρ₂c, Category.assoc, Category.assoc, h2]
      · rw [Category.assoc, Category.assoc, ← hw, hρ₁w, hρ₂w]
    have hρ : ρ₁ = ρ₂ := hmono T₀ ρ₁ ρ₂ hρt hρs
    obtain ⟨c, -, hcu⟩ := thickeningEtaleLiftAlong t' ht' i hi (r₁ ≫ t'.hom)
      (yoneda.map i ≫ r₁) (Category.assoc _ _ _)
    have e1 : r₁ = c := hcu r₁ ⟨rfl, rfl⟩
    have e2 : r₂ = c := hcu r₂ ⟨h1.symm, by rw [← hρ₂c, ← hρ, hρ₁c]⟩
    rw [e1, e2]
  -- Restrictions of maps to the small scheme.
  have hres : ∀ {T₀ T : Scheme.{u}} (i : T₀ ⟶ T) (x : yoneda.obj T ⟶ X'.obj)
      (f₀ : yoneda.obj T₀ ⟶ X.obj), f₀ ≫ j.hom = yoneda.map i ≫ x →
      ∀ a : yoneda.obj T ⟶ W'.obj, a ≫ w'.hom = x →
      ∃ a₀ : yoneda.obj T₀ ⟶ W, a₀ ≫ cW = yoneda.map i ≫ a ∧ a₀ ≫ w = f₀ := by
    intro T₀ T i x f₀ hf₀ a hax
    have hl : (yoneda.map i ≫ a) ≫ w'.hom = f₀ ≫ j.hom := by
      rw [Category.assoc, hax, hf₀]
    exact ⟨hW.lift _ _ hl, hW.lift_fst _ _ _, hW.lift_snd _ _ _⟩
  have hrelw : ∀ {T : Scheme.{u}} {a b : yoneda.obj T ⟶ W'.obj} (r : yoneda.obj T ⟶ R'.obj),
      r ≫ t'.hom = a → r ≫ s'.hom = b → b ≫ w'.hom = a ≫ w'.hom := by
    intro T a b r hr1 hr2
    rw [← hr1, ← hr2, Category.assoc, Category.assoc, hts']
  refine ⟨fun T r₁ r₂ h1 h2 => hmono' (hj.1.snd (r₁ ≫ t'.hom ≫ w'.hom))
      (hj.property_snd _) _ (hj.1.fst _) (hj.1.isPullback _).w r₁ r₂ rfl h1 h2,
    fun T => ⟨fun a => ?_, fun {a b} hab => ?_, fun {a b c} hab hbc => ?_⟩⟩
  · obtain ⟨a₀, ha₀, ha₀w⟩ := hres (hj.1.snd (a ≫ w'.hom)) _ (hj.1.fst _)
      (hj.1.isPullback _).w a rfl
    exact (hrel (hj.1.snd (a ≫ w'.hom)) (hj.property_snd _) _ (hj.1.fst _)
      (hj.1.isPullback _).w a a a₀ a₀ rfl rfl ha₀ ha₀w ha₀ ha₀w).2 ((hequiv _).refl a₀)
  · obtain ⟨r, hr1, hr2⟩ := hab
    have hbx := hrelw r hr1 hr2
    obtain ⟨a₀, ha₀, ha₀w⟩ := hres (hj.1.snd (a ≫ w'.hom)) _ (hj.1.fst _)
      (hj.1.isPullback _).w a rfl
    obtain ⟨b₀, hb₀, hb₀w⟩ := hres (hj.1.snd (a ≫ w'.hom)) _ (hj.1.fst _)
      (hj.1.isPullback _).w b hbx
    have H1 := hrel (hj.1.snd (a ≫ w'.hom)) (hj.property_snd _) _ (hj.1.fst _)
      (hj.1.isPullback _).w a b a₀ b₀ rfl hbx ha₀ ha₀w hb₀ hb₀w
    have H2 := hrel (hj.1.snd (a ≫ w'.hom)) (hj.property_snd _) _ (hj.1.fst _)
      (hj.1.isPullback _).w b a b₀ a₀ hbx rfl hb₀ hb₀w ha₀ ha₀w
    exact H2.2 ((hequiv _).symm (H1.1 ⟨r, hr1, hr2⟩))
  · obtain ⟨r, hr1, hr2⟩ := hab
    obtain ⟨r', hr1', hr2'⟩ := hbc
    have hbx := hrelw r hr1 hr2
    have hcx : c ≫ w'.hom = a ≫ w'.hom := (hrelw r' hr1' hr2').trans hbx
    obtain ⟨a₀, ha₀, ha₀w⟩ := hres (hj.1.snd (a ≫ w'.hom)) _ (hj.1.fst _)
      (hj.1.isPullback _).w a rfl
    obtain ⟨b₀, hb₀, hb₀w⟩ := hres (hj.1.snd (a ≫ w'.hom)) _ (hj.1.fst _)
      (hj.1.isPullback _).w b hbx
    obtain ⟨c₀, hc₀, hc₀w⟩ := hres (hj.1.snd (a ≫ w'.hom)) _ (hj.1.fst _)
      (hj.1.isPullback _).w c hcx
    have Hab := hrel (hj.1.snd (a ≫ w'.hom)) (hj.property_snd _) _ (hj.1.fst _)
      (hj.1.isPullback _).w a b a₀ b₀ rfl hbx ha₀ ha₀w hb₀ hb₀w
    have Hbc := hrel (hj.1.snd (a ≫ w'.hom)) (hj.property_snd _) _ (hj.1.fst _)
      (hj.1.isPullback _).w b c b₀ c₀ hbx hcx hb₀ hb₀w hc₀ hc₀w
    have Hac := hrel (hj.1.snd (a ≫ w'.hom)) (hj.property_snd _) _ (hj.1.fst _)
      (hj.1.isPullback _).w a c a₀ c₀ rfl hcx ha₀ ha₀w hc₀ hc₀w
    exact Hac.2 ((hequiv _).trans (Hab.1 ⟨r, hr1, hr2⟩) (Hbc.1 ⟨r', hr1', hr2'⟩))

/-- An internal equivalence relation of schemes, read on maps from schemes through the
Yoneda embedding. -/
private theorem thickeningEtaleIsEquivalenceRelation_iff {R W : Scheme.{u}} (p₁ p₂ : R ⟶ W) :
    IsEquivalenceRelation p₁ p₂ ↔
      (∀ (T : Scheme.{u}) (r₁ r₂ : yoneda.obj T ⟶ yoneda.obj R),
        r₁ ≫ yoneda.map p₁ = r₂ ≫ yoneda.map p₁ →
          r₁ ≫ yoneda.map p₂ = r₂ ≫ yoneda.map p₂ → r₁ = r₂) ∧
      (∀ T : Scheme.{u}, Equivalence (fun a b : yoneda.obj T ⟶ yoneda.obj W =>
        ∃ r, r ≫ yoneda.map p₁ = a ∧ r ≫ yoneda.map p₂ = b)) := by
  rw [TauCeti.CategoryTheory.isEquivalenceRelation_iff]
  have hiff : ∀ (T : Scheme.{u}) (a b : T ⟶ W),
      TauCeti.CategoryTheory.Rel.ofPairHom p₁ p₂ T a b ↔
        ∃ r, r ≫ yoneda.map p₁ = yoneda.map a ∧ r ≫ yoneda.map p₂ = yoneda.map b := by
    intro T a b
    rw [TauCeti.CategoryTheory.Rel.ofPairHom_iff]
    constructor
    · rintro ⟨r, h1, h2⟩
      exact ⟨yoneda.map r, by rw [← CategoryTheory.Functor.map_comp, h1],
        by rw [← CategoryTheory.Functor.map_comp, h2]⟩
    · rintro ⟨r, h1, h2⟩
      refine ⟨yoneda.preimage r, yoneda.map_injective ?_, yoneda.map_injective ?_⟩
      · rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_preimage, h1]
      · rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_preimage, h2]
  have hsurj : ∀ {A B : Scheme.{u}} (a : yoneda.obj A ⟶ yoneda.obj B),
      ∃ a' : A ⟶ B, yoneda.map a' = a := fun a => ⟨yoneda.preimage a, yoneda.map_preimage a⟩
  constructor
  · rintro ⟨hm, he⟩
    refine ⟨fun T r₁ r₂ h1 h2 => ?_, fun T => ⟨fun a => ?_, fun {a b} hab => ?_,
      fun {a b c} hab hbc => ?_⟩⟩
    · obtain ⟨r₁', rfl⟩ := hsurj r₁
      obtain ⟨r₂', rfl⟩ := hsurj r₂
      exact congrArg yoneda.map (hm.right_cancellation r₁' r₂'
        (yoneda.map_injective (by
          rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]; exact h1))
        (yoneda.map_injective (by
          rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]; exact h2)))
    · obtain ⟨a', rfl⟩ := hsurj a
      exact (hiff T a' a').1 ((he T).refl a')
    · obtain ⟨a', rfl⟩ := hsurj a
      obtain ⟨b', rfl⟩ := hsurj b
      exact (hiff T b' a').1 ((he T).symm ((hiff T a' b').2 hab))
    · obtain ⟨a', rfl⟩ := hsurj a
      obtain ⟨b', rfl⟩ := hsurj b
      obtain ⟨c', rfl⟩ := hsurj c
      exact (hiff T a' c').1 ((he T).trans ((hiff T a' b').2 hab) ((hiff T b' c').2 hbc))
  · rintro ⟨hm, he⟩
    refine ⟨⟨fun Y f g h1 h2 => yoneda.map_injective (hm Y _ _ ?_ ?_)⟩, fun T =>
      ⟨fun a => (hiff T a a).2 ((he T).refl _),
        fun {a b} hab => (hiff T b a).2 ((he T).symm ((hiff T a b).1 hab)),
        fun {a b c} hab hbc =>
          (hiff T a c).2 ((he T).trans ((hiff T a b).1 hab) ((hiff T b c).1 hbc))⟩⟩
    · rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, h1]
    · rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, h2]

/-- An étale morphism of algebraic spaces whose source has an étale atlas `q` is étale
over the target exactly as tested on base changes: here, a morphism `u : Q ⟶ X'` whose
composite with an étale atlas `q` of `Q` is étale is itself étale. -/
private theorem thickeningEtaleOfAtlasComp {W : Scheme.{u}} {Q X' : AlgSpace.{u}}
    (q : AlgSpace.ofScheme.obj W ⟶ Q) (hq : EtaleAtlas q.hom) (u : Q ⟶ X')
    (hqu : IsEtaleSpaceHom (q ≫ u)) : IsEtaleSpaceHom u := by
  refine isEtaleSpaceHom_of_isPullback u fun T τ => ?_
  refine ⟨pullback u.hom τ, isAlgebraicSpace_pullback u.hom τ Q.property
    (IsAlgebraicSpace.yoneda_obj T) X'.property, pullback.fst _ _, pullback.snd _ _,
    IsPullback.of_hasPullback _ _, ?_⟩
  let w' : AlgSpace.ofScheme.obj W ⟶ X' := q ≫ u
  have hw'h : q.hom ≫ u.hom = w'.hom := rfl
  let ZAlg : AlgSpace.{u} := ⟨pullback w'.hom τ, isAlgebraicSpace_pullback w'.hom τ
    (IsAlgebraicSpace.yoneda_obj W) (IsAlgebraicSpace.yoneda_obj T) X'.property⟩
  let qZ : ZAlg ⟶ AlgSpace.ofScheme.obj T := ObjectProperty.homMk (pullback.snd w'.hom τ)
  let fZ : ZAlg ⟶ AlgSpace.ofScheme.obj W := ObjectProperty.homMk (pullback.fst w'.hom τ)
  have hqZEt : IsEtaleSpaceHom qZ :=
    isEtaleSpaceHom_of_isPullback_fst qZ fZ (ObjectProperty.homMk τ) w'
      (IsPullback.of_hasPullback w'.hom τ).flip hqu
  have hqZ : HoldsViaSome @Etale qZ.hom := thickeningEtaleHoldsViaSome qZ hqZEt
  obtain ⟨πZ, hπZ⟩ := (holdsViaSome_iff_exists qZ.hom).mp hqZ
  have hm : (pullback.fst w'.hom τ ≫ q.hom) ≫ u.hom = pullback.snd w'.hom τ ≫ τ := by
    rw [Category.assoc, hw'h, pullback.condition]
  let m : pullback w'.hom τ ⟶ pullback u.hom τ :=
    pullback.lift (pullback.fst w'.hom τ ≫ q.hom) (pullback.snd w'.hom τ) hm
  have hm_fst : m ≫ pullback.fst u.hom τ = pullback.fst w'.hom τ ≫ q.hom :=
    pullback.lift_fst _ _ _
  have hm_snd : m ≫ pullback.snd u.hom τ = pullback.snd w'.hom τ :=
    pullback.lift_snd _ _ _
  have hmsq : IsPullback (pullback.fst w'.hom τ) m q.hom (pullback.fst u.hom τ) := by
    apply IsPullback.of_bot (v₂₁ := pullback.snd u.hom τ) (v₂₂ := u.hom) (h₃₁ := τ)
    · rw [hm_snd, hw'h]
      exact IsPullback.of_hasPullback _ _
    · exact hm_fst.symm
    · exact IsPullback.of_hasPullback _ _
  have : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange _
  have : (MorphismProperty.presheaf @Surjective.{u}).IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange _
  have hEtc : MorphismProperty.IsStableUnderComposition (@Etale.{u}) :=
    ⟨fun f g hf hg => by
      haveI := hf
      haveI := hg
      infer_instance⟩
  have hSuc : MorphismProperty.IsStableUnderComposition (@Surjective.{u}) :=
    ⟨fun f g hf hg => by
      haveI := hf
      haveI := hg
      infer_instance⟩
  have : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderComposition :=
    MorphismProperty.relative_isStableUnderComposition _
  have : (MorphismProperty.presheaf @Surjective.{u}).IsStableUnderComposition :=
    MorphismProperty.relative_isStableUnderComposition _
  have hmet : MorphismProperty.presheaf @Etale m :=
    (MorphismProperty.presheaf @Etale.{u}).of_isPullback hmsq hq.etale
  have hmsurj : MorphismProperty.presheaf @Surjective m :=
    (MorphismProperty.presheaf @Surjective.{u}).of_isPullback hmsq hq.surjective
  have hA : EtaleAtlas (πZ.a ≫ m) :=
    ⟨MorphismProperty.comp_mem _ _ _ πZ.isEtaleAtlas.etale hmet,
      MorphismProperty.comp_mem _ _ _ πZ.isEtaleAtlas.surjective hmsurj⟩
  refine (holdsViaSome_iff_exists _).mpr ⟨⟨πZ.U, πZ.a ≫ m, hA⟩, ?_⟩
  have hcomp : (πZ.a ≫ m) ≫ pullback.snd u.hom τ = πZ.a ≫ qZ.hom := by
    show (πZ.a ≫ m) ≫ pullback.snd u.hom τ = πZ.a ≫ pullback.snd w'.hom τ
    rw [Category.assoc, hm_snd]
  show Etale (yoneda.preimage ((πZ.a ≫ m) ≫ pullback.snd u.hom τ))
  rw [hcomp]
  exact hπZ

/-- **Lifting étale objects along a square-zero thickening.** Let `j : X ⟶ X'` be a
morphism of algebraic spaces representable by square-zero thickenings of schemes. Every
algebraic space `V` étale over `X` is the base change along `j` of an algebraic space `U`
étale over `X'`: there is a morphism `V ⟶ U` making the square with the structure maps
and `j` Cartesian. -/
theorem thickeningEtaleLiftObject {X X' : AlgSpace.{u}} (j : X ⟶ X')
    (hj : MorphismProperty.presheaf
      (@HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening) j.hom)
    (V : AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor) :
    ∃ (U : AlgebraicSpaceEtaleObject (ofAlgSpace X').toSchPseudofunctor)
      (a : V.V.obj ⟶ U.V.obj),
      IsPullback a (homOfStrongTrans (X := V.V.obj) (Y := X.obj) V.v)
        (homOfStrongTrans (X := U.V.obj) (Y := X'.obj) U.v) j.hom := by
  have hhom : ∀ {A B : SchemePresheaf.{u}} (α : A ⟶ B),
      homOfStrongTrans (ofPresheafHom α) = α := by
    intro A B α
    ext c x
    rfl
  -- Small identities over plain variables, applied below up to definitional unfolding.
  have pbEq : ∀ {P A B C : SchemePresheaf.{u}} {fst fst' : P ⟶ A} {snd snd' : P ⟶ B}
      {f f' : A ⟶ C} {g g' : B ⟶ C}, IsPullback fst snd f g → fst = fst' → snd = snd' →
      f = f' → g = g' → IsPullback fst' snd' f' g' := by
    intro P A B C fst fst' snd snd' f f' g g' h h1 h2 h3 h4
    subst h1 h2 h3 h4
    exact h
  have sqIso : ∀ {A B C D D' E : SchemePresheaf.{u}} {x : A ⟶ B} {y : B ⟶ C} {z : A ⟶ D}
      {φ : D ⟶ C} {e : C ⟶ E} {h : D ⟶ D'} {hi : D' ⟶ D},
      x ≫ y = z ≫ φ → h ≫ hi = 𝟙 D → x ≫ y ≫ e = (z ≫ h) ≫ hi ≫ φ ≫ e := by
    intro A B C D D' E x y z φ e h hi H Hi
    calc x ≫ y ≫ e = (x ≫ y) ≫ e := (Category.assoc _ _ _).symm
      _ = (z ≫ φ) ≫ e := by rw [H]
      _ = (z ≫ h) ≫ hi ≫ φ ≫ e := by
        rw [Category.assoc, Category.assoc, ← Category.assoc h, Hi, Category.id_comp]
  have kerAux : ∀ {A B C D E : SchemePresheaf.{u}} {a b : A ⟶ B} {c : B ⟶ C} {r : A ⟶ D}
      {a' b' : D ⟶ C} {q : C ⟶ E}, a ≫ c = r ≫ a' → b ≫ c = r ≫ b' → a' ≫ q = b' ≫ q →
      a ≫ c ≫ q = b ≫ c ≫ q := by
    intro A B C D E a b c r a' b' q ha hb hq
    calc a ≫ c ≫ q = (a ≫ c) ≫ q := (Category.assoc _ _ _).symm
      _ = (r ≫ a') ≫ q := by rw [ha]
      _ = r ≫ b' ≫ q := by rw [Category.assoc, hq]
      _ = (b ≫ c) ≫ q := by rw [hb, Category.assoc]
      _ = b ≫ c ≫ q := Category.assoc _ _ _
  have assocAux : ∀ {A B C D : SchemePresheaf.{u}} {a b : A ⟶ B} {p : B ⟶ C} {q : C ⟶ D}
      {m : B ⟶ D}, p ≫ q = m → a ≫ m = b ≫ m → (a ≫ p) ≫ q = (b ≫ p) ≫ q := by
    intro A B C D a b p q m hp h
    rw [Category.assoc, Category.assoc, hp, h]
  set vV : V.V.obj ⟶ X.obj := homOfStrongTrans (X := V.V.obj) (Y := X.obj) V.v with hvVdef
  have hvVet : IsEtaleSpaceHom (⟨vV⟩ : V.V ⟶ X) := thickeningEtaleSpaceHom_v V
  -- An étale atlas of `V` and its kernel pair.
  obtain ⟨W, π, hπ⟩ := V.V.property.exists_etaleAtlas
  obtain ⟨R, s, t, hEq, hpbR, hsSurj⟩ : ∃ (R : Scheme.{u}) (s t : R ⟶ W), EtaleEquivRel s t ∧
      IsPullback (yoneda.map t) (yoneda.map s) π π ∧ Surjective s :=
    ⟨_, _, _, EtaleEquivRel.of_etaleAtlas hπ, hπ.relativelyRepresentable.isPullback' π,
      hπ.surjective_snd π⟩
  haveI : Etale s := hEq.etale_s
  haveI : Surjective s := hsSurj
  have hπR : EtaleAtlas (yoneda.map s ≫ π) := hπ.yoneda_map_comp s
  have hWet : IsEtaleSpaceHom
      (ObjectProperty.homMk (π ≫ vV) : AlgSpace.ofScheme.obj W ⟶ X) :=
    isEtaleSpaceHom_comp (ObjectProperty.homMk π : AlgSpace.ofScheme.obj W ⟶ V.V) ⟨vV⟩
      (isEtaleSpaceHom_of_etaleAtlas _ hπ) hvVet
  have hRet : IsEtaleSpaceHom
      (ObjectProperty.homMk ((yoneda.map s ≫ π) ≫ vV) : AlgSpace.ofScheme.obj R ⟶ X) :=
    isEtaleSpaceHom_comp
      (ObjectProperty.homMk (yoneda.map s ≫ π) : AlgSpace.ofScheme.obj R ⟶ V.V) ⟨vV⟩
      (isEtaleSpaceHom_of_etaleAtlas _ hπR) hvVet
  have hw : yoneda.map t ≫ π ≫ vV = yoneda.map s ≫ π ≫ vV := by
    rw [← Category.assoc, hpbR.w, Category.assoc]
  have e0 : yoneda.map s ≫ π ≫ vV = (yoneda.map s ≫ π) ≫ vV := (Category.assoc _ _ _).symm
  have e1 : yoneda.map t ≫ π ≫ vV = (yoneda.map s ≫ π) ≫ vV := hw.trans e0
  -- The two charts over `X` and the two arrows between them.
  let CW : Charts X := ⟨⟨AlgSpace.ofScheme.obj W, ofPresheafHom (π ≫ vV),
    (isEtaleSpaceHom_iff _).mp hWet⟩, W, Iso.refl _⟩
  let CR : Charts X := ⟨⟨AlgSpace.ofScheme.obj R, ofPresheafHom ((yoneda.map s ≫ π) ≫ vV),
    (isEtaleSpaceHom_iff _).mp hRet⟩, R, Iso.refl _⟩
  have hvCW : homOfStrongTrans CW.object.v = π ≫ vV := hhom _
  have hvCR : homOfStrongTrans CR.object.v = (yoneda.map s ≫ π) ≫ vV := hhom _
  have hMk : ∀ {Z : AlgSpace.{u}} {A D : Charts Z}
      (k : A.object.V.obj ⟶ D.object.V.obj),
      k ≫ homOfStrongTrans D.object.v = homOfStrongTrans A.object.v →
        ∃ f : A ⟶ D, f.hom.φ.hom = k := by
    intro Z A D k hk
    refine ⟨InducedCategory.homMk ⟨ObjectProperty.homMk k, eqToIso ?_⟩, rfl⟩
    apply strongTrans_eq_of_pt
    intro T x
    have hpt : (homOfStrongTrans A.object.v).app (Opposite.op T)
        (Pseudofunctor.ofPresheaf.objEquiv (Opposite.op T) x) =
        (k ≫ homOfStrongTrans D.object.v).app (Opposite.op T)
        (Pseudofunctor.ofPresheaf.objEquiv (Opposite.op T) x) := by rw [hk]
    exact hpt
  obtain ⟨sC, hsC⟩ := hMk (A := CR) (D := CW) (yoneda.map s)
    (by rw [hvCW, hvCR]; exact e0)
  obtain ⟨tC, htC⟩ := hMk (A := CR) (D := CW) (yoneda.map t)
    (by rw [hvCW, hvCR]; exact e1)
  -- Lift the charts and arrows to `X'`.
  obtain ⟨e, v, v', c, hv, hv', hc, -, -⟩ :=
    exists_algebraic_space_etale_nilpotent_thickening_lift j
      (thickeningEtaleNilpotentPresheaf j hj)
  let CW' := e.functor.obj CW
  let CR' := e.functor.obj CR
  let φt : CR'.object.V ⟶ CW'.object.V := (e.functor.map tC).hom.φ
  let φs : CR'.object.V ⟶ CW'.object.V := (e.functor.map sC).hom.φ
  have hct : yoneda.map t ≫ (c.app CW).hom = (c.app CR).hom ≫ φt.hom := by
    rw [← htC]
    exact congrArg (fun k => k.hom) (c.naturality tC)
  have hcs : yoneda.map s ≫ (c.app CW).hom = (c.app CR).hom ≫ φs.hom := by
    rw [← hsC]
    exact congrArg (fun k => k.hom) (c.naturality sC)
  have hφtv : φt.hom ≫ homOfStrongTrans CW'.object.v = homOfStrongTrans CR'.object.v :=
    etaleSiteHom_φ_hom_comp _
  have hφsv : φs.hom ≫ homOfStrongTrans CW'.object.v = homOfStrongTrans CR'.object.v :=
    etaleSiteHom_φ_hom_comp _
  have hvW' := thickeningEtaleSpaceHom_v CW'.object
  have hvR' := thickeningEtaleSpaceHom_v CR'.object
  have hφtet : IsEtaleSpaceHom φt := by
    refine isEtaleSpaceHom_of_comp φt ⟨homOfStrongTrans CW'.object.v⟩ hvW' ?_
    have : φt ≫ (⟨homOfStrongTrans CW'.object.v⟩ : CW'.object.V ⟶ X') =
        ⟨homOfStrongTrans CR'.object.v⟩ := ObjectProperty.hom_ext _ hφtv
    rw [this]
    exact hvR'
  have hφset : IsEtaleSpaceHom φs := by
    refine isEtaleSpaceHom_of_comp φs ⟨homOfStrongTrans CW'.object.v⟩ hvW' ?_
    have : φs ≫ (⟨homOfStrongTrans CW'.object.v⟩ : CW'.object.V ⟶ X') =
        ⟨homOfStrongTrans CR'.object.v⟩ := ObjectProperty.hom_ext _ hφsv
    rw [this]
    exact hvR'
  -- Scheme models of the lifted charts.
  let iW := CW'.chart
  let iR := CR'.chart
  have hiW : iW.hom.hom ≫ iW.inv.hom = 𝟙 _ := congrArg (fun k => k.hom) iW.hom_inv_id
  have hiR : iR.hom.hom ≫ iR.inv.hom = 𝟙 _ := congrArg (fun k => k.hom) iR.hom_inv_id
  let w'A : AlgSpace.ofScheme.obj CW'.U ⟶ X' := iW.inv ≫ ⟨homOfStrongTrans CW'.object.v⟩
  let t'A : AlgSpace.ofScheme.obj CR'.U ⟶ AlgSpace.ofScheme.obj CW'.U := iR.inv ≫ φt ≫ iW.hom
  let s'A : AlgSpace.ofScheme.obj CR'.U ⟶ AlgSpace.ofScheme.obj CW'.U := iR.inv ≫ φs ≫ iW.hom
  have hw'A : IsEtaleSpaceHom w'A :=
    isEtaleSpaceHom_comp _ _ (iso_isEtaleSpaceHom iW.symm) hvW'
  have ht'A : IsEtaleSpaceHom t'A :=
    isEtaleSpaceHom_comp _ _ (iso_isEtaleSpaceHom iR.symm)
      (isEtaleSpaceHom_comp _ _ hφtet (iso_isEtaleSpaceHom iW))
  have hs'A : IsEtaleSpaceHom s'A :=
    isEtaleSpaceHom_comp _ _ (iso_isEtaleSpaceHom iR.symm)
      (isEtaleSpaceHom_comp _ _ hφset (iso_isEtaleSpaceHom iW))
  have ht'w : t'A.hom ≫ w'A.hom = iR.inv.hom ≫ homOfStrongTrans CR'.object.v := by
    show (iR.inv.hom ≫ φt.hom ≫ iW.hom.hom) ≫ iW.inv.hom ≫ homOfStrongTrans CW'.object.v = _
    rw [Category.assoc, Category.assoc, ← Category.assoc iW.hom.hom, hiW, Category.id_comp,
      hφtv]
  have hs'w : s'A.hom ≫ w'A.hom = iR.inv.hom ≫ homOfStrongTrans CR'.object.v := by
    show (iR.inv.hom ≫ φs.hom ≫ iW.hom.hom) ≫ iW.inv.hom ≫ homOfStrongTrans CW'.object.v = _
    rw [Category.assoc, Category.assoc, ← Category.assoc iW.hom.hom, hiW, Category.id_comp,
      hφsv]
  have hts' : t'A.hom ≫ w'A.hom = s'A.hom ≫ w'A.hom := ht'w.trans hs'w.symm
  let t'₀ : CR'.U ⟶ CW'.U :=
    yoneda.preimage (t'A.hom : yoneda.obj CR'.U ⟶ yoneda.obj CW'.U)
  let s'₀ : CR'.U ⟶ CW'.U :=
    yoneda.preimage (s'A.hom : yoneda.obj CR'.U ⟶ yoneda.obj CW'.U)
  have ht'₀ : yoneda.map t'₀ = t'A.hom := yoneda.map_preimage _
  have hs'₀ : yoneda.map s'₀ = s'A.hom := yoneda.map_preimage _
  -- Comparison maps from the charts over `X` to the scheme models over `X'`.
  let cW : yoneda.obj W ⟶ yoneda.obj CW'.U := (c.app CW).hom ≫ iW.hom.hom
  let cR : yoneda.obj R ⟶ yoneda.obj CR'.U := (c.app CR).hom ≫ iR.hom.hom
  have hcW0 : IsPullback (c.app CW).hom (π ≫ vV) (homOfStrongTrans CW'.object.v) j.hom := by
    have h0 := thickeningEtaleIsPullbackHom (hc CW)
    rw [hv CW, hv' (e.functor.obj CW), hvCW] at h0
    exact h0
  have hcR0 : IsPullback (c.app CR).hom ((yoneda.map s ≫ π) ≫ vV)
      (homOfStrongTrans CR'.object.v) j.hom := by
    have h0 := thickeningEtaleIsPullbackHom (hc CR)
    rw [hv CR, hv' (e.functor.obj CR), hvCR] at h0
    exact h0
  have hW : IsPullback cW (π ≫ vV) w'A.hom j.hom :=
    thickeningEtaleIsPullbackIso hcW0 (AlgSpace.toPresheaf.mapIso iW)
  have hR : IsPullback cR (yoneda.map t ≫ π ≫ vV) (t'A.hom ≫ w'A.hom) j.hom :=
    pbEq (thickeningEtaleIsPullbackIso hcR0 (AlgSpace.toPresheaf.mapIso iR)) rfl e1.symm
      ht'w.symm rfl
  have ht : yoneda.map t ≫ cW = cR ≫ t'A.hom := sqIso hct hiR
  have hs : yoneda.map s ≫ cW = cR ≫ s'A.hom := sqIso hcs hiR
  -- The lifted pair is an étale equivalence relation.
  obtain ⟨hmono, hequiv⟩ :=
    (thickeningEtaleIsEquivalenceRelation_iff t s).mp hEq.isEquivalenceRelation
  obtain ⟨hm', he'⟩ := thickeningEtaleRelationLift j hj (yoneda.map t) (yoneda.map s)
    (π ≫ vV) hw w'A t'A s'A hw'A ht'A hts' cW cR hW hR ht hs hmono hequiv
  have hIER : IsEquivalenceRelation t'₀ s'₀ := by
    rw [thickeningEtaleIsEquivalenceRelation_iff, ht'₀, hs'₀]
    exact ⟨hm', he'⟩
  have hEq' : EtaleEquivRel s'₀ t'₀ :=
    ⟨hIER, thickeningEtaleSchemeEtale s'₀ s'A hs'₀.symm hs'A,
      thickeningEtaleSchemeEtale t'₀ t'A ht'₀.symm ht'A⟩
  -- The quotient and its map to `X'`.
  obtain ⟨Q, qQ, hqQ, hkp⟩ := etaleEquivRel_quotientGeneral s'₀ t'₀ hEq'
  obtain ⟨uX', huX', -⟩ := etaleEquivRel_coequalizer s'₀ t'₀ Q qQ hqQ hkp X' w'A (by
    ext1
    show yoneda.map t'₀ ≫ w'A.hom = yoneda.map s'₀ ≫ w'A.hom
    rw [ht'₀, hs'₀]
    exact hts')
  have huX'h : qQ.hom ≫ uX'.hom = w'A.hom := congrArg (fun k => k.hom) huX'
  have huet : IsEtaleSpaceHom uX' :=
    thickeningEtaleOfAtlasComp qQ hqQ uX' (huX' ▸ hw'A)
  -- The base change of the quotient back to `X` is `V`.
  let PAlg : AlgSpace.{u} := ⟨pullback uX'.hom j.hom,
    isAlgebraicSpace_pullback uX'.hom j.hom Q.property X.property X'.property⟩
  have hPpb : IsPullback (pullback.fst uX'.hom j.hom) (pullback.snd uX'.hom j.hom)
      uX'.hom j.hom := IsPullback.of_hasPullback _ _
  have hπPw : (cW ≫ qQ.hom) ≫ uX'.hom = (π ≫ vV) ≫ j.hom :=
    (Category.assoc _ _ _).trans ((congrArg (fun k => cW ≫ k) huX'h).trans hW.w)
  let πP : yoneda.obj W ⟶ pullback uX'.hom j.hom := pullback.lift (cW ≫ qQ.hom) (π ≫ vV) hπPw
  have hπP1 : πP ≫ pullback.fst uX'.hom j.hom = cW ≫ qQ.hom := pullback.lift_fst _ _ _
  have hπP2 : πP ≫ pullback.snd uX'.hom j.hom = π ≫ vV := pullback.lift_snd _ _ _
  have C1 : IsPullback cW πP qQ.hom (pullback.fst uX'.hom j.hom) := by
    apply IsPullback.of_bot (v₂₁ := pullback.snd uX'.hom j.hom) (v₂₂ := uX'.hom) (h₃₁ := j.hom)
    · exact pbEq hW rfl hπP2.symm huX'h.symm rfl
    · exact hπP1.symm
    · exact hPpb
  have hπPat : EtaleAtlas πP := etaleAtlas_baseChange C1 hqQ
  have hCt : IsPullback cR (yoneda.map t) (yoneda.map t'₀) cW := by
    apply IsPullback.of_bot (v₂₁ := π ≫ vV) (v₂₂ := w'A.hom) (h₃₁ := j.hom)
    · rw [ht'₀]
      exact hR
    · rw [ht'₀]
      exact ht.symm
    · exact hW
  have hout : IsPullback (cR ≫ yoneda.map s'₀) (yoneda.map t) qQ.hom (cW ≫ qQ.hom) :=
    hCt.paste_horiz hkp.flip
  have hsc : yoneda.map s ≫ cW = cR ≫ yoneda.map s'₀ := by
    rw [hs'₀]
    exact hs
  have htc : yoneda.map t ≫ cW = cR ≫ yoneda.map t'₀ := by
    rw [ht'₀]
    exact ht
  have hleft : IsPullback (yoneda.map s) (yoneda.map t) πP πP := by
    apply IsPullback.of_right (h₁₂ := cW) (v₁₃ := qQ.hom)
      (h₂₂ := pullback.fst uX'.hom j.hom)
    · rw [hsc, hπP1]
      exact hout
    · apply hPpb.hom_ext
      · exact assocAux hπP1 (kerAux hsc htc hkp.w.symm)
      · exact assocAux hπP2 hw.symm
    · exact C1
  have hkpP : IsPullback (yoneda.map t) (yoneda.map s) πP πP := hleft.flip
  obtain ⟨κ, hκ, -⟩ := etaleEquivRel_coequalizer s t V.V
    (ObjectProperty.homMk π) hπ hpbR PAlg (ObjectProperty.homMk πP) (by
      ext1
      exact hkpP.w)
  obtain ⟨κ', hκ', -⟩ := etaleEquivRel_coequalizer s t PAlg
    (ObjectProperty.homMk πP) hπPat hkpP V.V (ObjectProperty.homMk π) (by
      ext1
      exact hpbR.w)
  have hκh : π ≫ κ.hom = πP := congrArg (fun k => k.hom) hκ
  have hκ'h : πP ≫ κ'.hom = π := congrArg (fun k => k.hom) hκ'
  have hκκ' : κ.hom ≫ κ'.hom = 𝟙 _ :=
    etaleAtlas_hom_ext hπ V.V.property.isSheaf (f := κ.hom ≫ κ'.hom) (g := 𝟙 _) (by
      rw [← Category.assoc, hκh, hκ'h, Category.comp_id])
  have hκ'κ : κ'.hom ≫ κ.hom = 𝟙 _ :=
    etaleAtlas_hom_ext hπPat PAlg.property.isSheaf (f := κ'.hom ≫ κ.hom) (g := 𝟙 _) (by
      rw [← Category.assoc, hκ'h, hκh, Category.comp_id])
  haveI : IsIso κ.hom := ⟨⟨κ'.hom, hκκ', hκ'κ⟩⟩
  have hκsnd : κ.hom ≫ pullback.snd uX'.hom j.hom = vV :=
    etaleAtlas_hom_ext hπ X.property.isSheaf (f := κ.hom ≫ pullback.snd uX'.hom j.hom)
      (g := vV) (by rw [← Category.assoc, hκh, hπP2])
  have hsqκ : IsPullback κ.hom vV (pullback.snd uX'.hom j.hom) (𝟙 X.obj) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id]; exact hκsnd⟩
  have hfin : IsPullback (κ.hom ≫ pullback.fst uX'.hom j.hom) vV uX'.hom j.hom := by
    have h := hsqκ.paste_horiz hPpb
    rw [Category.id_comp] at h
    exact h
  refine ⟨⟨Q, ofPresheafHom uX'.hom, (isEtaleSpaceHom_iff uX').mp huet⟩,
    κ.hom ≫ pullback.fst uX'.hom j.hom, ?_⟩
  show IsPullback (κ.hom ≫ pullback.fst uX'.hom j.hom) vV
    (homOfStrongTrans (ofPresheafHom uX'.hom)) j.hom
  rw [hhom]
  exact hfin

end HodgeAtoms
