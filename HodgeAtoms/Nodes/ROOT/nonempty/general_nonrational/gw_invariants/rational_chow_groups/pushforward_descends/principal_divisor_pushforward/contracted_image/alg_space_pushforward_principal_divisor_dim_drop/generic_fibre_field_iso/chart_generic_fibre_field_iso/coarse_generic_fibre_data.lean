module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.OverField
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_principal_divisor
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.coarse_moduli_space_dm_stack
import HodgeAtoms.Nodes.«def».chow.coarse_space_point_generic_of_obj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.integral_points_generic
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space_public.integral_coarse_moduli_space
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.decent_algebraic_space_points_closure_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.coarse_open_point_map.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.«def».chow.stack_points_topology.api
import HodgeAtoms.Nodes.«def».chow.generic_fibre_degree_zero
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The coarse generic-fibre data: for the selected coarse space `M` of the whole normalization
source, with selected dense affine open `jV : V ⟶ M`, the coarse factor `ψ : M ⟶ M₂` of the
composite to `M₂` cuts out an integral open subscheme `V_B` of `V` lying over `B`, dominant over
`B`, whose generic fibre is the integral scheme `G`. The representing integral scheme `F` of the
stack generic fibre is nonempty, so the composite from the normalization source hits the generic
point of `B`; hence the generic point of `V` maps to the generic point of `B`, and `V_B` is the
dense open of `V` over `B`. -/
@[blueprint "contracted_image.generic_fibre_field_iso.chart_generic_fibre_field_iso.coarse_generic_fibre_data"]
theorem genericFibre_fieldIso_chartGenericFibreFieldIso_coarseGenericFibreData {K : Type u} [Field K]
    (k : ℤ) (hk : 0 ≤ k)
    (M₁ M₂ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (hM₁ : IsDeligneMumford (StackOver.ofAlgSpace M₁).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₁) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₁))
    (hM₂ : IsDeligneMumford (StackOver.ofAlgSpace M₂).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₂) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₂))
    (hM₂_int : integralAlgebraicSpace M₂.left)
    (B : Scheme.{u}) (jB : yoneda.obj B ⟶ M₂.left.obj)
    (hB_ne : Nonempty B) [IsIntegral B]
    (hjB_open : (@IsOpenImmersion).presheaf jB)
    (hjB_dense : DenseRange (Points.map jB))
    (MW₁ : IntegralClosedSubstack (StackOver.ofAlgSpace M₁))
    (hMW₁_top : MW₁.W.objects.prop = ⊤)
    (hMW₁_dim : MW₁.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (νM₁ : normalizationDatum (StackOver.ofAlgSpace M₁) MW₁)
    (g : M₁ ⟶ M₂)
    (gStack : StackOver.Hom (StackOver.ofAlgSpace M₁) (StackOver.ofAlgSpace M₂))
    (hg_eq : gStack.left = HodgeAtoms.Stack.ofPresheafHom g.left.hom)
    (hg_proper : IsProperMorphismDMStacks hM₁ hM₂ gStack)
    (R : (
      let iν : StackOver.Hom νM₁.source (StackOver.ofAlgSpace M₁) :=
        show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
          νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W
      let t : (schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor.StrongTrans
          (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor :=
        HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)
      SpaceRep (Pseudofunctor.StrongTrans.vcomp iν.left gStack.left) t))
    (F : Scheme.{u}) [IsIntegral F] (e : yoneda.obj F ≅ R.space)
    (hF_proper : IsProper (yoneda.preimage (e.hom ≫ R.toBase)))
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (π_W : StackOver.Hom (νM₁.sourceWhole.W.toStackOver νM₁.source) (StackOver.ofAlgSpace M))
    (V : Scheme.{u}) [IsIntegral V] [IsAffine V] (jV : yoneda.obj V ⟶ M.left.obj)
    (hDM : IsDeligneMumford νM₁.sourceWhole.W.toStack)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack
      (νM₁.sourceWhole.W.toStackOver νM₁.source))
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack
      (νM₁.sourceWhole.W.toStackOver νM₁.source))
    (hCoarse : coarseModuliSpaceDMStack (νM₁.sourceWhole.W.toStackOver νM₁.source)
      hDM hSep hFT M.left π_W.left)
    (hjV_open : (@IsOpenImmersion).presheaf jV)
    (hjV_dense : DenseRange (Points.map jV)) :
    ∃ (ψ : M.left.obj ⟶ M₂.left.obj) (V_B : Scheme.{u}) (_ : IsIntegral V_B)
        (i : V_B ⟶ V) (f : V_B ⟶ B) (G : Scheme.{u}) (_ : IsIntegral G),
      Nonempty (Pseudofunctor.StrongTrans.Modification
          (π_W.left.vcomp (HodgeAtoms.Stack.ofPresheafHom ψ))
          (Pseudofunctor.StrongTrans.vcomp
            (Pseudofunctor.StrongTrans.vcomp
              (ClosedSubstack.inclusionOver νM₁.source νM₁.sourceWhole.W).left
              (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
                νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W).left)
            gStack.left)) ∧
      IsOpenImmersion i ∧ i (genericPoint V_B) = genericPoint V ∧ IsDominant f ∧
      Nonempty (G ≅ f.fiber (genericPoint B)) ∧
      (yoneda.map i ≫ jV ≫ ψ = yoneda.map f ≫ jB) := by
  classical
  set β : StackInGroupoids.Hom νM₁.sourceWhole.W.toStack (ofAlgSpace M₂.left) :=
    ((ClosedSubstack.inclusionOver νM₁.source νM₁.sourceWhole.W).left.vcomp
      (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
        νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W).left).vcomp
      gStack.left with hβdef
  obtain ⟨ψAlg, hmod, -⟩ := hCoarse.1 M₂.left β
  set ψ : M.left.obj ⟶ M₂.left.obj := ψAlg.hom with hψdef
  set gVψ : yoneda.obj V ⟶ M₂.left.obj := jV ≫ ψ with hgVψdef
  have hrepx := hjB_open.rep
  set VB : Scheme.{u} := hrepx.pullback gVψ with hVBdef
  set i : VB ⟶ V := hrepx.snd gVψ with hidef
  set fstP : yoneda.obj VB ⟶ yoneda.obj B := hrepx.fst gVψ with hfstPdef
  set f : VB ⟶ B := yoneda.preimage fstP with hfdef
  have hpull : IsPullback fstP (yoneda.map i) jB gVψ := hrepx.isPullback gVψ
  have hi_open : IsOpenImmersion i := hjB_open.property_snd gVψ
  have hfst_eq : yoneda.map f = fstP := yoneda.map_preimage fstP
  have hsquare : yoneda.map i ≫ jV ≫ ψ = yoneda.map f ≫ jB := by
    rw [hfst_eq, ← hpull.w]
  have hschemePoint_surj : ∀ (T : Scheme.{u}), Function.Surjective (schemePoint T) := by
    intro T p
    obtain ⟨ξp, rfl⟩ := Points.exists_rep p
    obtain ⟨-, hne⟩ := isSpecOfField_subsingleton ξp.isSpecOfField
    let s : ξp.S := Classical.choice hne
    let m : ξp.S ⟶ T := yoneda.preimage (yonedaEquiv.symm ξp.x)
    refine ⟨m s, ?_⟩
    rw [← schemePoint_map, schemePoint_eq, Points.map_mk]
    apply Points.sound
    refine ⟨Spec (ξp.S.residueField s), ⟨_, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _,
      ξp.S.fromSpecResidueField s, ?_⟩
    simp [m, CategoryTheory.yonedaEquiv, CategoryTheory.yoneda]
  have hclosure_schemePoint_generic : ∀ {T : Scheme.{u}} [IsIntegral T],
      closure ({schemePoint T (genericPoint T)} : Set (Points (yoneda.obj T))) = Set.univ := by
    intro T _
    have hspcont : Continuous (schemePoint T) := by
      have h : Continuous (fun y => Points.map (𝟙 (yoneda.obj T)) (schemePoint T y)) :=
        continuous_iSup_rng (i := T)
          (continuous_iSup_rng (i := 𝟙 (yoneda.obj T)) continuous_coinduced_rng)
      simpa [pointsMap_id] using h
    have h1 : schemePoint T '' closure ({genericPoint T} : Set T) ⊆
        closure ({schemePoint T (genericPoint T)} : Set (Points (yoneda.obj T))) := by
      have h := image_closure_subset_closure_image hspcont
        (s := ({genericPoint T} : Set T))
      simpa using h
    have hgenT : closure ({genericPoint T} : Set T) = Set.univ :=
      isGenericPoint_def.mp (genericPoint_spec T)
    rw [hgenT] at h1
    apply Set.eq_univ_of_forall
    intro q
    obtain ⟨x, hx⟩ := hschemePoint_surj T q
    exact h1 ⟨x, Set.mem_univ x, hx⟩
  have hclosure_map_generic : ∀ {T : Scheme.{u}} [IsIntegral T] {A : SchemePresheaf.{u}}
      (a : yoneda.obj T ⟶ A), DenseRange (Points.map a) →
      closure ({Points.map a (schemePoint T (genericPoint T))} : Set (Points A)) = Set.univ := by
    intro T _ A a hdense
    apply Set.eq_univ_of_forall
    intro y
    have hsub : Set.range (Points.map a) ⊆
        closure ({Points.map a (schemePoint T (genericPoint T))} : Set (Points A)) := by
      calc Set.range (Points.map a)
          = Points.map a '' closure ({schemePoint T (genericPoint T)} :
              Set (Points (yoneda.obj T))) := by
            rw [hclosure_schemePoint_generic, Set.image_univ]
        _ ⊆ closure ({Points.map a (schemePoint T (genericPoint T))} : Set (Points A)) := by
            simpa using image_closure_subset_closure_image (pointsMap_continuous a)
              (s := ({schemePoint T (genericPoint T)} : Set (Points (yoneda.obj T))))
    have hy : y ∈ closure (Set.range (Points.map a)) := by
      rw [hdense.closure_range]; exact Set.mem_univ y
    exact closure_minimal hsub isClosed_closure hy
  obtain ⟨ηsrc, hηsrc⟩ := integral_points_generic νM₁.sourceWhole
  obtain ⟨⟨S, hS, x⟩, hrepη⟩ :=
    StackPoints.exists_rep (show StackPoints νM₁.sourceWhole.W.toStack from ηsrc)
  have hη : IsGenericPoint (StackPoints.mk ⟨S, hS, x⟩ :
      StackPoints νM₁.sourceWhole.W.toStack) Set.univ := by
    rw [hrepη]
    exact hηsrc
  obtain ⟨-, hSne⟩ := isSpecOfField_subsingleton hS
  obtain ⟨t⟩ := hSne
  have hofObj : StackPoints.ofObj x t = StackPoints.mk ⟨S, hS, x⟩ := by
    refine Quot.sound ⟨Spec (S.residueField t),
      ⟨S.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _,
      S.fromSpecResidueField t, ⟨?_⟩⟩
    exact (Cat.Hom.toNatIso ((νM₁.sourceWhole.W.toStack).toSchPseudofunctor.mapId
      (.mk (op (Spec (S.residueField t)))))).app _
  have htgen : IsGenericPoint (StackPoints.ofObj x t) Set.univ := by
    rw [hofObj]; exact hη
  have hqM := coarseSpace_point_generic_of_obj
    (νM₁.sourceWhole.W.toStackOver νM₁.source) hDM hSep hFT M.left π_W.left hCoarse x t htgen
  have hM_int : integralAlgebraicSpace M.left :=
    integral_coarse_moduli_space νM₁.source νM₁.sourceWhole M.left
      ⟨hDM, hSep, hFT, π_W.left, hCoarse⟩
  have hpMgen_closure :
      closure ({Points.map jV (schemePoint V (genericPoint V))} :
        Set (Points M.left.obj)) = Set.univ :=
    hclosure_map_generic jV hjV_dense
  have hqM_eq : Points.map (yonedaEquiv.symm
        (pt M.left.obj ((π_W.left.app (.mk (op S))).toFunctor.obj x))) (schemePoint S t)
      = Points.map jV (schemePoint V (genericPoint V)) := by
    apply decent_algebraic_space_points_closure_eq M.left hM_int.1
    have h1 : closure ({Points.map (yonedaEquiv.symm
        (pt M.left.obj ((π_W.left.app (.mk (op S))).toFunctor.obj x))) (schemePoint S t)} :
        Set (Points M.left.obj)) = Set.univ := hqM
    rw [h1, hpMgen_closure]
  set tF : F := genericPoint F with htFdef
  set L : Scheme.{u} := Spec (F.residueField tF) with hLdef
  have hLspec : IsSpecOfField L := ⟨F.residueField tF, Field.toIsField _, ⟨Iso.refl _⟩⟩
  set rL : R.space.obj (op L) :=
    R.space.map (F.fromSpecResidueField tF).op (e.hom.app (op F) (𝟙 F)) with hrLdef
  set cL := (R.equiv (op L)).obj
    (show ULift.{u + 1} (Discrete (R.space.obj (op L))) from ⟨⟨rL⟩⟩) with hcLdef
  set xL : νM₁.sourceWhole.W.toStack.toSchPseudofunctor.obj (.mk (op L)) :=
    ⟨cL.fst, by rw [νM₁.source_is_whole]; trivial⟩ with hxLdef
  set pF : StackPoints νM₁.sourceWhole.W.toStack := StackPoints.mk ⟨L, hLspec, xL⟩ with hpFdef
  have hF : coarseOpenPointMap β pF =
      Points.map jB (schemePoint B (genericPoint B)) := by
    have hpt1 : pt M₂.left.obj ((β.app (.mk (op L))).toFunctor.obj xL) =
        pt M₂.left.obj
          (((HodgeAtoms.Stack.ofPresheafHom
            (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)).app
            (.mk (op L))).toFunctor.obj cL.snd) :=
      hom_eq _ cL.iso.hom
    have hpt2 : pt M₂.left.obj
          (((HodgeAtoms.Stack.ofPresheafHom
            (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)).app
            (.mk (op L))).toFunctor.obj cL.snd) =
        jB.app (op L)
          ((pt (yoneda.obj (Spec (B.residueField (genericPoint B)))) cL.snd) ≫
            B.fromSpecResidueField (genericPoint B)) := by
      calc pt M₂.left.obj
            (((HodgeAtoms.Stack.ofPresheafHom
              (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)).app
              (.mk (op L))).toFunctor.obj cL.snd)
          = (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB).app (op L)
              (pt (yoneda.obj (Spec (B.residueField (genericPoint B)))) cL.snd) := rfl
        _ = jB.app (op L)
              ((pt (yoneda.obj (Spec (B.residueField (genericPoint B)))) cL.snd) ≫
                B.fromSpecResidueField (genericPoint B)) := rfl
    have hnat : M₂.left.obj.map
          (pt (yoneda.obj (Spec (B.residueField (genericPoint B)))) cL.snd).op
          (jB.app _ (B.fromSpecResidueField (genericPoint B))) =
        jB.app (op L)
          ((pt (yoneda.obj (Spec (B.residueField (genericPoint B)))) cL.snd) ≫
            B.fromSpecResidueField (genericPoint B)) := by
      rw [← jB.naturality_apply]
      rfl
    simp only [hpFdef, StackPoints.mk, coarseOpenPointMap, StackPoints.lift, Quot.lift_mk,
      schemePoint_eq, Points.map_mk]
    apply Points.sound
    refine ⟨L, hLspec, 𝟙 L,
      pt (yoneda.obj (Spec (B.residueField (genericPoint B)))) cL.snd, ?_⟩
    show M₂.left.obj.map (𝟙 L).op
          (pt M₂.left.obj ((β.app (.mk (op L))).toFunctor.obj xL)) =
        M₂.left.obj.map
          (pt (yoneda.obj (Spec (B.residueField (genericPoint B)))) cL.snd).op
          (jB.app _ (B.fromSpecResidueField (genericPoint B)))
    rw [hnat, ← hpt2, ← hpt1]
    simp
  have hcalc : ∀ {T : Scheme.{u}}
      (t : StackInGroupoids.Hom (schemeStack T) νM₁.sourceWhole.W.toStack) (z : T),
      coarseOpenPointMap β (StackPoints.ofScheme t z)
        = Points.map (homOfStrongTrans (t.vcomp β)) (schemePoint T z) := by
    intro T t z
    have hnatpt : pt M₂.left.obj
          ((β.app (.mk (op (Spec (T.residueField z))))).toFunctor.obj
            (((νM₁.sourceWhole.W.toStack).toSchPseudofunctor.map
              (T.fromSpecResidueField z).op.toLoc).toFunctor.obj
              ((t.app (.mk (op T))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)))) =
        pt M₂.left.obj
          ((β.app (.mk (op (Spec (T.residueField z))))).toFunctor.obj
            ((t.app (.mk (op (Spec (T.residueField z))))).toFunctor.obj
              (((schemeStack T).toSchPseudofunctor.map
                (T.fromSpecResidueField z).op.toLoc).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)))) :=
      hom_eq _ (((β.app (.mk (op (Spec (T.residueField z))))).toFunctor.map
        ((Cat.Hom.toNatIso (t.naturality (T.fromSpecResidueField z).op.toLoc)).app _).inv))
    simp only [StackPoints.ofScheme_eq_ofObj, StackPoints.ofObj_eq_quot_mk,
      coarseOpenPointMap, StackPoints.lift, Quot.lift_mk, schemePoint_eq, Points.map_mk]
    congr 1
    congr 1
  have hβcont : Continuous (coarseOpenPointMap β) := by
    rw [continuous_def]
    intro O hO
    rw [StackPoints.isOpen_iff_ofScheme]
    intro T t
    have heq : (StackPoints.ofScheme t) ⁻¹' ((coarseOpenPointMap β) ⁻¹' O)
        = (fun z : T => Points.map (homOfStrongTrans (t.vcomp β)) (schemePoint T z)) ⁻¹' O := by
      ext z
      simp only [Set.mem_preimage]
      rw [hcalc t z]
    rw [heq]
    have hO' := hO
    rw [isOpen_iSup_iff] at hO'
    specialize hO' T
    rw [isOpen_iSup_iff] at hO'
    specialize hO' (homOfStrongTrans (t.vcomp β))
    rw [isOpen_coinduced] at hO'
    exact hO'
  have hq0_closure :
      closure ({Points.map jB (schemePoint B (genericPoint B))} :
        Set (Points M₂.left.obj)) = Set.univ :=
    hclosure_map_generic jB hjB_dense
  have hβdense : DenseRange (coarseOpenPointMap β) := by
    intro y
    have hy : y ∈ closure ({Points.map jB (schemePoint B (genericPoint B))} :
        Set (Points M₂.left.obj)) := by
      rw [hq0_closure]; exact Set.mem_univ y
    have hsubq0 : ({Points.map jB (schemePoint B (genericPoint B))} :
        Set (Points M₂.left.obj)) ⊆ Set.range (coarseOpenPointMap β) :=
      Set.singleton_subset_iff.mpr ⟨pF, hF⟩
    exact closure_mono hsubq0 hy
  have hβξ_closure : closure ({coarseOpenPointMap β (StackPoints.mk ⟨S, hS, x⟩)} :
      Set (Points M₂.left.obj)) = Set.univ := by
    have hξclosure : closure ({StackPoints.mk ⟨S, hS, x⟩} :
        Set (StackPoints νM₁.sourceWhole.W.toStack)) = Set.univ := hη
    apply Set.eq_univ_of_forall
    intro y
    have hsub : Set.range (coarseOpenPointMap β) ⊆
        closure ({coarseOpenPointMap β (StackPoints.mk ⟨S, hS, x⟩)} :
          Set (Points M₂.left.obj)) := by
      calc Set.range (coarseOpenPointMap β)
          = coarseOpenPointMap β '' closure ({StackPoints.mk ⟨S, hS, x⟩} :
              Set (StackPoints νM₁.sourceWhole.W.toStack)) := by
            rw [hξclosure, Set.image_univ]
        _ ⊆ closure ({coarseOpenPointMap β (StackPoints.mk ⟨S, hS, x⟩)} :
              Set (Points M₂.left.obj)) := by
            simpa using image_closure_subset_closure_image hβcont
              (s := ({StackPoints.mk ⟨S, hS, x⟩} :
                Set (StackPoints νM₁.sourceWhole.W.toStack)))
    have hy : y ∈ closure (Set.range (coarseOpenPointMap β)) := by
      rw [hβdense.closure_range]; exact Set.mem_univ y
    exact closure_minimal hsub isClosed_closure hy
  have hβξ : coarseOpenPointMap β (StackPoints.mk ⟨S, hS, x⟩) =
      Points.map jB (schemePoint B (genericPoint B)) := by
    apply decent_algebraic_space_points_closure_eq M₂.left hM₂_int.1
    rw [hβξ_closure, hq0_closure]
  obtain ⟨mod⟩ := hmod
  have hqM_coarse : Points.map (yonedaEquiv.symm
        (pt M.left.obj ((π_W.left.app (.mk (op S))).toFunctor.obj x))) (schemePoint S t) =
      coarseOpenPointMap π_W.left (StackPoints.mk ⟨S, hS, x⟩) := by
    simp only [coarseOpenPointMap_mk, schemePoint_eq, Points.map_mk]
    apply Points.sound
    refine ⟨Spec (S.residueField t), ⟨S.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _,
      S.fromSpecResidueField t, ?_⟩
    simp [yonedaEquiv, pt]
  have hψcoarse : Points.map ψ
        (coarseOpenPointMap π_W.left (StackPoints.mk ⟨S, hS, x⟩)) =
      coarseOpenPointMap β (StackPoints.mk ⟨S, hS, x⟩) := by
    have hmodpt : pt M₂.left.obj
        (((π_W.left.vcomp (HodgeAtoms.Stack.ofPresheafHom ψ)).app (.mk (op S))).toFunctor.obj x) =
        pt M₂.left.obj ((β.app (.mk (op S))).toFunctor.obj x) :=
      hom_eq _ ((mod.app (.mk (op S))).toNatTrans.app x)
    simp only [StackPoints.mk, coarseOpenPointMap, StackPoints.lift, Quot.lift_mk,
      Points.map_mk]
    congr 1
    congr 1
  have hψeq : Points.map ψ (Points.map jV (schemePoint V (genericPoint V))) =
      Points.map jB (schemePoint B (genericPoint B)) := by
    calc Points.map ψ (Points.map jV (schemePoint V (genericPoint V)))
        = Points.map ψ (Points.map (yonedaEquiv.symm
            (pt M.left.obj ((π_W.left.app (.mk (op S))).toFunctor.obj x)))
            (schemePoint S t)) := by rw [hqM_eq]
      _ = Points.map ψ
            (coarseOpenPointMap π_W.left (StackPoints.mk ⟨S, hS, x⟩)) := by
          rw [hqM_coarse]
      _ = coarseOpenPointMap β (StackPoints.mk ⟨S, hS, x⟩) := hψcoarse
      _ = Points.map jB (schemePoint B (genericPoint B)) := hβξ
  have hEqPts : Points.map gVψ (schemePoint V (genericPoint V)) =
      Points.map jB (schemePoint B (genericPoint B)) := by
    rw [hgVψdef, pointsMap_comp]; exact hψeq
  simp only [schemePoint_eq, Points.map_mk] at hEqPts
  obtain ⟨L', hL', ι, κ, hcomm⟩ := points_mk_eq_iff.1 hEqPts
  have heq' : gVψ.app (op L') (ι ≫ V.fromSpecResidueField (genericPoint V)) =
      jB.app (op L') (κ ≫ B.fromSpecResidueField (genericPoint B)) := by
    have h1 := gVψ.naturality_apply ι.op (V.fromSpecResidueField (genericPoint V))
    have h2 := jB.naturality_apply κ.op (B.fromSpecResidueField (genericPoint B))
    change M₂.left.obj.map ι.op (gVψ.app _ (V.fromSpecResidueField _)) =
      M₂.left.obj.map κ.op (jB.app _ (B.fromSpecResidueField _)) at hcomm
    simpa [← h1, ← h2] using hcomm
  obtain ⟨zL, hzL1, hzL2⟩ :=
    ((CategoryTheory.Limits.Types.isPullback_iff _ _ _ _).1 (hpull.app (op L'))).2.2 _ _
      heq'.symm
  obtain ⟨tL⟩ := (isSpecOfField_subsingleton hL').2
  set zLm : L' ⟶ VB := zL with hzLmdef
  set vB : VB := zLm tL with hvBdef
  have hivB : i vB = genericPoint V := by
    have h := congrArg (fun m : L' ⟶ V => m tL) hzL2
    simp only [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply] at h
    exact h
  haveI : Nonempty VB := ⟨vB⟩
  haveI : IsOpenImmersion i := hi_open
  have hVBint : IsIntegral VB := isIntegral_of_isOpenImmersion i
  haveI : IsIntegral VB := hVBint
  have higen : i (genericPoint VB) = genericPoint V := by
    have h1 : i (genericPoint VB) ⤳ i vB :=
      (genericPoint_specializes (α := VB) vB).map (Scheme.Hom.continuous i)
    rw [hivB] at h1
    have h2 : (genericPoint V) ⤳ i (genericPoint VB) := genericPoint_specializes _
    exact (T0Space.t0 (h2.antisymm h1)).symm
  haveI : Mono jB := MorphismProperty.presheaf_monomorphisms_le_monomorphisms _
    (MorphismProperty.relative_monotone (fun _ _ f hf => by
      have : IsOpenImmersion f := hf
      exact inferInstance) _ hjB_open)
  have hinj_schPt : ∀ {y₁ y₂ : B}, Points.map jB (schemePoint B y₁) =
      Points.map jB (schemePoint B y₂) → y₁ = y₂ := by
    intro y₁ y₂ hx
    obtain ⟨L, hL, i₁, i₂, hcomm⟩ := points_mk_eq_iff.1
      (by simpa [schemePoint, Points.map_mk] using hx)
    have hEq : jB.app (op L) (i₁ ≫ B.fromSpecResidueField y₁) =
        jB.app (op L) (i₂ ≫ B.fromSpecResidueField y₂) := by
      have h1 := jB.naturality_apply i₁.op (B.fromSpecResidueField y₁)
      have h2 := jB.naturality_apply i₂.op (B.fromSpecResidueField y₂)
      change M₂.left.obj.map i₁.op (jB.app _ (B.fromSpecResidueField y₁)) =
        M₂.left.obj.map i₂.op (jB.app _ (B.fromSpecResidueField y₂)) at hcomm
      simpa [← h1, ← h2] using hcomm
    have hmor : i₁ ≫ B.fromSpecResidueField y₁ = i₂ ≫ B.fromSpecResidueField y₂ :=
      (CategoryTheory.mono_iff_injective (jB.app (op L))).1 inferInstance hEq
    obtain ⟨l⟩ := (isSpecOfField_subsingleton hL).2
    have hpt := congrArg (fun m : L ⟶ B => m l) hmor
    simpa only [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply] using hpt
  have hfgen : f (genericPoint VB) = genericPoint B := by
    apply hinj_schPt
    calc Points.map jB (schemePoint B (f (genericPoint VB)))
        = Points.map (yoneda.map f ≫ jB) (schemePoint VB (genericPoint VB)) := by
          simp only [schemePoint_map, pointsMap_comp, Function.comp_apply]
      _ = Points.map (yoneda.map i ≫ jV ≫ ψ) (schemePoint VB (genericPoint VB)) := by
          rw [← hsquare]
      _ = Points.map (jV ≫ ψ) (schemePoint V (genericPoint V)) := by
          simp only [pointsMap_comp, Function.comp_apply, schemePoint_map, higen]
      _ = Points.map jB (schemePoint B (genericPoint B)) := by
          rw [← hgVψdef]
          simpa only [schemePoint_eq, Points.map_mk] using hEqPts
  haveI : IsDominant f := isDominant_iff_genericPoint_eq.mpr hfgen
  have hGint : IsIntegral (f.fiber (genericPoint B)) :=
    HodgeAtoms.AlgebraicCycle.isIntegral_fiber_genericPoint f
  exact ⟨ψ, VB, hVBint, i, f, f.fiber (genericPoint B), hGint, ⟨mod⟩, hi_open, higen,
    inferInstance, ⟨Iso.refl _⟩, hsquare⟩

end HodgeAtoms.Stack
