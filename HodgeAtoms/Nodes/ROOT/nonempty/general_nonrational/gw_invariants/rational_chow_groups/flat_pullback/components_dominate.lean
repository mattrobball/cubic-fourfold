module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism
public import Mathlib.AlgebraicGeometry.Noetherian
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_integral_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child2
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child3
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.CategoryTheory.Monoidal.Subcategory

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Every inverse-image component of a flat morphism dominates the integral closed
substack: it is not contained in the scheme-theoretic inverse image of any proper closed
substack of `V`. -/
@[blueprint "dm_stack_flat_components_dominate"]
theorem flat_components_dominate
    {B : Scheme.{u}} [IsLocallyNoetherian B] {X Y : StackOver B}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (V : IntegralClosedSubstack Y) (Z : IntegralClosedSubstack X)
    (hZ : IsInverseImageComponent f V Z)
    (W : ClosedSubstack Y.X) (hW : W ≤ V.W) :
    V.W ≤ W ∨ ¬ IsContainedInInverseImage f.left W Z.W := by
  classical
  have hE : ∀ {S : Scheme.{u}} {b : Scheme.{u}ᵒᵖ}
      (M : ((schemeStack S).toSchPseudofunctor.obj ⟨b⟩)),
      Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S) b M = pt (yoneda.obj S) M := by
    intro S b M
    rfl
  by_contra hContra
  push Not at hContra
  rcases hContra with ⟨hnotVW, hZW⟩
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
    dmFiniteTypeProperStacks.pointsTopology X.X
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
    dmFiniteTypeProperStacks.pointsTopology Y.X
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology V.W.toStack
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points Z.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology Z.W.toStack
  have hEtaleToSmooth : ∀ {F : SchPseudofunctor.{u}} {U' : Scheme.{u}}
      (q : (schemeStack U').toSchPseudofunctor.StrongTrans F),
      IsRepresentableWith (HoldsViaSome @Etale) q →
      IsRepresentableWith (HoldsViaSome @Smooth) q := by
    intro F U' q ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun S' s' => ?_⟩
    obtain ⟨R, π, hπ⟩ := h3 S' s'
    exact ⟨R, π, by have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ; infer_instance⟩
  -- Step 1: Étale surjective atlas T → V and base-change étale surjective atlas U → X ×_Y T.
  obtain ⟨T, t, htE, htS⟩ := V.etaleAtlas_exists
  let A_T : SmoothAtlas V.W.toStack.toSchPseudofunctor :=
    ⟨T, t, hEtaleToSmooth t htE, htS⟩
  have hT_noeth : IsLocallyNoetherian T := by
    have hV_props := closedSubstack_inherits_stack_properties Y V
    have hV_lft : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack (V.W.toStackOver Y) := by
      rcases hV_props.2.2 with ⟨hAlg, A, -, hLFT⟩
      exact ⟨hAlg, A, hLFT⟩
    let sT : T ⟶ B := (V.W.toStackOver Y).str ((t.app (.mk (op T))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))
    have hsT_lft : LocallyOfFiniteType sT :=
      ((finite_type_atlas_criterion (V.W.toStackOver Y) hV_props.1.isAlgebraicStack).1.mpr
        hV_lft) A_T
    exact LocallyOfFiniteType.isLocallyNoetherian sT
  let V_incl : StackInGroupoids.Hom V.W.toStack Y.X := (V.W.inclusionOver Y).left
  let tY : StackInGroupoids.Hom (schemeStack T) Y.X :=
    Pseudofunctor.StrongTrans.vcomp t V_incl
  obtain ⟨U, p, hpE, hpS⟩ := exists_etale_surjective_atlas_of_dm_base_change hX hY f T tY
  let g : U ⟶ T := yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
    (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left tY)))
  have hg_flat : Flat g := hf T tY U p hpE hpS
  have hg_gen : GeneralizingMap g := Flat.generalizingMap g
  let pX : StackInGroupoids.Hom (schemeStack U) X.X :=
    p.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left tY)
  -- Step 2: Continuous map f_pts : |X| → |Y| and compatibility f_pts (pX w) = tY (g w).
  obtain ⟨f_pts, hf_cont, hf_field⟩ := stackPoints_map_continuous (X := X.X) (Y := Y.X) f.left
  have hf_compat : ∀ w : U,
      f_pts (dmFiniteTypeProperStacks.pointOfScheme X.X U pX w) =
        dmFiniteTypeProperStacks.pointOfScheme Y.X T tY (g w) := by
    intro w
    let zU := (p.app (.mk (op U))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)
    have hg_eq : yoneda.map g = homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
        (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left tY)) := yoneda.map_preimage _
    have hg_app : pt (yoneda.obj T) zU.snd = g := by
      have h := congrArg (fun τ : yoneda.obj U ⟶ yoneda.obj T => (τ.app (op U)) (𝟙 U)) hg_eq
      change 𝟙 U ≫ g = pt (yoneda.obj T) zU.snd at h
      rw [Category.id_comp] at h
      exact h.symm
    have hzU_snd : zU.snd =
        ((schemeStack T).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩) := by
      rcases h : zU.snd with ⟨⟨m⟩⟩
      rw [h] at hg_app
      apply ULift.ext
      apply Discrete.ext
      change m = g ≫ 𝟙 T
      rw [Category.comp_id]
      exact hg_app
    let L := Spec (U.residueField w)
    let hL : IsSpecOfField L := ⟨U.residueField w, Field.toIsField _, ⟨Iso.refl _⟩⟩
    let cw : L ⟶ U := U.fromSpecResidueField w
    let cgw : Spec (T.residueField (g w)) ⟶ T := T.fromSpecResidueField (g w)
    let rw_ : L ⟶ Spec (T.residueField (g w)) := Spec.map (g.residueFieldMap w)
    have hcomm : rw_ ≫ cgw = cw ≫ g := by
      simp [rw_, cgw, cw]
    have hLHS : f_pts (dmFiniteTypeProperStacks.pointOfScheme X.X U pX w) =
        (Quot.mk _ ⟨L, hL,
          (f.left.app ⟨op L⟩).toFunctor.obj
            ((X.X.toSchPseudofunctor.map cw.op.toLoc).toFunctor.obj zU.fst)⟩ :
          StackPoints Y.X) :=
      hf_field ⟨L, hL, (X.X.toSchPseudofunctor.map cw.op.toLoc).toFunctor.obj zU.fst⟩
    rw [hLHS]
    refine Quot.sound ⟨L, hL, 𝟙 L, rw_, ⟨?_⟩⟩
    let FY := Y.X.toSchPseudofunctor
    let idT : (schemeStack T).toSchPseudofunctor.obj (.mk (op T)) := ⟨⟨𝟙 T⟩⟩
    exact (Cat.Hom.toNatIso (FY.mapId (.mk (op L)))).app _ ≪≫
      (Cat.Hom.toNatIso (f.left.naturality cw.op.toLoc)).app zU.fst ≪≫
      (FY.map cw.op.toLoc).toFunctor.mapIso zU.iso ≪≫
      (FY.map cw.op.toLoc).toFunctor.mapIso
        ((tY.app (.mk (op U))).toFunctor.mapIso (eqToIso hzU_snd)) ≪≫
      (FY.map cw.op.toLoc).toFunctor.mapIso
        ((Cat.Hom.toNatIso (tY.naturality g.op.toLoc)).app idT) ≪≫
      (Cat.Hom.toNatIso (FY.mapComp g.op.toLoc cw.op.toLoc)).symm.app
        ((tY.app (.mk (op T))).toFunctor.obj idT) ≪≫
      eqToIso (by rw [hcomm] : (FY.map (cw ≫ g).op.toLoc).toFunctor.obj ((tY.app (.mk (op T))).toFunctor.obj idT) = (FY.map (rw_ ≫ cgw).op.toLoc).toFunctor.obj ((tY.app (.mk (op T))).toFunctor.obj idT)) ≪≫
      (Cat.Hom.toNatIso (FY.mapComp cgw.op.toLoc rw_.op.toLoc)).app
        ((tY.app (.mk (op T))).toFunctor.obj idT)
  -- Step 3: Generic point η_Z of |Z| and lift to u ∈ U with pX u = Z.W.pointsMap η_Z.
  have hηZ_lift : ∃ (η_Z : dmFiniteTypeProperStacks.points Z.W.toStack) (u : U),
      IsGenericPoint η_Z Set.univ ∧
      dmFiniteTypeProperStacks.pointOfScheme X.X U pX u = Z.W.pointsMap η_Z := by
    obtain ⟨A_Z, a_Z, haZE, haZS⟩ := Z.etaleAtlas_exists
    let A_Z_sm : SmoothAtlas Z.W.toStack.toSchPseudofunctor :=
      ⟨A_Z, a_Z, hEtaleToSmooth a_Z haZE, haZS⟩
    have haZ_cont : Continuous (StackPoints.ofScheme a_Z) :=
      smoothAtlas_pointOfScheme_continuous Z.W.toStack A_Z_sm
    have haZ_open : IsOpenMap (StackPoints.ofScheme a_Z) :=
      smoothAtlas_pointOfScheme_isOpenMap Z.W.toStack A_Z_sm
    have haZ_surj : Function.Surjective (StackPoints.ofScheme a_Z) :=
      smoothAtlas_pointOfScheme_surjective Z.W.toStack A_Z_sm
    have hAZ_noeth : IsLocallyNoetherian A_Z := by
      have hZ_props := closedSubstack_inherits_stack_properties X Z
      have hZ_lft : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack (Z.W.toStackOver X) := by
        rcases hZ_props.2.2 with ⟨hAlg, A, -, hLFT⟩
        exact ⟨hAlg, A, hLFT⟩
      let sAZ : A_Z ⟶ B := (Z.W.toStackOver X).str ((a_Z.app (.mk (op A_Z))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (A_Z ⟶ A_Z)) from ⟨⟨𝟙 A_Z⟩⟩))
      have hsAZ_lft : LocallyOfFiniteType sAZ :=
        ((finite_type_atlas_criterion (Z.W.toStackOver X) hZ_props.1.isAlgebraicStack).1.mpr
          hZ_lft) A_Z_sm
      exact LocallyOfFiniteType.isLocallyNoetherian sAZ
    haveI : IrreducibleSpace (dmFiniteTypeProperStacks.points Z.W.toStack) := Z.irreducible
    obtain ⟨z0⟩ := (inferInstance : Nonempty (dmFiniteTypeProperStacks.points Z.W.toStack))
    obtain ⟨x0, -⟩ := haZ_surj z0
    obtain ⟨idx, y0, -⟩ := A_Z.affineCover.exists_eq x0
    let S₀ : Scheme.{u} := A_Z.affineCover.X idx
    let j₀ : S₀ ⟶ A_Z := A_Z.affineCover.f idx
    have hS₀_noeth : IsLocallyNoetherian S₀ := LocallyOfFiniteType.isLocallyNoetherian j₀
    haveI : IsNoetherianRing Γ(S₀, ⊤) := IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top S₀⟩
    have hS₀_space : TopologicalSpace.NoetherianSpace S₀ := noetherianSpace_of_isAffine
    let φ₀ : S₀ → dmFiniteTypeProperStacks.points Z.W.toStack :=
      fun s => StackPoints.ofScheme a_Z (j₀ s)
    have hφ₀_cont : Continuous φ₀ := haZ_cont.comp j₀.continuous
    have hφ₀_open : IsOpenMap φ₀ := haZ_open.comp j₀.isOpenEmbedding.isOpenMap
    have hφ₀_dense : closure (φ₀ '' Set.univ) = Set.univ := by
      have hopen : IsOpen (φ₀ '' Set.univ) := hφ₀_open Set.univ isOpen_univ
      have hne : (φ₀ '' Set.univ).Nonempty := ⟨φ₀ y0, y0, Set.mem_univ _, rfl⟩
      exact (hopen.dense hne).closure_eq
    have hfin₀ : (irreducibleComponents S₀).Finite :=
      TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
    have hunion₀ : Set.univ = ⋃ C ∈ irreducibleComponents S₀, closure (φ₀ '' C) := by
      rw [← hφ₀_dense, ← Set.Finite.closure_biUnion hfin₀, ← Set.image_iUnion₂]
      congr 2
      rw [← Set.sUnion_eq_biUnion]
      exact sUnion_irreducibleComponents.symm
    have hC_ex : ∃ C ∈ irreducibleComponents S₀, Set.univ ⊆ closure (φ₀ '' C) := by
      have hcov : (Set.univ : Set (dmFiniteTypeProperStacks.points Z.W.toStack)) ⊆
          ⋃ C ∈ hfin₀.toFinset, closure (φ₀ '' C) := by
        have htoFin : (⋃ C ∈ hfin₀.toFinset, closure (φ₀ '' C)) = ⋃ C ∈ irreducibleComponents S₀, closure (φ₀ '' C) := by
          congr 1
          ext C
          simp [Set.Finite.mem_toFinset]
        rw [htoFin, ← hunion₀]
      have hstep : ∀ s : Finset (Set S₀),
          (Set.univ : Set (dmFiniteTypeProperStacks.points Z.W.toStack)) ⊆
            ⋃ C ∈ s, closure (φ₀ '' C) →
          ∃ C ∈ s, Set.univ ⊆ closure (φ₀ '' C) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          intro h
          exfalso
          simpa using h (Set.mem_univ z0)
        | insert a s _ ih =>
          intro h
          have hu : (Set.univ : Set _) ⊆ closure (φ₀ '' a) ∪ ⋃ C ∈ s, closure (φ₀ '' C) := by
            intro x hx
            simpa using h hx
          have hc2 : IsClosed (⋃ C ∈ s, closure (φ₀ '' C)) :=
            isClosed_biUnion_finset (fun _ _ => isClosed_closure)
          rcases isPreirreducible_iff_isClosed_union_isClosed.mp
              (IrreducibleSpace.isIrreducible_univ _).isPreirreducible
              (closure (φ₀ '' a)) (⋃ C ∈ s, closure (φ₀ '' C))
              isClosed_closure hc2 hu with ha | hs
          · exact ⟨a, Finset.mem_insert_self _ _, ha⟩
          · obtain ⟨C, hCs, hC⟩ := ih hs
            exact ⟨C, Finset.mem_insert_of_mem hCs, hC⟩
      obtain ⟨C, hCs, hC⟩ := hstep hfin₀.toFinset hcov
      exact ⟨C, hfin₀.mem_toFinset.mp hCs, hC⟩
    obtain ⟨C, hCmem, hCsub⟩ := hC_ex
    obtain ⟨ξ₀, hξ₀⟩ := QuasiSober.sober hCmem.1
      (isClosed_of_mem_irreducibleComponents C hCmem)
    let ξ : A_Z := j₀ ξ₀
    let η_Z : dmFiniteTypeProperStacks.points Z.W.toStack := StackPoints.ofScheme a_Z ξ
    have hηZ_gen : IsGenericPoint η_Z Set.univ := by
      rw [IsGenericPoint]
      apply Set.Subset.antisymm (Set.subset_univ _)
      refine hCsub.trans ?_
      rw [← hξ₀]
      have hsubset : φ₀ '' {ξ₀} ⊆ {η_Z} := by
        rw [Set.image_singleton]
      exact (closure_minimal (image_closure_subset_closure_image hφ₀_cont) isClosed_closure).trans
        (closure_mono hsubset)
    -- Lift η_Z to a point u ∈ U via htS and smoothAtlas_pointOfScheme_surjective on P = X ×_Y T.
    let S : Scheme.{u} := Spec (A_Z.residueField ξ)
    let hS : IsSpecOfField S := ⟨A_Z.residueField ξ, Field.toIsField _, ⟨Iso.refl _⟩⟩
    let cξ : S ⟶ A_Z := A_Z.fromSpecResidueField ξ
    let h_cξ : StackInGroupoids.Hom (schemeStack S) (schemeStack A_Z) :=
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map cξ)
    let z_S : StackInGroupoids.Hom (schemeStack S) Z.W.toStack := h_cξ.vcomp a_Z
    let Z_incl : StackInGroupoids.Hom Z.W.toStack X.X := (Z.W.inclusionOver X).left
    let x_S : StackInGroupoids.Hom (schemeStack S) X.X := z_S.vcomp Z_incl
    let y_S : StackInGroupoids.Hom (schemeStack S) Y.X := x_S.vcomp f.left
    have hy_S_inV : ∀ (T' : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (w : (schemeStack S).toSchPseudofunctor.obj T'),
        V.W.objects.prop T' ((y_S.app T').toFunctor.obj w) := by
      intro T' w
      exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T'
        ((x_S.app T').toFunctor.obj w) ((z_S.app T').toFunctor.obj w).property
    let v_S : StackInGroupoids.Hom (schemeStack S) V.W.toStack := V.W.lift y_S hy_S_inV
    obtain ⟨R, π, hπSurj⟩ := htS.2.2 S v_S
    let q_S : π.U ⟶ S := yoneda.preimage (π.a ≫ R.toBase)
    let q_T : π.U ⟶ T := yoneda.preimage (π.a ≫ R.toSource)
    have : Surjective q_S := hπSurj
    obtain ⟨s0⟩ := (inferInstance : Nonempty S)
    obtain ⟨e, he⟩ := (Surjective.surj (f := q_S) s0)
    let L : Scheme.{u} := Spec (π.U.residueField e)
    let hL : IsSpecOfField L := ⟨π.U.residueField e, Field.toIsField _, ⟨Iso.refl _⟩⟩
    let ce : L ⟶ π.U := π.U.fromSpecResidueField e
    let i_S : L ⟶ S := ce ≫ q_S
    let j_T : L ⟶ T := ce ≫ q_T
    let aL : yoneda.obj L ⟶ R.space := yoneda.map ce ≫ π.a
    have haL_base : aL ≫ R.toBase = yoneda.map i_S := by
      simp [aL, i_S, q_S, Category.assoc]
    have haL_src : aL ≫ R.toSource = yoneda.map j_T := by
      simp [aL, j_T, q_T, Category.assoc]
    let xL : R.space.obj (op L) := aL.app (op L) (𝟙 L)
    let c := (R.equiv (op L)).obj
      (show ULift.{u + 1} (Discrete (R.space.obj (op L))) from ⟨⟨xL⟩⟩)
    have hcfst : pt (yoneda.obj T) c.fst = j_T := by
      have h := congrArg (fun φ : yoneda.obj L ⟶ yoneda.obj T => φ.app (op L) (𝟙 L)) haL_src
      exact h
    have hcsnd : pt (yoneda.obj S) c.snd = i_S := by
      have h := congrArg (fun φ : yoneda.obj L ⟶ yoneda.obj S => φ.app (op L) (𝟙 L)) haL_base
      simpa [SpaceRep.toBase, hE, xL, c] using h
    have hfst_eq : c.fst = (show ULift.{u + 1} (Discrete (L ⟶ T)) from ⟨⟨j_T⟩⟩) := by
      rcases h : c.fst with ⟨⟨m⟩⟩
      rw [h] at hcfst
      exact congrArg (fun m' : L ⟶ T => (⟨⟨m'⟩⟩ : ULift.{u + 1} (Discrete (L ⟶ T)))) hcfst
    have hsnd_eq : c.snd = (show ULift.{u + 1} (Discrete (L ⟶ S)) from ⟨⟨i_S⟩⟩) := by
      rcases h : c.snd with ⟨⟨m⟩⟩
      rw [h] at hcsnd
      exact congrArg (fun m' : L ⟶ S => (⟨⟨m'⟩⟩ : ULift.{u + 1} (Discrete (L ⟶ S)))) hcsnd
    have hisoV : (v_S.app (.mk (op L))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (L ⟶ S)) from ⟨⟨i_S⟩⟩) ≅
        (t.app (.mk (op L))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (L ⟶ T)) from ⟨⟨j_T⟩⟩) :=
      (v_S.app (.mk (op L))).toFunctor.mapIso (eqToIso hsnd_eq.symm) ≪≫
        c.iso.symm ≪≫
        (t.app (.mk (op L))).toFunctor.mapIso (eqToIso hfst_eq)
    have hisoY : (f.left.app (.mk (op L))).toFunctor.obj
          ((x_S.app (.mk (op L))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (L ⟶ S)) from ⟨⟨i_S⟩⟩)) ≅
        (tY.app (.mk (op L))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (L ⟶ T)) from ⟨⟨j_T⟩⟩) :=
      (V_incl.app (.mk (op L))).toFunctor.mapIso hisoV
    let P : StackInGroupoids.{u} := twoFibreProductStack f.left tY
    let pP : StackInGroupoids.Hom (schemeStack U) P := p
    let objP : P.toSchPseudofunctor.obj (.mk (op L)) :=
      ⟨(x_S.app (.mk (op L))).toFunctor.obj ⟨⟨i_S⟩⟩, ⟨⟨j_T⟩⟩, hisoY⟩
    let zP : dmFiniteTypeProperStacks.points P :=
      (Quot.mk _ ⟨L, hL, objP⟩ : StackPoints P)
    let A_P : SmoothAtlas P.toSchPseudofunctor :=
      ⟨U, pP, hEtaleToSmooth pP hpE, hpS⟩
    obtain ⟨u, huP⟩ := smoothAtlas_pointOfScheme_surjective P A_P zP
    obtain ⟨pr₁_pts, -, hpr₁_field⟩ :=
      stackPoints_map_continuous (X := P) (Y := X.X) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left tY)
    have hu_eq : dmFiniteTypeProperStacks.pointOfScheme X.X U pX u = Z.W.pointsMap η_Z := by
      have h1 : pr₁_pts (StackPoints.ofScheme pP u) = StackPoints.ofScheme pX u := by
        let cu := U.fromSpecResidueField u
        let LU := Spec (U.residueField u)
        let hLU : IsSpecOfField LU := ⟨U.residueField u, Field.toIsField _, ⟨Iso.refl _⟩⟩
        have hLHS := hpr₁_field ⟨LU, hLU,
          (P.toSchPseudofunctor.map cu.op.toLoc).toFunctor.obj
            ((pP.app (.mk (op U))).toFunctor.obj ⟨⟨𝟙 U⟩⟩)⟩
        change pr₁_pts (Quot.mk _ ⟨LU, hLU,
          (P.toSchPseudofunctor.map cu.op.toLoc).toFunctor.obj
            ((pP.app (.mk (op U))).toFunctor.obj ⟨⟨𝟙 U⟩⟩)⟩) = _
        rw [hLHS]
        refine Quot.sound ⟨LU, hLU, 𝟙 LU, 𝟙 LU, ⟨?_⟩⟩
        exact (Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapId (.mk (op LU)))).app _ ≪≫
          (Cat.Hom.toNatIso ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left tY).naturality
            cu.op.toLoc)).symm.app _ ≪≫
          (Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapId (.mk (op LU)))).symm.app _
      have h2 : pr₁_pts zP =
          (Quot.mk _ ⟨L, hL, (x_S.app (.mk (op L))).toFunctor.obj ⟨⟨i_S⟩⟩⟩ :
            StackPoints X.X) :=
        hpr₁_field ⟨L, hL, objP⟩
      have h3 : dmFiniteTypeProperStacks.pointOfScheme X.X U pX u =
          (Quot.mk _ ⟨L, hL, (x_S.app (.mk (op L))).toFunctor.obj ⟨⟨i_S⟩⟩⟩ :
            StackPoints X.X) := by
        have huP' : StackPoints.ofScheme pP u = zP := huP
        change StackPoints.ofScheme pX u = _
        rw [← h1, huP', h2]
      rw [h3]
      refine Quot.sound ⟨L, hL, 𝟙 L, i_S, ⟨?_⟩⟩
      let FX := X.X.toSchPseudofunctor
      let aZX : StackInGroupoids.Hom (schemeStack A_Z) X.X := a_Z.vcomp Z_incl
      have hobjL : (x_S.app (.mk (op L))).toFunctor.obj ⟨⟨i_S⟩⟩ =
          (aZX.app (.mk (op L))).toFunctor.obj
            ((schemeStack A_Z).toSchPseudofunctor.map (i_S ≫ cξ).op.toLoc |>.toFunctor.obj
              (show ULift.{u + 1} (Discrete (A_Z ⟶ A_Z)) from ⟨⟨𝟙 A_Z⟩⟩)) := rfl
      exact (Cat.Hom.toNatIso (FX.mapId (.mk (op L)))).app _ ≪≫
        eqToIso hobjL ≪≫
        (Cat.Hom.toNatIso (aZX.naturality (i_S ≫ cξ).op.toLoc)).app
          (show ULift.{u + 1} (Discrete (A_Z ⟶ A_Z)) from ⟨⟨𝟙 A_Z⟩⟩) ≪≫
        (Cat.Hom.toNatIso (FX.mapComp cξ.op.toLoc i_S.op.toLoc)).app
          ((aZX.app (.mk (op A_Z))).toFunctor.obj ⟨⟨𝟙 A_Z⟩⟩)
    exact ⟨η_Z, u, hηZ_gen, hu_eq⟩
  obtain ⟨η_Z, u, hηZ_gen, hu_eq⟩ := hηZ_lift
  -- Step 4: Find a generization y ⤳ g u in T whose image in |Y| is not in Set.range W.pointsMap.
  have hy_exists : ∃ y : T, y ⤳ g u ∧
      dmFiniteTypeProperStacks.pointOfScheme Y.X T tY y ∉ Set.range W.pointsMap := by
    let S_W : Set T :=
      (dmFiniteTypeProperStacks.pointOfScheme Y.X T tY) ⁻¹' (Set.range W.pointsMap)
    have hW_closed : IsClosed (Set.range W.pointsMap) := ClosedSubstack.pointsMap_isClosed_range W
    have htY_cont : Continuous (dmFiniteTypeProperStacks.pointOfScheme Y.X T tY) :=
      continuous_iSup_rng (i := T) (continuous_iSup_rng (i := tY) continuous_coinduced_rng)
    have hSW_closed : IsClosed S_W := hW_closed.preimage htY_cont
    have hSWc_open : IsOpen S_Wᶜ := hSW_closed.isOpen_compl
    have hV_open_comp : ∀ y₁ : T,
        V.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme V.W.toStack T t y₁) =
          dmFiniteTypeProperStacks.pointOfScheme Y.X T tY y₁ := fun _ => rfl
    -- Show S_Wᶜ is dense in T using openness of t : T → |V| and irreducibility of |V|.
    have hSWc_dense : Dense S_Wᶜ := by
      rw [dense_iff_inter_open]
      intro O hO_open hO_ne
      have ht_open : IsOpenMap (StackPoints.ofScheme t) :=
        smoothAtlas_pointOfScheme_isOpenMap V.W.toStack A_T
      have hOV_open : IsOpen (StackPoints.ofScheme t '' O) := ht_open O hO_open
      have hOV_ne : (StackPoints.ofScheme t '' O).Nonempty := hO_ne.image _
      let W_in_V : Set (dmFiniteTypeProperStacks.points V.W.toStack) :=
        V.W.pointsMap ⁻¹' (Set.range W.pointsMap)
      have hWinV_closed : IsClosed W_in_V :=
        hW_closed.preimage V.W.pointsMap_embedding.continuous
      have hWinVc_ne : W_in_Vᶜ.Nonempty := by
        by_contra hEmpty
        rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hEmpty
        apply hnotVW
        intro T' x hx
        have hmem := IntegralClosedSubstack.map_mem_of_fieldPoints V V_incl W (fun a => by
          have haV : (show dmFiniteTypeProperStacks.points V.W.toStack from
              Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈ W_in_V := by
            rw [hEmpty]; trivial
          have haVrange : V.W.pointsMap (show dmFiniteTypeProperStacks.points V.W.toStack from
              Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈ Set.range W.pointsMap := haV
          rcases haVrange with ⟨q, hq⟩
          obtain ⟨b, rfl⟩ := Quot.exists_rep q
          exact ClosedSubstack.mem_of_points_eq W ⟨a.S, a.isSpecOfField, a.x.obj⟩
            ⟨b.S, b.isSpecOfField, b.x.obj⟩ hq.symm b.x.property) T' ⟨x, hx⟩
        exact hmem
      haveI : IrreducibleSpace (StackPoints V.W.toStack) := V.irreducible
      obtain ⟨v, -, ⟨y₁, hy₁O, rfl⟩, hv_notW⟩ :=
        (IrreducibleSpace.isIrreducible_univ _).isPreirreducible _ _ hOV_open
          hWinV_closed.isOpen_compl
          (hOV_ne.mono (Set.subset_inter (Set.subset_univ _) le_rfl))
          (hWinVc_ne.mono (Set.subset_inter (Set.subset_univ _) le_rfl))
      refine ⟨y₁, hy₁O, ?_⟩
      intro hy₁W
      apply hv_notW
      have h1 : V.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme V.W.toStack T t y₁) ∈ Set.range W.pointsMap := by
        rw [hV_open_comp y₁]
        exact hy₁W
      exact h1
    -- Work on an affine open neighborhood of g u in locally Noetherian T.
    obtain ⟨idx, z₁, hz₁⟩ := T.affineCover.exists_eq (g u)
    let S₁ : Scheme.{u} := T.affineCover.X idx
    let j₁ : S₁ ⟶ T := T.affineCover.f idx
    have hS₁_noeth : IsLocallyNoetherian S₁ := LocallyOfFiniteType.isLocallyNoetherian j₁
    haveI : IsNoetherianRing Γ(S₁, ⊤) := IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top S₁⟩
    have hS₁_space : TopologicalSpace.NoetherianSpace S₁ := noetherianSpace_of_isAffine
    let O₁ : Set S₁ := j₁ ⁻¹' S_Wᶜ
    have hO₁_open : IsOpen O₁ := hSWc_open.preimage j₁.continuous
    have hO₁_dense : Dense O₁ := by
      rw [dense_iff_inter_open]
      intro U₁ hU₁_open hU₁_ne
      have hU_open : IsOpen (j₁ '' U₁) := j₁.isOpenEmbedding.isOpenMap U₁ hU₁_open
      have hU_ne : (j₁ '' U₁).Nonempty := hU₁_ne.image _
      obtain ⟨_, ⟨x₁, hx₁U, rfl⟩, hx₁SWc⟩ := dense_iff_inter_open.mp hSWc_dense _ hU_open hU_ne
      exact ⟨x₁, hx₁U, hx₁SWc⟩
    have hz₁_cl : z₁ ∈ closure O₁ := by
      rw [hO₁_dense.closure_eq]; trivial
    have hfin₁ : (irreducibleComponents S₁).Finite :=
      TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
    have hcl_eq : closure O₁ = ⋃ C ∈ irreducibleComponents S₁, closure (O₁ ∩ C) := by
      rw [← Set.Finite.closure_biUnion hfin₁, ← Set.inter_iUnion₂]
      congr 1
      rw [← Set.sUnion_eq_biUnion, sUnion_irreducibleComponents, Set.inter_univ]
    rw [hcl_eq, Set.mem_iUnion₂] at hz₁_cl
    obtain ⟨C, hCmem, hz₁C⟩ := hz₁_cl
    have hO₁C_ne : (O₁ ∩ C).Nonempty := by
      by_contra hE
      rw [Set.not_nonempty_iff_eq_empty] at hE
      rw [hE, closure_empty] at hz₁C
      exact hz₁C
    obtain ⟨y₁, hy₁_gen⟩ := QuasiSober.sober hCmem.1
      (isClosed_of_mem_irreducibleComponents C hCmem)
    have hy₁_O₁ : y₁ ∈ O₁ := by
      by_contra hy₁_not
      have hsub : C ⊆ O₁ᶜ := by
        rw [← hy₁_gen]
        exact closure_minimal (Set.singleton_subset_iff.mpr hy₁_not) hO₁_open.isClosed_compl
      obtain ⟨w₁, hw₁O, hw₁C⟩ := hO₁C_ne
      exact hsub hw₁C hw₁O
    have hy₁_spec : y₁ ⤳ z₁ := by
      rw [specializes_iff_mem_closure, hy₁_gen]
      have hz₁_clC : z₁ ∈ closure C := closure_mono Set.inter_subset_right hz₁C
      rwa [(isClosed_of_mem_irreducibleComponents C hCmem).closure_eq] at hz₁_clC
    refine ⟨j₁ y₁, ?_, hy₁_O₁⟩
    rw [← hz₁]
    exact hy₁_spec.map j₁.continuous
  obtain ⟨y, hy_spec, hy_notW⟩ := hy_exists
  -- Step 5: Lift y ⤳ g u along flat g : U ⟶ T to u' ⤳ u with g u' = y.
  obtain ⟨u', hu'_spec, hu'_g⟩ := hg_gen hy_spec
  -- Step 6: Build Z' from K = closure {pX u'} in |X| and contradict maximality of Z.
  let K : Set (dmFiniteTypeProperStacks.points X.X) :=
    closure {dmFiniteTypeProperStacks.pointOfScheme X.X U pX u'}
  have hK_closed : IsClosed K := isClosed_closure
  have hK_irr : IsIrreducible K := isIrreducible_singleton.closure
  obtain ⟨Z', hZ'_pts⟩ :=
    exists_integralClosedSubstack_of_isClosed_of_isIrreducible X hX K hK_closed hK_irr
  have hZ'_inV : IsContainedInInverseImage f.left V.W Z'.W := by
    apply (isContainedInInverseImage_iff f.left V.W Z'.W).mpr
    intro T' x hx
    exact IntegralClosedSubstack.map_mem_of_fieldPoints Z'
      ((Z'.W.inclusionOver X).left.vcomp f.left) V.W (fun a => by
        have haK : (show dmFiniteTypeProperStacks.points X.X from
            Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩) ∈ K :=
          (hZ'_pts ⟨a.S, a.isSpecOfField, a.x.obj⟩).mp a.x.property
        have hpre_closed : IsClosed (f_pts ⁻¹' Set.range V.W.pointsMap) :=
          (ClosedSubstack.pointsMap_isClosed_range V.W).preimage hf_cont
        have hu'_inV : dmFiniteTypeProperStacks.pointOfScheme X.X U pX u' ∈
            f_pts ⁻¹' Set.range V.W.pointsMap := by
          change f_pts (dmFiniteTypeProperStacks.pointOfScheme X.X U pX u') ∈
            Set.range V.W.pointsMap
          rw [hf_compat u']
          exact ⟨dmFiniteTypeProperStacks.pointOfScheme V.W.toStack T t (g u'), rfl⟩
        have hK_sub : K ⊆ f_pts ⁻¹' Set.range V.W.pointsMap :=
          closure_minimal (Set.singleton_subset_iff.mpr hu'_inV) hpre_closed
        rcases hK_sub haK with ⟨q, hq⟩
        obtain ⟨b, rfl⟩ := Quot.exists_rep q
        have hfa : f_pts (show dmFiniteTypeProperStacks.points X.X from
            Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩) =
          (show dmFiniteTypeProperStacks.points Y.X from
            Quot.mk _ ⟨a.S, a.isSpecOfField, (f.left.app ⟨op a.S⟩).toFunctor.obj a.x.obj⟩) :=
          hf_field ⟨a.S, a.isSpecOfField, a.x.obj⟩
        rw [hfa] at hq
        exact ClosedSubstack.mem_of_points_eq V.W
          ⟨a.S, a.isSpecOfField, (f.left.app ⟨op a.S⟩).toFunctor.obj a.x.obj⟩
          ⟨b.S, b.isSpecOfField, b.x.obj⟩ hq.symm b.x.property) T' ⟨x, hx⟩
  have hZ_le_Z' : Z.W ≤ Z'.W := by
    apply ClosedSubstack.le_iff.mpr
    intro T' x hx
    exact IntegralClosedSubstack.map_mem_of_fieldPoints Z (Z.W.inclusionOver X).left Z'.W
      (fun a => by
        change Z'.W.objects.prop ⟨op a.S⟩ a.x.obj
        rw [hZ'_pts ⟨a.S, a.isSpecOfField, a.x.obj⟩]
        have hpX_cont : Continuous (dmFiniteTypeProperStacks.pointOfScheme X.X U pX) :=
          continuous_iSup_rng (i := U) (continuous_iSup_rng (i := pX) continuous_coinduced_rng)
        have hηZ_inK : Z.W.pointsMap η_Z ∈ K := by
          rw [← hu_eq]
          exact specializes_iff_mem_closure.mp (hu'_spec.map hpX_cont)
        have hpreK_closed : IsClosed (Z.W.pointsMap ⁻¹' K) :=
          hK_closed.preimage Z.W.pointsMap_embedding.continuous
        have hpreK_univ : Set.univ ⊆ Z.W.pointsMap ⁻¹' K := by
          rw [← hηZ_gen]
          exact closure_minimal (Set.singleton_subset_iff.mpr hηZ_inK) hpreK_closed
        exact hpreK_univ (Set.mem_univ (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩ :
          dmFiniteTypeProperStacks.points Z.W.toStack))) T' ⟨x, hx⟩
  have hZ'_le_Z : Z'.W ≤ Z.W := hZ.2 Z' hZ'_inV hZ_le_Z'
  -- Evaluate at the field point of u' to obtain a contradiction with hy_notW.
  have hContra_u' : dmFiniteTypeProperStacks.pointOfScheme Y.X T tY y ∈ Set.range W.pointsMap := by
    rw [← hu'_g, ← hf_compat u']
    let a' : StackFieldPoint X.X.toSchPseudofunctor :=
      ⟨Spec (U.residueField u'),
        ⟨U.residueField u', Field.toIsField _, ⟨Iso.refl _⟩⟩,
        (X.X.toSchPseudofunctor.map (U.fromSpecResidueField u').op.toLoc).toFunctor.obj
          ((pX.app (.mk (op U))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))⟩
    have ha'_inK : (show dmFiniteTypeProperStacks.points X.X from
        Quot.mk _ ⟨a'.S, a'.isSpecOfField, a'.x⟩) ∈ K :=
      subset_closure rfl
    have ha'_Z' : Z'.W.objects.prop ⟨op a'.S⟩ a'.x := (hZ'_pts a').mpr ha'_inK
    have ha'_Z : Z.W.objects.prop ⟨op a'.S⟩ a'.x := ClosedSubstack.le_iff.mp hZ'_le_Z ⟨op a'.S⟩ a'.x ha'_Z'
    have ha'_W : W.objects.prop ⟨op a'.S⟩ ((f.left.app ⟨op a'.S⟩).toFunctor.obj a'.x) :=
      (isContainedInInverseImage_iff f.left W Z.W).mp hZW ⟨op a'.S⟩ a'.x ha'_Z
    have hfa' : f_pts (dmFiniteTypeProperStacks.pointOfScheme X.X U pX u') =
        (show dmFiniteTypeProperStacks.points Y.X from
          Quot.mk _ ⟨a'.S, a'.isSpecOfField, (f.left.app ⟨op a'.S⟩).toFunctor.obj a'.x⟩) :=
      hf_field a'
    rw [hfa']
    exact ⟨Quot.mk _ ⟨a'.S, a'.isSpecOfField, ⟨(f.left.app ⟨op a'.S⟩).toFunctor.obj a'.x, ha'_W⟩⟩,
      rfl⟩
  exact hy_notW hContra_u'

end HodgeAtoms.Stack
