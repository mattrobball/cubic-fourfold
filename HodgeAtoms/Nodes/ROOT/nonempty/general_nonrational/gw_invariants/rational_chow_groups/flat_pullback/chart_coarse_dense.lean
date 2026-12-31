module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».stack_layer.points_topology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.components_dominate
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_spaces_modification_pointwise
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_integral_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.integral_points_generic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_injective.coarse_map_point_homeomorphism

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Flatness makes a reduced inverse-image component dominate its target substack, so
the composite of the selected dense coarse open of the component with the induced
coarse-space morphism has dense range on points. -/
@[blueprint "flat_pullback_chart_coarse_dense"]
theorem flatPullback_chart_coarse_dense
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (W : IntegralClosedSubstack Y)
    (Z : IntegralClosedSubstack X)
    (hZ : IsInverseImageComponent f W Z)
    (fZ : StackOver.Hom (Z.W.toStackOver X) (W.W.toStackOver Y))
    (hfZmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (fZ.left.vcomp (ClosedSubstack.inclusionOver Y W.W).left)
      ((ClosedSubstack.inclusionOver X Z.W).left.vcomp f.left))) :
    let AW := selectedCoarseDenseAffineOpen Y W
    let AZ := selectedCoarseDenseAffineOpen X Z
    ∀ (c : AZ.1 ⟶ AW.1),
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (AZ.2.1.left.vcomp (HodgeAtoms.Stack.ofPresheafHom c.left.hom))
        (fZ.left.vcomp AW.2.1.left)) →
      DenseRange (Points.map (AZ.2.2.2.1 ≫ c.left.hom)) := by
  intro AW AZ c hcmod
  classical
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
    dmFiniteTypeProperStacks.pointsTopology X.X
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
    dmFiniteTypeProperStacks.pointsTopology Y.X
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points Z.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology Z.W.toStack
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology W.W.toStack
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points (Z.W.toStackOver X).toOver.left) :=
    dmFiniteTypeProperStacks.pointsTopology _
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points (W.W.toStackOver Y).toOver.left) :=
    dmFiniteTypeProperStacks.pointsTopology _
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points (Z.W.toStackOver X).X) :=
    dmFiniteTypeProperStacks.pointsTopology _
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points (W.W.toStackOver Y).X) :=
    dmFiniteTypeProperStacks.pointsTopology _
  have hjdense : DenseRange (Points.map AZ.2.2.2.1) := AZ.2.2.2.2.2.2.2.2.2.2
  have hZprops : IsDeligneMumford (Z.W.toStackOver X).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (Z.W.toStackOver X) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (Z.W.toStackOver X) :=
    ⟨AZ.2.2.2.2.1, AZ.2.2.2.2.2.1, AZ.2.2.2.2.2.2.1⟩
  have hWprops : IsDeligneMumford (W.W.toStackOver Y).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (W.W.toStackOver Y) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (W.W.toStackOver Y) :=
    ⟨AW.2.2.2.2.1, AW.2.2.2.2.2.1, AW.2.2.2.2.2.2.1⟩
  obtain ⟨eZ, heZ⟩ := coarseMap_pointsHomeomorph hZprops AZ.1 AZ.2.1
    AZ.2.2.2.2.2.2.2.1
  obtain ⟨eW, heW⟩ := coarseMap_pointsHomeomorph hWprops AW.1 AW.2.1
    AW.2.2.2.2.2.2.2.1
  obtain ⟨f_pts, hf_cont, hf_field⟩ := stackPoints_map_continuous (X := X.X) (Y := Y.X) f.left
  obtain ⟨ηZ, hηZ⟩ := integral_points_generic Z
  have hgenW : IsGenericPoint (stackPointsMap fZ.left ηZ) Set.univ := by
    let K : Set (dmFiniteTypeProperStacks.points Y.X) :=
      closure {f_pts (Z.W.pointsMap ηZ)}
    have hKclosed : IsClosed K := isClosed_closure
    have hKirr : IsIrreducible K := isIrreducible_singleton.closure
    obtain ⟨V₀, hV₀pts⟩ :=
      exists_integralClosedSubstack_of_isClosed_of_isIrreducible Y hY K hKclosed hKirr
    have hZV₀ : IsContainedInInverseImage f.left V₀.W Z.W := by
      apply (isContainedInInverseImage_iff f.left V₀.W Z.W).mpr
      intro T x hx
      refine IntegralClosedSubstack.map_mem_of_fieldPoints Z
        ((Z.W.inclusionOver X).left.vcomp f.left) V₀.W (fun a => ?_) T ⟨x, hx⟩
      change V₀.W.objects.prop ⟨op a.S⟩ ((f.left.app ⟨op a.S⟩).toFunctor.obj a.x.obj)
      rw [hV₀pts ⟨a.S, a.isSpecOfField, (f.left.app ⟨op a.S⟩).toFunctor.obj a.x.obj⟩]
      let qZ : dmFiniteTypeProperStacks.points Z.W.toStack :=
        Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩
      have hq_mem : qZ ∈ closure ({ηZ} : Set _) := by
        have hclos : closure ({ηZ} :
            Set (dmFiniteTypeProperStacks.points Z.W.toStack)) = Set.univ := hηZ
        rw [hclos]
        exact Set.mem_univ _
      have hcont_comp : Continuous (f_pts ∘ Z.W.pointsMap) :=
        hf_cont.comp Z.W.pointsMap_embedding.continuous
      have hImg : (f_pts ∘ Z.W.pointsMap) qZ ∈ K := by
        have h1 := image_closure_subset_closure_image hcont_comp ⟨qZ, hq_mem, rfl⟩
        simpa [K, Set.image_singleton] using h1
      have hEqPt : (f_pts ∘ Z.W.pointsMap) qZ =
          (show dmFiniteTypeProperStacks.points Y.X from
            Quot.mk _ ⟨a.S, a.isSpecOfField, (f.left.app ⟨op a.S⟩).toFunctor.obj a.x.obj⟩) :=
        hf_field ⟨a.S, a.isSpecOfField, a.x.obj⟩
      rwa [← hEqPt]
    have hV₀le : ∀ D : ClosedSubstack Y.X, IsContainedInInverseImage f.left D Z.W →
        V₀.W ≤ D := by
      intro D hUD
      have hη_inD : f_pts (Z.W.pointsMap ηZ) ∈ Set.range D.pointsMap := by
        obtain ⟨⟨S, hS, u⟩, hu⟩ := Quot.exists_rep (show StackPoints Z.W.toStack from ηZ)
        have hpt : Z.W.pointsMap ηZ =
            (show dmFiniteTypeProperStacks.points X.X from Quot.mk _ ⟨S, hS, u.obj⟩) := by
          rw [← hu]
          rfl
        rw [hpt, hf_field ⟨S, hS, u.obj⟩]
        have huD : D.objects.prop ⟨op S⟩ ((f.left.app ⟨op S⟩).toFunctor.obj u.obj) :=
          (isContainedInInverseImage_iff f.left D Z.W).mp hUD ⟨op S⟩ u.obj u.property
        exact ⟨Quot.mk _ ⟨S, hS, ⟨(f.left.app ⟨op S⟩).toFunctor.obj u.obj, huD⟩⟩, rfl⟩
      have hK_sub : K ⊆ Set.range D.pointsMap :=
        closure_minimal (Set.singleton_subset_iff.mpr hη_inD)
          (ClosedSubstack.pointsMap_isClosed_range D)
      intro T x hx
      refine IntegralClosedSubstack.map_mem_of_fieldPoints V₀ (V₀.W.inclusionOver Y).left D
        (fun a => ?_) T ⟨x, hx⟩
      have haK : (show dmFiniteTypeProperStacks.points Y.X from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩) ∈ K :=
        (hV₀pts ⟨a.S, a.isSpecOfField, a.x.obj⟩).mp a.x.property
      obtain ⟨q, hq⟩ := hK_sub haK
      obtain ⟨b, rfl⟩ := Quot.exists_rep (show StackPoints D.toStack from q)
      exact ClosedSubstack.mem_of_points_eq D ⟨a.S, a.isSpecOfField, a.x.obj⟩
        ⟨b.S, b.isSpecOfField, b.x.obj⟩ hq.symm b.x.property
    have hV₀W : V₀.W ≤ W.W := hV₀le W.W hZ.1
    have hWleV₀ : W.W ≤ V₀.W := by
      rcases flat_components_dominate hX hY f hf W Z hZ V₀.W hV₀W with hle | hnot
      · exact hle
      · exact False.elim (hnot hZV₀)
    have hV₀eq : V₀.W = W.W := le_antisymm hV₀W hWleV₀
    have hKeq : K = Set.range W.W.pointsMap := by
      ext q
      obtain ⟨a, rfl⟩ := Quot.exists_rep q
      constructor
      · intro hqK
        have haW : W.W.objects.prop ⟨op a.S⟩ a.x := by
          have h := (hV₀pts a).mpr hqK
          rwa [hV₀eq] at h
        exact ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, ⟨a.x, haW⟩⟩, rfl⟩
      · rintro ⟨w, hw⟩
        rw [← hw]
        obtain ⟨b, rfl⟩ := Quot.exists_rep w
        have hpt : W.W.pointsMap (Quot.mk _ b) =
            (show dmFiniteTypeProperStacks.points Y.X from
              Quot.mk _ ⟨b.S, b.isSpecOfField, b.x.obj⟩) := rfl
        rw [hpt]
        exact (hV₀pts ⟨b.S, b.isSpecOfField, b.x.obj⟩).mp (by
          rw [hV₀eq]
          exact b.x.property)
    have hgenY : IsGenericPoint (f_pts (Z.W.pointsMap ηZ)) (Set.range W.W.pointsMap) := by
      rw [isGenericPoint_def, ← hKeq]
    obtain ⟨mZ⟩ := hfZmod
    have hEqPt : f_pts (Z.W.pointsMap ηZ) =
        W.W.pointsMap (stackPointsMap fZ.left ηZ) := by
      obtain ⟨⟨S, hS, u⟩, hu⟩ := Quot.exists_rep (show StackPoints Z.W.toStack from ηZ)
      have hptZ : Z.W.pointsMap ηZ =
          (show dmFiniteTypeProperStacks.points X.X from Quot.mk _ ⟨S, hS, u.obj⟩) := by
        rw [← hu]
        rfl
      have step1 : f_pts (Z.W.pointsMap ηZ) =
          (Quot.mk _ ⟨S, hS, (f.left.app ⟨op S⟩).toFunctor.obj u.obj⟩ :
            dmFiniteTypeProperStacks.points Y.X) := by
        rw [hptZ]
        exact hf_field ⟨S, hS, u.obj⟩
      have step2 : (Quot.mk _ ⟨S, hS, (f.left.app ⟨op S⟩).toFunctor.obj u.obj⟩ :
            dmFiniteTypeProperStacks.points Y.X) =
          Quot.mk _ ⟨S, hS, ((W.W.inclusionOver Y).left.app ⟨op S⟩).toFunctor.obj
            ((fZ.left.app ⟨op S⟩).toFunctor.obj u)⟩ := by
        apply StackPoints.mk_eq_of_pullback_iso hS hS hS (𝟙 S) (𝟙 S)
        exact (Y.X.toSchPseudofunctor.map (𝟙 S).op.toLoc).toFunctor.mapIso
          (asIso ((mZ.app ⟨op S⟩).toNatTrans.app u)).symm
      have step3 : (Quot.mk _ ⟨S, hS, ((W.W.inclusionOver Y).left.app ⟨op S⟩).toFunctor.obj
            ((fZ.left.app ⟨op S⟩).toFunctor.obj u)⟩ :
            dmFiniteTypeProperStacks.points Y.X) =
          W.W.pointsMap (stackPointsMap fZ.left ηZ) := by
        rw [← hu]
        exact (congrArg W.W.pointsMap (stackPointsMap_mk fZ.left S hS u)).symm
      exact step1.trans (step2.trans step3)
    have hgenW' : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
        (stackPointsMap fZ.left ηZ) Set.univ := by
      rw [isGenericPoint_iff_specializes]
      intro w
      constructor
      · intro _
        exact Set.mem_univ w
      · intro _
        have hspecY : W.W.pointsMap (stackPointsMap fZ.left ηZ) ⤳ W.W.pointsMap w := by
          rw [← hEqPt]
          exact hgenY.specializes_iff_mem.mpr ⟨w, rfl⟩
        exact W.W.pointsMap_embedding.isInducing.specializes_iff.mp hspecY
    exact hgenW'
  have hdense_fZ : DenseRange (stackPointsMap fZ.left) := by
    rw [denseRange_iff_closure_range]
    apply Set.eq_univ_of_forall
    intro q
    have hq : q ∈ closure ({stackPointsMap fZ.left ηZ} : Set _) := by
      rw [hgenW]
      exact Set.mem_univ q
    exact closure_mono (Set.singleton_subset_iff.mpr (Set.mem_range_self ηZ)) hq
  have hcompEq : Points.map c.left.hom ∘ eZ =
      eW ∘ stackPointsMap fZ.left := by
    funext p
    obtain ⟨a, rfl⟩ := Quot.exists_rep p
    have hpt : c.left.hom.app (op a.S)
        (pt AZ.1.left.obj ((AZ.2.1.left.app ⟨op a.S⟩).toFunctor.obj a.x)) =
        pt AW.1.left.obj ((AW.2.1.left.app ⟨op a.S⟩).toFunctor.obj
          ((fZ.left.app ⟨op a.S⟩).toFunctor.obj a.x)) :=
      (modification_pointwise_iff.mp hcmod) a.S a.x
    calc Points.map c.left.hom (eZ (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩))
        = Points.mk ⟨a.S, a.isSpecOfField, c.left.hom.app (op a.S)
            (pt AZ.1.left.obj ((AZ.2.1.left.app ⟨op a.S⟩).toFunctor.obj a.x))⟩ := by
          rw [heZ a, Points.map_mk]
      _ = Points.mk ⟨a.S, a.isSpecOfField,
            pt AW.1.left.obj ((AW.2.1.left.app ⟨op a.S⟩).toFunctor.obj
              ((fZ.left.app ⟨op a.S⟩).toFunctor.obj a.x))⟩ := by
          rw [hpt]
      _ = eW (Quot.mk _ ⟨a.S, a.isSpecOfField,
            (fZ.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩) :=
          (heW ⟨a.S, a.isSpecOfField,
            (fZ.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩).symm
      _ = eW (stackPointsMap fZ.left (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩)) :=
          congrArg eW (stackPointsMap_mk fZ.left a.S a.isSpecOfField a.x).symm
  have hdense_c : DenseRange (Points.map c.left.hom) := by
    have h1 : DenseRange (eW ∘ stackPointsMap fZ.left) :=
      (eW.surjective.denseRange).comp hdense_fZ eW.continuous
    rw [← hcompEq] at h1
    exact h1.of_comp
  have hcomp : Points.map (AZ.2.2.2.1 ≫ c.left.hom) =
      Points.map c.left.hom ∘ Points.map AZ.2.2.2.1 := by
    funext q
    exact pointsMap_comp _ _ q
  rw [hcomp]
  exact hdense_c.comp hjdense (pointsMap_continuous c.left.hom)

end HodgeAtoms.Stack
