module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.points_maps_choose_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».chow.stack_points.rel_trans

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A proper morphism of Deligne--Mumford stacks over a base scheme induces a
closed map on point spaces: base-changing along a smooth atlas of the target,
where properness says the second projection is closed on points, and descending
closedness along the open surjective atlas map on points gives closedness of
the point map itself. Step of `flat_proper_atlas_fibre_generic_point`. -/
@[blueprint "proper_morphism_dm_stacks_points_closed"]
theorem isClosedMap_stackPointsMap_of_isProper {B : Scheme.{u}} {X Y : StackOver B}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (q : StackOver.Hom X Y)
    (hq : IsProperMorphismDMStacks hX hY q) :
    @IsClosedMap _ _ (dmFiniteTypeProperStacks.pointsTopology _)
      (dmFiniteTypeProperStacks.pointsTopology _) (stackPointsMap q.left) := by
  -- The chosen continuous point map of `points_map_continuous` is `stackPointsMap`.
  have hchoose : ∀ {A C : StackInGroupoids.{u}} (ψ : StackInGroupoids.Hom A C),
      Classical.choose (points_map_continuous ψ) = stackPointsMap ψ := by
    intro A C ψ
    rw [pointsMaps_choose_eq]
    funext x
    induction x using Quot.ind with
    | _ p =>
      rw [stackPointsMap_mk]
      exact (Classical.choose_spec (stackPoints_map_continuous ψ)).2 p
  -- Hence `stackPointsMap` is continuous for the bundle topologies.
  have hcont : ∀ {A C : StackInGroupoids.{u}} (ψ : StackInGroupoids.Hom A C),
      @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology A)
        (dmFiniteTypeProperStacks.pointsTopology C) (stackPointsMap ψ) := by
    intro A C ψ
    have h := (Classical.choose_spec (points_map_continuous ψ)).1
    rwa [hchoose ψ] at h
  -- A smooth atlas of the target, from finite type of `Y` over `B`.
  obtain ⟨-, A, -, -⟩ := (dmFiniteTypeProperStacks_isFiniteTypeStack_iff Y).mp hY.2.2
  let g : A.U → dmFiniteTypeProperStacks.points Y.X :=
    dmFiniteTypeProperStacks.pointOfScheme Y.X A.U A.map
  obtain ⟨-, hgOpen, hgSurj⟩ := points_atlas_and_space_agreement.2 A
  let fstHom : StackInGroupoids.Hom (twoFibreProductStack q.left A.map) X.X :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left A.map
  let sndHom : StackInGroupoids.Hom (twoFibreProductStack q.left A.map)
      (schemeStack A.U) :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left A.map
  -- Properness base-changed to the atlas scheme: the second projection is closed.
  have hsndClosed : @IsClosedMap _ _ (dmFiniteTypeProperStacks.pointsTopology _)
      (dmFiniteTypeProperStacks.pointsTopology _) (stackPointsMap sndHom) :=
    ((IsProperMorphismDMStacks.iff_stackPointsMap hX hY q).mp hq).2.2.2 A.U A.map
  let iU : A.U → dmFiniteTypeProperStacks.points (schemeStack A.U) :=
    StackPoints.ofScheme (Pseudofunctor.StrongTrans.id (schemeStack A.U).toSchPseudofunctor)
  have hiUcont : @Continuous _ _ inferInstance
      (dmFiniteTypeProperStacks.pointsTopology (schemeStack A.U)) iU :=
    (isHomeomorph_stackPointsOfScheme_id A.U).continuous
  have hgu : ∀ s : A.U, g s = stackPointsMap A.map (iU s) := by
    intro s
    have h := ((Classical.choose_spec (points_map_continuous A.map)).2 A.U
      (Pseudofunctor.StrongTrans.id (schemeStack A.U).toSchPseudofunctor) s).symm
    rw [hchoose A.map] at h
    exact h
  -- The point map of `q` after the first projection is the atlas map after the second.
  have hcomm : ∀ w : dmFiniteTypeProperStacks.points (twoFibreProductStack q.left A.map),
      stackPointsMap q.left (stackPointsMap fstHom w) =
        stackPointsMap A.map (stackPointsMap sndHom w) := by
    intro w
    have h1 := congrFun (stackPointsMap_comp_of_iso fstHom q.left (sndHom.vcomp A.map)
      (TauCeti.Stack.twoFiberProduct.iso q.left A.map)) w
    have h2 := congrFun (stackPointsMap_comp_of_iso sndHom A.map (sndHom.vcomp A.map)
      (Iso.refl _)) w
    simp only [Function.comp_apply] at h1 h2
    exact h1.trans h2.symm
  -- Points of `X` and of the atlas scheme with the same image in `Y` lift to the
  -- 2-fibre product: representatives agree over a common field.
  have hlift : ∀ (a : dmFiniteTypeProperStacks.points X.X)
      (b : dmFiniteTypeProperStacks.points (schemeStack A.U)),
      stackPointsMap A.map b = stackPointsMap q.left a →
      ∃ w : dmFiniteTypeProperStacks.points (twoFibreProductStack q.left A.map),
        stackPointsMap fstHom w = a ∧ stackPointsMap sndHom w = b := by
    have hexact : ∀ {M : StackInGroupoids.{u}}
        {p₁ p₂ : StackFieldPoint M.toSchPseudofunctor},
        Relation.EqvGen StackPoints.Rel p₁ p₂ →
        ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ p₁.S) (j : L ⟶ p₂.S),
          Nonempty ((M.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj p₁.x ≅
            (M.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj p₂.x) := by
      intro M p₁ p₂ hab
      induction hab with
      | rel _ _ hrel => exact StackPoints.rel_iff.mp hrel
      | refl p => exact ⟨p.S, p.isSpecOfField, 𝟙 _, 𝟙 _, ⟨Iso.refl _⟩⟩
      | symm _ _ _ ih =>
        obtain ⟨L, hL, i, j, ⟨e⟩⟩ := ih
        exact ⟨L, hL, j, i, ⟨e.symm⟩⟩
      | trans _ _ _ _ _ ih₁ ih₂ => exact StackPoints.rel_trans ih₁ ih₂
    intro a b habeq
    obtain ⟨ra, hra⟩ := StackPoints.exists_rep (show StackPoints X.X from a)
    obtain ⟨S, hS, x⟩ := ra
    have ha' : a = StackPoints.mk ⟨S, hS, x⟩ := hra.symm
    obtain ⟨rb, hrb⟩ := StackPoints.exists_rep (show StackPoints (schemeStack A.U) from b)
    obtain ⟨T, hT, z⟩ := rb
    have hb' : b = StackPoints.mk ⟨T, hT, z⟩ := hrb.symm
    have hfg : stackPointsMap A.map (StackPoints.mk ⟨T, hT, z⟩) =
        stackPointsMap q.left (StackPoints.mk ⟨S, hS, x⟩) :=
      (congrArg (stackPointsMap A.map) hb'.symm).trans
        (habeq.trans (congrArg (stackPointsMap q.left) ha'))
    have heqv : Relation.EqvGen StackPoints.Rel
        (⟨T, hT, (A.map.app (.mk (op T))).toFunctor.obj z⟩ :
          StackFieldPoint Y.X.toSchPseudofunctor)
        (⟨S, hS, (q.left.app (.mk (op S))).toFunctor.obj x⟩ :
          StackFieldPoint Y.X.toSchPseudofunctor) :=
      StackPoints.mk_eq_mk.mp
        ((stackPointsMap_mk A.map T hT z).symm.trans
          (hfg.trans (stackPointsMap_mk q.left S hS x)))
    obtain ⟨L, hL, i, j, ⟨e⟩⟩ := hexact heqv
    let xL := (X.X.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj x
    let zL := ((schemeStack A.U).toSchPseudofunctor.map i.op.toLoc).toFunctor.obj z
    have eW : (A.map.app (.mk (op L))).toFunctor.obj zL ≅
        (q.left.app (.mk (op L))).toFunctor.obj xL :=
      (Cat.Hom.toNatIso (A.map.naturality i.op.toLoc)).app z ≪≫ e ≪≫
        (Cat.Hom.toNatIso (q.left.naturality j.op.toLoc)).symm.app x
    let wL : (twoFibreProductStack q.left A.map).toSchPseudofunctor.obj (.mk (op L)) :=
      Limits.CategoricalPullback.mk xL zL eW.symm
    refine ⟨StackPoints.mk ⟨L, hL, wL⟩, ?_, ?_⟩
    · exact (stackPointsMap_mk fstHom L hL wL).trans
        ((StackPoints.mk_eq_of_pullback_iso hL hS hL (𝟙 L) j
          ((Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapId (.mk (op L)))).app xL)).trans
          ha'.symm)
    · exact (stackPointsMap_mk sndHom L hL wL).trans
        ((StackPoints.mk_eq_of_pullback_iso hL hT hL (𝟙 L) i
          ((Cat.Hom.toNatIso
            ((schemeStack A.U).toSchPseudofunctor.mapId (.mk (op L)))).app zL)).trans
          hb'.symm)
  let : ∀ M : StackInGroupoids.{u},
      TopologicalSpace (dmFiniteTypeProperStacks.points M) :=
    dmFiniteTypeProperStacks.pointsTopology
  intro C hC
  have hpre_eq : g ⁻¹' (stackPointsMap q.left '' C) =
      iU ⁻¹' (stackPointsMap sndHom '' (stackPointsMap fstHom ⁻¹' C)) := by
    ext s
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨a, haC, hfa⟩
      obtain ⟨w, hwfst, hwsnd⟩ := hlift a (iU s) ((hgu s).symm.trans hfa.symm)
      exact ⟨w, by show stackPointsMap fstHom w ∈ C; rw [hwfst]; exact haC, hwsnd⟩
    · rintro ⟨w, hwC, hwsnd⟩
      refine ⟨stackPointsMap fstHom w, hwC, ?_⟩
      rw [hgu s, ← hwsnd]
      exact hcomm w
  have hpre_closed : IsClosed (g ⁻¹' (stackPointsMap q.left '' C)) := by
    rw [hpre_eq]
    exact (hsndClosed _ (hC.preimage (hcont fstHom))).preimage hiUcont
  rw [← isOpen_compl_iff]
  have hcompl : (stackPointsMap q.left '' C)ᶜ =
      g '' (g ⁻¹' (stackPointsMap q.left '' C))ᶜ := by
    ext w
    constructor
    · intro hw
      obtain ⟨s, rfl⟩ := hgSurj w
      exact ⟨s, hw, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact hs
  rw [hcompl]
  exact hgOpen _ hpre_closed.isOpen_compl

end HodgeAtoms.Stack
