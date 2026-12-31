module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cycle_basis_generic_point
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.image_dimension_le
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
import Mathlib.RingTheory.Valuation.ValuationRing
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.Data.Int.Interval

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- A dimension-`k` point of `|X|` that is not the generic point of a `k`-dimensional image `V`
of the `k`-dimensional integral substack `W` has empty fibre in `W` (nonzero degree gives a
nonempty finite fibre, so `η ∈ |V|` with `dim closure η = k`, hence `dim V = k` and
`closure η = |V|` by `image_dimension_le`, `rationalCycleBasisGenericPoint`, and
`pointHeight_iff_substackDimension`), so its fibre degree is zero. -/
@[blueprint "stack_finite_fiber_degree_off_generic"]
theorem finitePointFiberDegree_eq_zero_off_generic {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (p : StackOver.Hom S X)
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (hq : IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties S W)
      (closedSubstack_inherits_stack_properties X V) q)
    (hfac : Nonempty (((show W.W.toStack.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from
        q.left) ≫
        (show V.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          (V.W.inclusionOver X).left)) ≅
      (show W.W.toStack.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor from
        (W.W.inclusionOver S).left) ≫
        (show S.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from p.left)))
    (hdense : @Dense (dmFiniteTypeProperStacks.points V.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
      {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (q.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)})
    (k : ℤ) (hW : W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k)
    (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) V.W.toStack)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (hts : IsRepresentableWith (HoldsViaSome @Surjective) t)
    (F : Type u) [Field F]
    (r : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) X.X)
    (hη : ∃ m : ℕ, @height _ (specializationPreorder (StackPoints X.X))
      (StackPoints.ofScheme r (IsLocalRing.closedPoint F)) = m ∧ (m : ℤ) = k)
    (hne : ¬ (V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧
      closure {StackPoints.ofScheme r (IsLocalRing.closedPoint F)} =
        Set.range (StackPoints.ofScheme (t.vcomp (ClosedSubstack.inclusionOver X V.W).left)))) :
    finitePointFiberDegree ((ClosedSubstack.inclusionOver S W.W).left.vcomp p.left) r = 0 := by
  classical
  by_contra hdeg
  -- Step 1: Nonzero finite fibre degree implies the fibre scheme `T` is nonempty,
  -- giving `η ∈ Set.range (StackPoints.ofScheme (t.vcomp (V.W.inclusionOver X).left))`.
  set η : StackPoints X.X := StackPoints.ofScheme r (IsLocalRing.closedPoint F)
  have hη_mem : η ∈ Set.range
      (StackPoints.ofScheme (t.vcomp (ClosedSubstack.inclusionOver X V.W).left)) := by
    unfold finitePointFiberDegree at hdeg
    split_ifs at hdeg with hrep
    · let R := hrep.choose
      let T := hrep.choose_spec.choose
      let e := hrep.choose_spec.choose_spec.choose
      let g : T ⟶ Spec (CommRingCat.of F) := yoneda.preimage (e.hom ≫ R.toBase)
      have : IsFinite g := hrep.choose_spec.choose_spec.choose_spec
      have hneT : Nonempty T := by
        by_contra hempty
        have : IsEmpty T := not_nonempty_iff.mp hempty
        have hzero : g.finrank (IsLocalRing.closedPoint F) = 0 :=
          (Scheme.Hom.finrank_eq_finsum_residueDegree_mul_length (K := F) g
            (IsLocalRing.closedPoint F)).trans (finsum_of_isEmpty _)
        exact hdeg hzero
      obtain ⟨z⟩ := hneT
      let L : Scheme.{u} := Spec (T.residueField z)
      have hL : IsSpecOfField L := ⟨T.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩
      let uL : L ⟶ T := T.fromSpecResidueField z
      let xSpace : R.space.obj (op L) := (e.hom.app (op L)) uL
      let objPb := (R.equiv (op L)).obj
        (show ULift.{u + 1} (Discrete (R.space.obj (op L))) from ⟨⟨xSpace⟩⟩)
      let w : W.W.toStack.toSchPseudofunctor.obj (.mk (op L)) := objPb.fst
      let v : V.W.toStack.toSchPseudofunctor.obj (.mk (op L)) :=
        (q.left.app (.mk (op L))).toFunctor.obj w
      obtain ⟨isoFac⟩ := hfac
      have hη_eq_v : η = (Quot.mk _ ⟨L, hL, v.obj⟩ : StackPoints X.X) := by
        let S₀ : Scheme.{u} := Spec (CommRingCat.of F)
        let x₀ : S₀ := IsLocalRing.closedPoint F
        let j₀ : Spec (S₀.residueField x₀) ⟶ S₀ := S₀.fromSpecResidueField x₀
        let fL : L ⟶ S₀ := pt (yoneda.obj S₀) objPb.snd
        let zL : L := IsLocalRing.closedPoint (T.residueField z)
        let L' : Scheme.{u} := Spec (L.residueField zL)
        have hL' : IsSpecOfField L' := ⟨L.residueField zL, Field.toIsField _, ⟨Iso.refl _⟩⟩
        have hfx : fL.base zL = x₀ := Subsingleton.elim _ _
        let α : L' ⟶ Spec (S₀.residueField x₀) :=
          Spec.map (fL.residueFieldMap zL) ≫
            eqToHom (congrArg (fun x => Spec (S₀.residueField x)) hfx)
        let β : L' ⟶ L := L.fromSpecResidueField zL
        have hcomm : α ≫ j₀ = β ≫ fL := by
          have h1 : ∀ (y : S₀) (h : fL.base zL = y),
              eqToHom (congrArg (fun x => Spec (S₀.residueField x)) h) ≫
                S₀.fromSpecResidueField y = S₀.fromSpecResidueField (fL.base zL) := by
            intro y h
            subst h
            simp
          change (Spec.map (fL.residueFieldMap zL) ≫
            eqToHom (congrArg (fun x => Spec (S₀.residueField x)) hfx)) ≫
            S₀.fromSpecResidueField x₀ = L.fromSpecResidueField zL ≫ fL
          rw [Category.assoc, h1 x₀ hfx]
          simp
        refine Quot.sound ⟨L', hL', α, β, ⟨?_⟩⟩
        let FX := X.X.toSchPseudofunctor
        have hcomp1 := Cat.Hom.toNatIso (FX.mapComp j₀.op.toLoc α.op.toLoc)
        have hcomp2 := Cat.Hom.toNatIso (FX.mapComp fL.op.toLoc β.op.toLoc)
        have hnatR := Cat.Hom.toNatIso (r.naturality fL.op.toLoc)
        have hmid : (FX.map (α ≫ j₀).op.toLoc).toFunctor.obj
            ((r.app (.mk (op S₀))).toFunctor.obj ⟨⟨𝟙 S₀⟩⟩) ≅
            (FX.map (β ≫ fL).op.toLoc).toFunctor.obj
            ((r.app (.mk (op S₀))).toFunctor.obj ⟨⟨𝟙 S₀⟩⟩) :=
          eqToIso (by rw [hcomm])
        have hsnd_eq : ((schemeStack S₀).toSchPseudofunctor.map fL.op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (S₀ ⟶ S₀)) from ⟨⟨𝟙 S₀⟩⟩) = objPb.snd := by
          apply ULift.ext
          apply Discrete.ext
          change fL ≫ 𝟙 S₀ = pt (yoneda.obj S₀) objPb.snd
          exact Category.comp_id fL
        have hfacL : (((W.W.inclusionOver S).left.vcomp p.left).app (.mk (op L))).toFunctor.obj w ≅
            v.obj :=
          { hom := (isoFac.inv.as.app (.mk (op L))).toNatTrans.app w
            inv := (isoFac.hom.as.app (.mk (op L))).toNatTrans.app w
            hom_inv_id :=
              congrArg (fun m => (m.as.app (.mk (op L))).toNatTrans.app w) isoFac.inv_hom_id
            inv_hom_id :=
              congrArg (fun m => (m.as.app (.mk (op L))).toNatTrans.app w) isoFac.hom_inv_id }
        exact (hcomp1.app _).symm ≪≫ hmid ≪≫ hcomp2.app _ ≪≫
          (FX.map β.op.toLoc).toFunctor.mapIso
            ((hnatR.app _).symm ≪≫ (r.app (.mk (op L))).toFunctor.mapIso (eqToIso hsnd_eq) ≪≫
              objPb.iso.symm ≪≫ hfacL)
      -- Identify `Quot.mk _ ⟨L, hL, v.obj⟩` with a point in the range of `t ≫ incl_V`.
      obtain ⟨ι, -, hιmk⟩ := ClosedSubstack.exists_isClosedEmbedding_points V.W
      have hsmooth : IsRepresentableWith (HoldsViaSome @Smooth) t :=
        ⟨ht.1, ht.2.1, fun A a => (ht.2.2 A a).imp fun R' hR' => hR'.imp fun π hπ => by
          have : Etale (yoneda.preimage (π.a ≫ R'.toBase)) := hπ
          infer_instance⟩
      have hsurj : Function.Surjective (StackPoints.ofScheme t) :=
        smoothAtlas_pointOfScheme_surjective V.W.toStack ⟨U, t, hsmooth, hts⟩
      obtain ⟨u, hu⟩ := hsurj (Quot.mk _ ⟨L, hL, v⟩)
      refine ⟨u, ?_⟩
      have hcomp : ι (StackPoints.ofScheme t u) =
          StackPoints.ofScheme (t.vcomp (ClosedSubstack.inclusionOver X V.W).left) u :=
        hιmk ⟨Spec (U.residueField u), ⟨U.residueField u, Field.toIsField _, ⟨Iso.refl _⟩⟩, _⟩
      rw [← hcomp, hu, hη_eq_v]
      exact hιmk ⟨L, hL, v⟩
    · exact (hdeg rfl).elim
  -- Step 2: Generic point `ξ` of `V` in `|X|`, so `η ∈ closure {ξ}` i.e. `η ≤ ξ`.
  have hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X :=
    ⟨V.isDeligneMumford, V.isSeparated, V.isFiniteType⟩
  obtain ⟨ξ, hξ_all⟩ := rationalCycleBasisGenericPoint X hX V
  have hξ : closure {ξ} =
      Set.range (StackPoints.ofScheme (t.vcomp (ClosedSubstack.inclusionOver X V.W).left)) :=
    hξ_all U t ht hts
  let : Preorder (StackPoints X.X) := specializationPreorder (StackPoints X.X)
  have hη_le_ξ : η ≤ ξ := specializes_iff_mem_closure.mpr (hξ.symm ▸ hη_mem)
  -- Step 3: `V.dimension ≤ W.dimension = k` by `image_dimension_le`, and `V.dimension ≠ ⊥`.
  have hdim_le : V.dimension ≤ W.dimension := image_dimension_le W V q hq hdense
  rw [hW.1] at hdim_le
  have hU_nonempty : Nonempty (TopologicalSpace.IrreducibleCloseds ↥U) := by
    obtain ⟨u, -⟩ := hη_mem
    exact ⟨⟨closure {u}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
  have hV_ne_bot : V.dimension ≠ ⊥ := by
    rw [← V.dimension_eq_atlas U t ht hts]
    intro hbot
    have h0 : (0 : WithBot ℕ∞) ≤ topologicalKrullDim U := krullDim_nonneg
    rw [hbot] at h0
    simp at h0
  obtain ⟨d_enat, hd_enat⟩ := WithBot.ne_bot_iff_exists.mp hV_ne_bot
  have hd_le_enat : d_enat ≤ (Int.toNat k : ℕ∞) := by
    rw [← hd_enat] at hdim_le
    exact WithBot.coe_le_coe.mp hdim_le
  have hd_ne_top : d_enat ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hd_le_enat
  obtain ⟨d, rfl⟩ := ENat.ne_top_iff_exists.mp hd_ne_top
  have hd_le_k : d ≤ Int.toNat k := Nat.cast_le.mp hd_le_enat
  -- Step 4: `height ξ = d` by `pointHeight_iff_substackDimension`.
  have hξ_height_ex : ∃ m : ℕ, height ξ = (m : ℕ∞) ∧ (m : ℤ) = (d : ℤ) := by
    rw [pointHeight_iff_substackDimension X hX (d : ℤ) ξ]
    refine ⟨V, U, t, ?_, ht, hts, hξ⟩
    simp [← hd_enat]
  obtain ⟨mξ, hmξ, hmξ_eq⟩ := hξ_height_ex
  have hmξ_d : mξ = d := Int.ofNat.inj hmξ_eq
  rw [hmξ_d] at hmξ
  -- Step 5: Height comparison forces `d = k.toNat` and `ξ ≤ η`, hence `closure {η} = closure {ξ}`.
  obtain ⟨mη, hmη, hmη_eq⟩ := hη
  have hmη_k : mη = Int.toNat k := by omega
  rw [hmη_k] at hmη
  have hη_le_d : (Int.toNat k : ℕ∞) ≤ (d : ℕ∞) := by
    calc (Int.toNat k : ℕ∞) = height η := hmη.symm
      _ ≤ height ξ := height_mono hη_le_ξ
      _ = (d : ℕ∞) := hmξ
  have hd_eq_k : d = Int.toNat k := le_antisymm hd_le_k (Nat.cast_le.mp hη_le_d)
  have hV_dim_eq : V.dimension = WithBot.some (Int.toNat k : ℕ∞) := by
    rw [← hd_enat, hd_eq_k]
  have hξ_le_η : ξ ≤ η := by
    by_contra hnot
    have hlt : η < ξ := lt_iff_le_not_ge.mpr ⟨hη_le_ξ, hnot⟩
    have hstrict : height η < (d : ℕ∞) :=
      (Order.height_le_coe_iff.mp hmξ.le) η hlt
    rw [hmη, hd_eq_k] at hstrict
    exact lt_irrefl _ hstrict
  have hcl_eq : closure {η} =
      Set.range (StackPoints.ofScheme (t.vcomp (ClosedSubstack.inclusionOver X V.W).left)) := by
    rw [← hξ]
    have h1 : closure {η} ⊆ closure {ξ} :=
      closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hη_le_ξ))
        isClosed_closure
    have h2 : closure {ξ} ⊆ closure {η} :=
      closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hξ_le_η))
        isClosed_closure
    exact Set.Subset.antisymm h1 h2
  exact hne ⟨hV_dim_eq, hcl_eq⟩

end HodgeAtoms.Stack
