module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack.top
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_exact_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_closed_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_open_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_open_good
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends_public.pushforward_descends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_cycle_pushforward_comp_flat_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.cycle_pushforward_flat_pullback_equiv_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.is_two_cartesian_equiv_two_fibre_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.drop_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.open_immersion_flat_base_change_cycle_level
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.open_immersion_pushforward_base_change_cycle_level
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp.flat_pullback_cycle_map_comp
import HodgeAtoms.Nodes.Concepts.flat_pullback_cycle_map_eq_two_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.open_substack_of_open_public.fullSubstackLift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward.api

public noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Cast and quotient class commute: casting a cycle across a degree equality
and then taking its class is casting the class. -/
private theorem diagramMkQ_cast {K : Type u} [Field K]
    {Y : StackOver (Spec (CommRingCat.of K))}
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    {a b : ℤ} (h : a = b) (x : rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 a) :
    (rationalEquivalenceSubspace K Y hY b).mkQ
        (cast (congrArg (rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2) h) x) =
      cast (congrArg (fun t : ℤ => rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 t ⧸
          rationalEquivalenceSubspace K Y hY t) h)
        ((rationalEquivalenceSubspace K Y hY a).mkQ x) := by
  subst h
  rfl

/-- Proper cycle pushforward commutes with casting a cycle across a degree
equality. -/
private theorem diagramCyclePushforward_cast {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p)
    {a b : ℤ} (h : a = b) (x : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 a) :
    (cyclePushforward hX hY p hp b)
        (cast (congrArg (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2) h) x) =
      cast (congrArg (rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2) h)
        ((cyclePushforward hX hY p hp a) x) := by
  subst h
  rfl

/-- The flat pullback cycle map commutes with casting a cycle across a degree
equality. -/
private theorem diagramFlatCycleMap_cast {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left) (n : ℕ)
    (hn : IsPureRelativeDimensionDMStacks f.left n)
    (hDim : ∀ (k : ℤ) (V : IntegralSubstack.IntegralClosedSubstack Y),
      V.dimension = WithBot.some (Int.toNat k : ℕ∞) → 0 ≤ k →
      ∀ Z : IntegralSubstack.IntegralClosedSubstack X,
        IsInverseImageComponent f V Z →
          Z.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞))
    {a b : ℤ} (h : a = b) (x : rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 a) :
    (flatPullbackCycleMap hX hY f hf n hn hDim b)
        (cast (congrArg (rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2) h) x) =
      cast (congrArg (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2)
          (congrArg (· + (n : ℤ)) h))
        ((flatPullbackCycleMap hX hY f hf n hn hDim a) x) := by
  subst h
  rfl

/-- The quotient flat pullback of the class of a cycle is the class of the flat
pullback cycle. -/
private theorem diagramFlatPullback_mkQ {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left) (n : ℕ)
    (hn : IsPureRelativeDimensionDMStacks f.left n) (k : ℤ)
    (β : rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 k) :
    FlatPullback K hX hY f hf n hn k
        ((rationalEquivalenceSubspace K Y hY k).mkQ β) =
      (rationalEquivalenceSubspace K X hX (k + (n : ℤ))).mkQ
        ((flatPullbackCycleMap hX hY f hf n hn
          (flat_pullback_dimension_over_field K hX hY f hf n hn) k) β) := by
  rw [FlatPullback_mkQ]
  exact LinearMap.congr_fun
    (Submodule.mapQ_mkQ (rationalEquivalenceSubspace K Y hY k)
      (rationalEquivalenceSubspace K X hX (k + (n : ℤ)))
      (flatPullbackCycleMap hX hY f hf n hn
        (flat_pullback_dimension_over_field K hX hY f hf n hn) k)
      (h := flat_pullback_preserves_rat_equiv K hX hY f hf n hn k)) β

/-- The descended proper pushforward on quotients respects composition of
proper morphisms. -/
private theorem diagramPushQuot_comp {K : Type u} [Field K]
    {X Y Z : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hZ : IsDeligneMumford Z.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Z ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
    (p : StackOver.Hom X Y) (q : StackOver.Hom Y Z)
    (hp : IsProperMorphismDMStacks hX hY p) (hq : IsProperMorphismDMStacks hY hZ q)
    (hpq : IsProperMorphismDMStacks hX hZ (show X.toOver ⟶ Z.toOver from p ≫ q))
    (k : ℤ)
    (hdescP : Submodule.map (cyclePushforward hX hY p hp k)
        (rationalEquivalenceSubspace K X hX k) ≤
          rationalEquivalenceSubspace K Y hY k)
    (hdescQ : Submodule.map (cyclePushforward hY hZ q hq k)
        (rationalEquivalenceSubspace K Y hY k) ≤
          rationalEquivalenceSubspace K Z hZ k)
    (hdescPQ : Submodule.map
        (cyclePushforward hX hZ (show X.toOver ⟶ Z.toOver from p ≫ q) hpq k)
        (rationalEquivalenceSubspace K X hX k) ≤
          rationalEquivalenceSubspace K Z hZ k)
    (x : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 k ⧸
        rationalEquivalenceSubspace K X hX k) :
    ((rationalEquivalenceSubspace K Y hY k).mapQ
        (rationalEquivalenceSubspace K Z hZ k) (cyclePushforward hY hZ q hq k)
        (Submodule.map_le_iff_le_comap.mp hdescQ))
      (((rationalEquivalenceSubspace K X hX k).mapQ
          (rationalEquivalenceSubspace K Y hY k) (cyclePushforward hX hY p hp k)
          (Submodule.map_le_iff_le_comap.mp hdescP)) x) =
    ((rationalEquivalenceSubspace K X hX k).mapQ
        (rationalEquivalenceSubspace K Z hZ k)
        (cyclePushforward hX hZ (show X.toOver ⟶ Z.toOver from p ≫ q) hpq k)
        (Submodule.map_le_iff_le_comap.mp hdescPQ)) x := by
  obtain ⟨β, rfl⟩ := (rationalEquivalenceSubspace K X hX k).mkQ_surjective x
  have h1 : ((rationalEquivalenceSubspace K X hX k).mapQ
        (rationalEquivalenceSubspace K Y hY k) (cyclePushforward hX hY p hp k)
        (Submodule.map_le_iff_le_comap.mp hdescP))
      ((rationalEquivalenceSubspace K X hX k).mkQ β) =
    (rationalEquivalenceSubspace K Y hY k).mkQ ((cyclePushforward hX hY p hp k) β) :=
    LinearMap.congr_fun
      (Submodule.mapQ_mkQ (rationalEquivalenceSubspace K X hX k)
        (rationalEquivalenceSubspace K Y hY k) (cyclePushforward hX hY p hp k)
        (h := Submodule.map_le_iff_le_comap.mp hdescP)) β
  have h2 : ((rationalEquivalenceSubspace K Y hY k).mapQ
        (rationalEquivalenceSubspace K Z hZ k) (cyclePushforward hY hZ q hq k)
        (Submodule.map_le_iff_le_comap.mp hdescQ))
      ((rationalEquivalenceSubspace K Y hY k).mkQ ((cyclePushforward hX hY p hp k) β)) =
    (rationalEquivalenceSubspace K Z hZ k).mkQ
      ((cyclePushforward hY hZ q hq k) ((cyclePushforward hX hY p hp k) β)) :=
    LinearMap.congr_fun
      (Submodule.mapQ_mkQ (rationalEquivalenceSubspace K Y hY k)
        (rationalEquivalenceSubspace K Z hZ k) (cyclePushforward hY hZ q hq k)
        (h := Submodule.map_le_iff_le_comap.mp hdescQ)) ((cyclePushforward hX hY p hp k) β)
  have h3 : ((rationalEquivalenceSubspace K X hX k).mapQ
        (rationalEquivalenceSubspace K Z hZ k)
        (cyclePushforward hX hZ (show X.toOver ⟶ Z.toOver from p ≫ q) hpq k)
        (Submodule.map_le_iff_le_comap.mp hdescPQ))
      ((rationalEquivalenceSubspace K X hX k).mkQ β) =
    (rationalEquivalenceSubspace K Z hZ k).mkQ
      ((cyclePushforward hX hZ (show X.toOver ⟶ Z.toOver from p ≫ q) hpq k) β) :=
    LinearMap.congr_fun
      (Submodule.mapQ_mkQ (rationalEquivalenceSubspace K X hX k)
        (rationalEquivalenceSubspace K Z hZ k)
        (cyclePushforward hX hZ (show X.toOver ⟶ Z.toOver from p ≫ q) hpq k)
        (h := Submodule.map_le_iff_le_comap.mp hdescPQ)) β
  rw [h1, h2, h3]
  have hcomp := (properCyclePushforwardFunctoriality X hX k).2 Y Z hY hZ p q hp hq hpq
  exact congrArg _ (LinearMap.congr_fun hcomp β).symm

/-- Transposing a 2-Cartesian square: swap the two projections and invert
the filling 2-cell; the comparison functor of the transposed square is
identified with the original comparison functor composed with the swap
equivalence of categorical pullbacks, and its equivalence is the composite of
the original equivalence and the swap equivalence transported along this
identification. -/
private def diagramTwoCartesianSquare_transpose
    {F G H : TauCeti.AlgebraicGeometry.SchPseudofunctor.{u}}
    {f : F ⟶ G} {g : H ⟶ G} (sq : TwoCartesianSquare f g) :
    TwoCartesianSquare g f := by
  refine ⟨sq.isGroupoidValued_base, sq.isGroupoidValued_target,
    sq.isGroupoidValued_source, sq.apex, sq.snd, sq.fst, sq.comm.symm, ?_⟩
  intro b
  let Φ := (CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
    (f.app ⟨b⟩).toFunctor (g.app ⟨b⟩).toFunctor (sq.apex.obj ⟨b⟩)).obj
    { fst := (sq.fst.app ⟨b⟩).toFunctor
      snd := (sq.snd.app ⟨b⟩).toFunctor
      iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sq.comm ⟨b⟩) }
  haveI hΦ : Φ.IsEquivalence := sq.isEquivalence b
  let swap : CategoryTheory.Limits.CategoricalPullback (f.app ⟨b⟩).toFunctor (g.app ⟨b⟩).toFunctor ⥤
      CategoryTheory.Limits.CategoricalPullback (g.app ⟨b⟩).toFunctor (f.app ⟨b⟩).toFunctor :=
    { obj := fun x => ⟨x.snd, x.fst, x.iso.symm⟩
      map := fun φ => ⟨φ.snd, φ.fst, φ.w'⟩
      map_id := fun x => by
        apply CategoryTheory.Limits.CategoricalPullback.hom_ext <;> simp
      map_comp := fun φ ψ => by
        apply CategoryTheory.Limits.CategoricalPullback.hom_ext <;> simp }
  let swap' : CategoryTheory.Limits.CategoricalPullback (g.app ⟨b⟩).toFunctor (f.app ⟨b⟩).toFunctor ⥤
      CategoryTheory.Limits.CategoricalPullback (f.app ⟨b⟩).toFunctor (g.app ⟨b⟩).toFunctor :=
    { obj := fun x => ⟨x.snd, x.fst, x.iso.symm⟩
      map := fun φ => ⟨φ.snd, φ.fst, φ.w'⟩
      map_id := fun x => by
        apply CategoryTheory.Limits.CategoricalPullback.hom_ext <;> simp
      map_comp := fun φ ψ => by
        apply CategoryTheory.Limits.CategoricalPullback.hom_ext <;> simp }
  have heqFst : ∀ {x y : CategoryTheory.Limits.CategoricalPullback (g.app ⟨b⟩).toFunctor
        (f.app ⟨b⟩).toFunctor} (h : x = y),
      (CategoryTheory.eqToHom h).fst =
        CategoryTheory.eqToHom (congrArg CategoryTheory.Limits.CategoricalPullback.fst h) := by
    intro x y h
    cases h
    rfl
  have heqSnd : ∀ {x y : CategoryTheory.Limits.CategoricalPullback (g.app ⟨b⟩).toFunctor
        (f.app ⟨b⟩).toFunctor} (h : x = y),
      (CategoryTheory.eqToHom h).snd =
        CategoryTheory.eqToHom (congrArg CategoryTheory.Limits.CategoricalPullback.snd h) := by
    intro x y h
    cases h
    rfl
  have hswapEquiv : swap.IsEquivalence :=
    CategoryTheory.Functor.IsEquivalence.mk' swap'
      (NatIso.ofComponents (fun x => Iso.refl _) (by
        intro x y φ
        apply CategoryTheory.Limits.CategoricalPullback.hom_ext <;> simp [swap, swap']))
      (NatIso.ofComponents (fun x => Iso.refl _) (by
        intro x y φ
        apply CategoryTheory.Limits.CategoricalPullback.hom_ext <;> simp [swap, swap']))
  have hfun : (CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
      (g.app ⟨b⟩).toFunctor (f.app ⟨b⟩).toFunctor (sq.apex.obj ⟨b⟩)).obj
        { fst := (sq.snd.app ⟨b⟩).toFunctor
          snd := (sq.fst.app ⟨b⟩).toFunctor
          iso := Cat.Hom.toNatIso
            (Pseudofunctor.StrongTrans.isoApp sq.comm.symm ⟨b⟩) } = Φ ⋙ swap := by
    refine CategoryTheory.Functor.ext (fun x => ?_) (fun {x y} φ => ?_)
    · show (⟨(sq.snd.app ⟨b⟩).toFunctor.obj x, (sq.fst.app ⟨b⟩).toFunctor.obj x,
          (CategoryTheory.Cat.Hom.toNatIso
            (Pseudofunctor.StrongTrans.isoApp sq.comm.symm ⟨b⟩)).app x⟩ :
          CategoryTheory.Limits.CategoricalPullback (g.app ⟨b⟩).toFunctor
            (f.app ⟨b⟩).toFunctor) =
        ⟨(sq.snd.app ⟨b⟩).toFunctor.obj x, (sq.fst.app ⟨b⟩).toFunctor.obj x,
          ((CategoryTheory.Cat.Hom.toNatIso
            (Pseudofunctor.StrongTrans.isoApp sq.comm ⟨b⟩)).app x).symm⟩
      congr 1
      try apply heq_of_eq
      apply Iso.ext <;>
        simp only [CategoryTheory.Iso.app_hom, CategoryTheory.Iso.app_inv,
          CategoryTheory.Cat.Hom.toNatIso_hom, CategoryTheory.Cat.Hom.toNatIso_inv,
          Pseudofunctor.StrongTrans.isoApp_hom, Pseudofunctor.StrongTrans.isoApp_inv,
          CategoryTheory.Iso.symm_hom, CategoryTheory.Iso.symm_inv]
    · apply CategoryTheory.Limits.CategoricalPullback.hom_ext
      · simp only [swap, Φ, CategoryTheory.Limits.CategoricalPullback.comp_fst, heqFst]
        show (sq.snd.app ⟨b⟩).toFunctor.map φ =
          𝟙 _ ≫ (sq.snd.app ⟨b⟩).toFunctor.map φ ≫ 𝟙 _
        simp
      · simp only [swap, Φ, CategoryTheory.Limits.CategoricalPullback.comp_snd, heqSnd]
        show (sq.fst.app ⟨b⟩).toFunctor.map φ =
          𝟙 _ ≫ (sq.fst.app ⟨b⟩).toFunctor.map φ ≫ 𝟙 _
        simp
  have hcomp : (Φ ⋙ swap).IsEquivalence :=
    CategoryTheory.Functor.isEquivalence_trans Φ swap
  exact Eq.mpr (congrArg (fun T => T.IsEquivalence) hfun) hcomp

/-- In a 2-Cartesian square over a closed inclusion, the apex maps by a
fibrewise equivalence to the scheme-theoretic inverse image closed substack,
compatibly with the inclusions into the ambient stack. -/
private theorem diagramExistsEquivToInverseImage {K : Type u} [Field K]
    {X Y P' : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hP' : IsDeligneMumford P'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack P' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack P')
    (f : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom Y.X X.X) (W : ClosedSubstack X.X)
    (gp : StackOver.Hom P' Y) (p' : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom P'.X (W.toStackOver X).X)
    (sq : TwoCartesianSquare f (W.inclusionOver X).left)
    (ecomm : @Iso (P'.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (gp.left ≫ f)
      (p' ≫ (W.inclusionOver X).left))
    (hsqapex : sq.apex = P'.X.toSchPseudofunctor)
    (hsqfst : HEq sq.fst gp.left) (hsqsnd : HEq sq.snd p') :
    ∃ e : StackOver.Hom P' ((W.inverseImage f).toStackOver Y),
      e.left.IsFiberwiseEquiv ∧
        (show P'.toOver ⟶ Y.toOver from e ≫ (W.inverseImage f).inclusionOver Y) = gp := by
  classical
  haveI : ((W.inverseImage f).objects).IsClosedUnderMapObj :=
    (W.inverseImage f).isClosedUnderMapObj
  have hland : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : P'.X.toSchPseudofunctor.obj T),
      (W.inverseImage f).objects.prop T ((gp.left.app T).toFunctor.obj w) := by
    intro T w
    haveI : (W.objects.prop T).IsClosedUnderIsomorphisms :=
      W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms T
    have hiso : (f.app T).toFunctor.obj ((gp.left.app T).toFunctor.obj w) ≅
        ((p'.app T).toFunctor.obj w).obj :=
      (CategoryTheory.Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ecomm T)).app w
    exact (W.mem_inverseImage_iff f T _).mpr
      ((W.objects.prop T).prop_of_iso hiso.symm ((p'.app T).toFunctor.obj w).property)
  have hcompStrong : Pseudofunctor.StrongTrans.vcomp ((W.inverseImage f).lift gp.left hland)
      ((W.inverseImage f).objects.ι) = gp.left :=
    (W.inverseImage f).lift_comp_inclusion gp.left hland
  refine ⟨CategoryTheory.Over.homMk ((W.inverseImage f).lift gp.left hland) (by
    show (W.inverseImage f).lift gp.left hland ≫
        ((W.inverseImage f).inclusionOver Y).left ≫ Y.toBase = P'.toBase
    have step1 : (W.inverseImage f).lift gp.left hland ≫
          ((W.inverseImage f).inclusionOver Y).left ≫ Y.toBase =
        ((W.inverseImage f).lift gp.left hland ≫
          ((W.inverseImage f).inclusionOver Y).left) ≫ Y.toBase :=
      (CategoryTheory.Category.assoc _ _ _).symm
    have step2 : ((W.inverseImage f).lift gp.left hland ≫
          ((W.inverseImage f).inclusionOver Y).left) ≫ Y.toBase =
        gp.left ≫ Y.toBase :=
      congrArg (fun x : P'.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor => x ≫ Y.toBase) hcompStrong
    exact step1.trans (step2.trans (CategoryTheory.Over.w gp))), ?_, ?_⟩
  · rw [TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro T
    set b : LocallyDiscrete Scheme.{u}ᵒᵖ := LocallyDiscrete.mk (Opposite.op T) with hbdef
    haveI : (W.objects.prop b).IsClosedUnderIsomorphisms :=
      W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms b
    let commAt := (TwoCartesianSquareAt.mk sq hsqapex hsqfst hsqsnd).comm
    let Φ' := ((twoFibreProductLift.{u, u + 1, u, u + 1} f (W.inclusionOver X).left gp.left
      p' commAt).app b).toFunctor
    haveI hΦ' : Φ'.IsEquivalence :=
      twoCartesianSquareAt_lift_app_isEquivalence sq gp.left p' hsqapex hsqfst hsqsnd b
    let Ψ : ((W.inverseImage f).objects.prop b).FullSubcategory ⥤
        ↑((TauCeti.Stack.twoFiberProduct.{u + 1, u} f (W.inclusionOver X).left).obj b) :=
      { obj := fun v => ⟨v.obj,
          ⟨(f.app b).toFunctor.obj v.obj, (W.mem_inverseImage_iff f b v.obj).mp v.property⟩,
          Iso.refl _⟩
        map := fun {v v'} α => ⟨α.hom,
          CategoryTheory.ObjectProperty.homMk ((f.app b).toFunctor.map α.hom), by
          show (f.app b).toFunctor.map α.hom ≫ 𝟙 _ = 𝟙 _ ≫ (f.app b).toFunctor.map α.hom
          simp⟩
        map_id := fun v => by
          apply CategoryTheory.Limits.CategoricalPullback.hom_ext
          · rfl
          · apply (W.objects.prop b).fullyFaithfulι.map_injective
            show (f.app b).toFunctor.map (𝟙 v.obj) = 𝟙 ((f.app b).toFunctor.obj v.obj)
            exact CategoryTheory.Functor.map_id _ _
        map_comp := fun {v v' v''} α β => by
          apply CategoryTheory.Limits.CategoricalPullback.hom_ext
          · rfl
          · apply (W.objects.prop b).fullyFaithfulι.map_injective
            show (f.app b).toFunctor.map (α.hom ≫ β.hom) =
              (f.app b).toFunctor.map α.hom ≫ (f.app b).toFunctor.map β.hom
            exact CategoryTheory.Functor.map_comp _ _ _ }
    let Ξ : ↑((TauCeti.Stack.twoFiberProduct.{u + 1, u} f (W.inclusionOver X).left).obj b) ⥤
        ((W.inverseImage f).objects.prop b).FullSubcategory :=
      { obj := fun pr => ⟨pr.fst, (W.mem_inverseImage_iff f b pr.fst).mpr
          ((W.objects.prop b).prop_of_iso pr.iso.symm pr.snd.property)⟩
        map := fun {pr pr'} φ => CategoryTheory.ObjectProperty.homMk φ.fst
        map_id := fun pr => by
          show CategoryTheory.ObjectProperty.homMk
              (X := (⟨pr.fst, (W.mem_inverseImage_iff f b pr.fst).mpr
                ((W.objects.prop b).prop_of_iso pr.iso.symm pr.snd.property)⟩ :
                ((W.inverseImage f).objects.prop b).FullSubcategory))
              (Y := (⟨pr.fst, (W.mem_inverseImage_iff f b pr.fst).mpr
                ((W.objects.prop b).prop_of_iso pr.iso.symm pr.snd.property)⟩ :
                ((W.inverseImage f).objects.prop b).FullSubcategory)) (𝟙 pr.fst) = 𝟙 _
          apply CategoryTheory.ObjectProperty.hom_ext
          rfl
        map_comp := fun {pr pr' pr''} φ ψ => by
          show CategoryTheory.ObjectProperty.homMk
              (X := (⟨pr.fst, (W.mem_inverseImage_iff f b pr.fst).mpr
                ((W.objects.prop b).prop_of_iso pr.iso.symm pr.snd.property)⟩ :
                ((W.inverseImage f).objects.prop b).FullSubcategory))
              (Y := (⟨pr''.fst, (W.mem_inverseImage_iff f b pr''.fst).mpr
                ((W.objects.prop b).prop_of_iso pr''.iso.symm pr''.snd.property)⟩ :
                ((W.inverseImage f).objects.prop b).FullSubcategory)) (φ.fst ≫ ψ.fst) =
            CategoryTheory.ObjectProperty.homMk
              (X := (⟨pr.fst, (W.mem_inverseImage_iff f b pr.fst).mpr
                ((W.objects.prop b).prop_of_iso pr.iso.symm pr.snd.property)⟩ :
                ((W.inverseImage f).objects.prop b).FullSubcategory))
              (Y := (⟨pr'.fst, (W.mem_inverseImage_iff f b pr'.fst).mpr
                ((W.objects.prop b).prop_of_iso pr'.iso.symm pr'.snd.property)⟩ :
                ((W.inverseImage f).objects.prop b).FullSubcategory)) φ.fst ≫
            CategoryTheory.ObjectProperty.homMk
              (X := (⟨pr'.fst, (W.mem_inverseImage_iff f b pr'.fst).mpr
                ((W.objects.prop b).prop_of_iso pr'.iso.symm pr'.snd.property)⟩ :
                ((W.inverseImage f).objects.prop b).FullSubcategory))
              (Y := (⟨pr''.fst, (W.mem_inverseImage_iff f b pr''.fst).mpr
                ((W.objects.prop b).prop_of_iso pr''.iso.symm pr''.snd.property)⟩ :
                ((W.inverseImage f).objects.prop b).FullSubcategory)) ψ.fst
          apply CategoryTheory.ObjectProperty.hom_ext
          rfl }
    let Ψequiv : ((W.inverseImage f).objects.prop b).FullSubcategory ≌
        ↑((TauCeti.Stack.twoFiberProduct.{u + 1, u} f (W.inclusionOver X).left).obj b) :=
      { functor := Ψ
        inverse := Ξ
        unitIso := NatIso.ofComponents (fun v => Iso.refl _) (by
          intro v v' α
          apply ((W.inverseImage f).objects.prop b).fullyFaithfulι.map_injective
          simp [Ψ, Ξ])
        counitIso := NatIso.ofComponents (fun pr =>
          CategoryTheory.Limits.CategoricalPullback.mkIso (Iso.refl _)
            ((W.objects.prop b).fullyFaithfulι.preimageIso pr.iso) (by
            obtain ⟨pfst, psnd, piso⟩ := pr
            show (f.app b).toFunctor.map (𝟙 pfst) ≫ piso.hom = 𝟙 _ ≫ piso.hom
            simp)) (by
          intro pr pr' φ
          apply CategoryTheory.Limits.CategoricalPullback.hom_ext
          · show φ.fst ≫ 𝟙 _ = 𝟙 _ ≫ φ.fst
            simp
          · apply (W.objects.prop b).fullyFaithfulι.map_injective
            show (f.app b).toFunctor.map φ.fst ≫ pr'.iso.hom =
              pr.iso.hom ≫ φ.snd.hom
            exact φ.w)
        functor_unitIso_comp := fun v => by
          apply CategoryTheory.Limits.CategoricalPullback.hom_ext
          · show 𝟙 v.obj ≫ 𝟙 v.obj = 𝟙 v.obj
            simp
          · apply (W.objects.prop b).fullyFaithfulι.map_injective
            show (f.app b).toFunctor.map (𝟙 v.obj) ≫ 𝟙 _ = 𝟙 _
            simp }
    let E := Φ'.asEquivalence.trans Ψequiv.symm
    have hℓ : ((W.inverseImage f).objects.prop b).lift (gp.left.app b).toFunctor (hland b) =
        E.functor := by
      refine CategoryTheory.Functor.ext (fun x => ?_) (fun {x y} φ => ?_)
      · congr 1 <;>
          try exact (twoFibreProductLift_app_obj_fst f (W.inclusionOver X).left gp.left p' commAt
            b x).symm
      · apply ((W.inverseImage f).objects.prop b).fullyFaithfulι.map_injective
        show (gp.left.app b).toFunctor.map φ =
          𝟙 _ ≫ (gp.left.app b).toFunctor.map φ ≫ 𝟙 _
        simp
    show (((W.inverseImage f).objects.prop b).lift (gp.left.app b).toFunctor
      (hland b)).IsEquivalence
    rw [hℓ]
    infer_instance
  · apply CategoryTheory.Over.OverMorphism.ext
    show (W.inverseImage f).lift gp.left hland ≫ ((W.inverseImage f).inclusionOver Y).left =
      gp.left
    exact hcompStrong

/-- In a 2-Cartesian square over an open complement inclusion, the apex maps
by a fibrewise equivalence to the open complement of the inverse image closed
substack, compatibly with the inclusions into the ambient stack. -/
private theorem diagramExistsEquivToOpenComplementInverseImage
    {S : Scheme.{u}} {X Y P' : StackOver S}
    (f : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom Y.X X.X) (W : ClosedSubstack X.X)
    (gp : StackOver.Hom P' Y) (p' : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom P'.X (W.openComplement X).1.X)
    (sq : TwoCartesianSquare f (W.openComplement X).2.left)
    (ecomm : @Iso (P'.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (gp.left ≫ f)
      (p' ≫ (W.openComplement X).2.left))
    (hsqapex : sq.apex = P'.X.toSchPseudofunctor)
    (hsqfst : HEq sq.fst gp.left) (hsqsnd : HEq sq.snd p') :
    ∃ e : StackOver.Hom P' (((W.inverseImage f).openComplement Y).1),
      e.left.IsFiberwiseEquiv ∧
        (show P'.toOver ⟶ Y.toOver from
          e ≫ ((W.inverseImage f).openComplement Y).2) = gp := by
  classical
  -- An object of Y avoiding the inverse image maps under f into the open
  -- complement of W, at field-valued points.
  have keyP : ∀ (S : LocallyDiscrete Scheme.{u}ᵒᵖ) (y : Y.X.toSchPseudofunctor.obj S),
      (ClosedSubstack.openComplementObjects Y.X (W.inverseImage f)).prop S y →
      (ClosedSubstack.openComplementObjects X.X W).prop S ((f.app S).toFunctor.obj y) := by
    intro S y hy K _ a hfW
    haveI : (W.objects.prop ⟨Opposite.op (Spec (CommRingCat.of K))⟩).IsClosedUnderIsomorphisms :=
      W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms _
    apply hy K a
    rw [W.mem_inverseImage_iff]
    exact (W.objects.prop _).prop_of_iso
      (Pseudofunctor.StrongTrans.naturalityObjIso f a.op.toLoc y).symm hfW
  -- An object of Y whose image under f is isomorphic to an object of the open
  -- complement of W itself avoids the inverse image, at field-valued points.
  have keyQ : ∀ (S : LocallyDiscrete Scheme.{u}ᵒᵖ) (y : Y.X.toSchPseudofunctor.obj S)
      (u : (W.openComplement X).1.X.toSchPseudofunctor.obj S),
      ((f.app S).toFunctor.obj y ≅ u.obj) →
      (ClosedSubstack.openComplementObjects Y.X (W.inverseImage f)).prop S y := by
    intro S y u hiso K _ a hmem
    haveI : (W.objects.prop ⟨Opposite.op (Spec (CommRingCat.of K))⟩).IsClosedUnderIsomorphisms :=
      W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms _
    apply u.property K a
    rw [W.mem_inverseImage_iff] at hmem
    exact (W.objects.prop _).prop_of_iso
      ((Pseudofunctor.StrongTrans.naturalityObjIso f a.op.toLoc y) ≪≫
        (X.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.mapIso hiso) hmem
  have hland : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : P'.X.toSchPseudofunctor.obj T),
      (ClosedSubstack.openComplementObjects Y.X (W.inverseImage f)).prop T
        ((gp.left.app T).toFunctor.obj w) := by
    intro T w
    have hiso : (f.app T).toFunctor.obj ((gp.left.app T).toFunctor.obj w) ≅
        ((p'.app T).toFunctor.obj w).obj :=
      (CategoryTheory.Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ecomm T)).app w
    exact keyQ T ((gp.left.app T).toFunctor.obj w) ((p'.app T).toFunctor.obj w) hiso
  have hQstack : (ClosedSubstack.openComplementObjects Y.X
      (W.inverseImage f)).fullsubcategory.IsStack Scheme.fppfTopology :=
    ClosedSubstack.openComplement_isStack Y.X (W.inverseImage f)
  have hcompGen : ∀ (P : Y.X.toSchPseudofunctor.ObjectProperty) [P.IsClosedUnderMapObj]
      (hStack : P.fullsubcategory.IsStack Scheme.fppfTopology)
      (φ : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom P'.X Y.X)
      (h : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : P'.X.toSchPseudofunctor.obj T),
        P.prop T ((φ.app T).toFunctor.obj w)),
      Pseudofunctor.StrongTrans.vcomp
        (IntegralSubstack.fullSubstackLift P hStack φ h) P.ι = φ := by
    intro P _ hStack φ h
    cases φ with | mk app nat nn ni nc =>
    simp only [IntegralSubstack.fullSubstackLift, Pseudofunctor.StrongTrans.vcomp,
      Pseudofunctor.StrongTrans.mkOfOplax, Oplax.StrongTrans.vcomp,
      Oplax.StrongTrans.mkOfOplax, Oplax.OplaxTrans.vcomp,
      Pseudofunctor.StrongTrans.toOplax, Oplax.StrongTrans.toOplax]
    congr 1
    funext a b f
    apply Iso.ext
    ext x
    simp
    change (nat f).hom.toNatTrans.app x ≫ 𝟙 _ = (nat f).hom.toNatTrans.app x
    exact CategoryTheory.Category.comp_id _
  have hcompStrong : Pseudofunctor.StrongTrans.vcomp
      (IntegralSubstack.fullSubstackLift
        (ClosedSubstack.openComplementObjects Y.X (W.inverseImage f)) hQstack gp.left hland)
      (ClosedSubstack.openComplementObjects Y.X (W.inverseImage f)).ι = gp.left :=
    hcompGen _ hQstack gp.left hland
  refine ⟨CategoryTheory.Over.homMk
    (IntegralSubstack.fullSubstackLift
      (ClosedSubstack.openComplementObjects Y.X (W.inverseImage f)) hQstack gp.left hland) (by
    show IntegralSubstack.fullSubstackLift
          (ClosedSubstack.openComplementObjects Y.X (W.inverseImage f)) hQstack gp.left hland ≫
        ((W.inverseImage f).openComplement Y).2.left ≫ Y.toBase = P'.toBase
    have step1 : IntegralSubstack.fullSubstackLift
          (ClosedSubstack.openComplementObjects Y.X (W.inverseImage f)) hQstack gp.left hland ≫
          ((W.inverseImage f).openComplement Y).2.left ≫ Y.toBase =
        (IntegralSubstack.fullSubstackLift
          (ClosedSubstack.openComplementObjects Y.X (W.inverseImage f)) hQstack gp.left hland ≫
          ((W.inverseImage f).openComplement Y).2.left) ≫ Y.toBase :=
      (CategoryTheory.Category.assoc _ _ _).symm
    have step2 : (IntegralSubstack.fullSubstackLift
          (ClosedSubstack.openComplementObjects Y.X (W.inverseImage f)) hQstack gp.left hland ≫
          ((W.inverseImage f).openComplement Y).2.left) ≫ Y.toBase =
        gp.left ≫ Y.toBase :=
      congrArg (fun x : P'.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor => x ≫ Y.toBase)
        hcompStrong
    exact step1.trans (step2.trans (CategoryTheory.Over.w gp))), ?_, ?_⟩
  · rw [TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro T
    set b : LocallyDiscrete Scheme.{u}ᵒᵖ := LocallyDiscrete.mk (Opposite.op T) with hbdef
    let commAt := (TwoCartesianSquareAt.mk sq hsqapex hsqfst hsqsnd).comm
    let Φ' := ((twoFibreProductLift.{u, u + 1, u, u + 1} f (W.openComplement X).2.left gp.left
      p' commAt).app b).toFunctor
    haveI hΦ' : Φ'.IsEquivalence :=
      twoCartesianSquareAt_lift_app_isEquivalence sq gp.left p' hsqapex hsqfst hsqsnd b
    let Ψ : (((ClosedSubstack.openComplementObjects Y.X (W.inverseImage f)).prop b).FullSubcategory) ⥤
        ↑((TauCeti.Stack.twoFiberProduct.{u + 1, u} f (W.openComplement X).2.left).obj b) :=
      { obj := fun v => ⟨v.obj,
          ⟨(f.app b).toFunctor.obj v.obj, keyP b v.obj v.property⟩, Iso.refl _⟩
        map := fun {v v'} α => ⟨α.hom,
          CategoryTheory.ObjectProperty.homMk ((f.app b).toFunctor.map α.hom), by
          show (f.app b).toFunctor.map α.hom ≫ 𝟙 _ = 𝟙 _ ≫ (f.app b).toFunctor.map α.hom
          simp⟩
        map_id := fun v => by
          apply CategoryTheory.Limits.CategoricalPullback.hom_ext
          · rfl
          · apply ((ClosedSubstack.openComplementObjects X.X W).prop b).fullyFaithfulι.map_injective
            show (f.app b).toFunctor.map (𝟙 v.obj) = 𝟙 ((f.app b).toFunctor.obj v.obj)
            exact CategoryTheory.Functor.map_id _ _
        map_comp := fun {v v' v''} α β => by
          apply CategoryTheory.Limits.CategoricalPullback.hom_ext
          · rfl
          · apply ((ClosedSubstack.openComplementObjects X.X W).prop b).fullyFaithfulι.map_injective
            show (f.app b).toFunctor.map (α.hom ≫ β.hom) =
              (f.app b).toFunctor.map α.hom ≫ (f.app b).toFunctor.map β.hom
            exact CategoryTheory.Functor.map_comp _ _ _ }
    let Ξ : ↑((TauCeti.Stack.twoFiberProduct.{u + 1, u} f (W.openComplement X).2.left).obj b) ⥤
        (((ClosedSubstack.openComplementObjects Y.X (W.inverseImage f)).prop b).FullSubcategory) :=
      { obj := fun pr => ⟨pr.fst, keyQ b pr.fst pr.snd pr.iso⟩
        map := fun {pr pr'} φ => CategoryTheory.ObjectProperty.homMk φ.fst
        map_id := fun pr => by
          apply CategoryTheory.ObjectProperty.hom_ext
          exact CategoryTheory.Limits.CategoricalPullback.id_fst pr
        map_comp := fun {pr pr' pr''} φ ψ => by
          apply CategoryTheory.ObjectProperty.hom_ext
          exact CategoryTheory.Limits.CategoricalPullback.comp_fst φ ψ }
    let Ψequiv : (((ClosedSubstack.openComplementObjects Y.X (W.inverseImage f)).prop b).FullSubcategory) ≌
        ↑((TauCeti.Stack.twoFiberProduct.{u + 1, u} f (W.openComplement X).2.left).obj b) :=
      { functor := Ψ
        inverse := Ξ
        unitIso := NatIso.ofComponents (fun v => Iso.refl _) (by
          intro v v' α
          apply ((ClosedSubstack.openComplementObjects Y.X (W.inverseImage f)).prop
            b).fullyFaithfulι.map_injective
          simp [Ψ, Ξ])
        counitIso := NatIso.ofComponents (fun pr =>
          CategoryTheory.Limits.CategoricalPullback.mkIso (Iso.refl _)
            (((ClosedSubstack.openComplementObjects X.X W).prop b).fullyFaithfulι.preimageIso
              pr.iso) (by
            obtain ⟨pfst, psnd, piso⟩ := pr
            show (f.app b).toFunctor.map (𝟙 pfst) ≫ piso.hom = 𝟙 _ ≫ piso.hom
            simp)) (by
          intro pr pr' φ
          apply CategoryTheory.Limits.CategoricalPullback.hom_ext
          · show φ.fst ≫ 𝟙 _ = 𝟙 _ ≫ φ.fst
            simp
          · apply ((ClosedSubstack.openComplementObjects X.X W).prop
              b).fullyFaithfulι.map_injective
            show (f.app b).toFunctor.map φ.fst ≫ pr'.iso.hom =
              pr.iso.hom ≫ φ.snd.hom
            exact φ.w)
        functor_unitIso_comp := fun v => by
          apply CategoryTheory.Limits.CategoricalPullback.hom_ext
          · show 𝟙 v.obj ≫ 𝟙 v.obj = 𝟙 v.obj
            simp
          · apply ((ClosedSubstack.openComplementObjects X.X W).prop
              b).fullyFaithfulι.map_injective
            show (f.app b).toFunctor.map (𝟙 v.obj) ≫ 𝟙 _ = 𝟙 _
            simp }
    let E := Φ'.asEquivalence.trans Ψequiv.symm
    have hℓ : (((ClosedSubstack.openComplementObjects Y.X (W.inverseImage f)).prop b).lift
        (gp.left.app b).toFunctor (hland b)) = E.functor := by
      refine CategoryTheory.Functor.ext (fun x => ?_) (fun {x y} φ => ?_)
      · congr 1 <;>
          try exact (twoFibreProductLift_app_obj_fst f (W.openComplement X).2.left gp.left p'
            commAt b x).symm
      · apply (((ClosedSubstack.openComplementObjects Y.X (W.inverseImage f)).prop
          b).fullyFaithfulι).map_injective
        show (gp.left.app b).toFunctor.map φ =
          𝟙 _ ≫ (gp.left.app b).toFunctor.map φ ≫ 𝟙 _
        simp
    show ((((ClosedSubstack.openComplementObjects Y.X (W.inverseImage f)).prop b).lift
      (gp.left.app b).toFunctor (hland b))).IsEquivalence
    rw [hℓ]
    infer_instance
  · apply CategoryTheory.Over.OverMorphism.ext
    show IntegralSubstack.fullSubstackLift
          (ClosedSubstack.openComplementObjects Y.X (W.inverseImage f)) hQstack gp.left hland ≫
        ((W.inverseImage f).openComplement Y).2.left =
      gp.left
    exact hcompStrong

/-- Flat pullback along a flat morphism commutes with proper pushforward along
a proper morphism in a 2-Cartesian square, on rational cycles: the flat
pullback of the proper pushforward is the proper pushforward of the flat
pullback from the cartesian apex. -/
private theorem diagramFlatCycle_comp_cyclePush_cartesian {K : Type u} [Field K]
    {P Y Y' P' : StackOver (Spec (CommRingCat.of K))}
    (hP : IsDeligneMumford P.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack P ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack P)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hY' : IsDeligneMumford Y'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
    (hP' : IsDeligneMumford P'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack P' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack P')
    (p : StackOver.Hom P Y) (hp : IsProperMorphismDMStacks hP hY p)
    (g : StackOver.Hom Y' Y) (hg : IsFlatMorphismDMStacks g.left) (n : ℕ)
    (hgn : IsPureRelativeDimensionDMStacks g.left n)
    (gp : StackOver.Hom P' Y') (hgp : IsProperMorphismDMStacks hP' hY' gp)
    (p' : StackOver.Hom P' P) (hp'flat : IsFlatMorphismDMStacks p'.left)
    (hp'dim : IsPureRelativeDimensionDMStacks p'.left n)
    (hsq : IsTwoCartesian gp.left p'.left g.left p.left)
    (k : ℤ) (β : rationalCycleGroupDMStack P hP.1 hP.2.1 hP.2.2 k) :
    (flatPullbackCycleMap hY' hY g hg n hgn
        (flat_pullback_dimension_over_field K hY' hY g hg n hgn) k)
      ((cyclePushforward hP hY p hp k) β) =
    (cyclePushforward hP' hY' gp hgp (k + (n : ℤ)))
      ((flatPullbackCycleMap hP' hP p' hp'flat n hp'dim
        (flat_pullback_dimension_over_field K hP' hP p' hp'flat n hp'dim) k) β) := by
  obtain ⟨sqT, hsqapex, hsqfst, hsqsnd⟩ := hsq
  have hsq' : IsTwoCartesian p'.left gp.left p.left g.left :=
    ⟨diagramTwoCartesianSquare_transpose sqT, by exact hsqapex, by exact hsqsnd, by exact hsqfst⟩
  exact LinearMap.congr_fun
    (openImmersionPushforwardBaseChange_cycleLevel Y Y' P P' hY hY' hP hP' g p gp p' n hg hgn
      hp hgp hp'flat hp'dim hsq' k) β

/-- The localization diagram for the bundle projections: descended closed
pushforwards and open restrictions for the base and the total spaces, exactness and
surjectivity, and commutation with the flat pullbacks along the projections. -/
@[blueprint "vector_bundle_nonnegative_cycle_trivial_bundle.localization_gluing.diagram"]
theorem vectorBundleNonnegativeCycleTrivialBundleLocalizationGluingDiagram
    {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r E)
    (hV : IsDeligneMumford bundle.total ∧
      dmFiniteTypeProperStacks.IsSeparatedStack ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack ⟨bundle.total, bundle.proj.vcomp X.toBase⟩)
    (hf : IsFlatMorphismDMStacks bundle.proj)
    (hr : IsPureRelativeDimensionDMStacks bundle.proj r)
    (d : ℤ)
    (Z₀ : ClosedSubstack X.X)
    (hZ : IsDeligneMumford (Z₀.toStackOver X).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (Z₀.toStackOver X) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (Z₀.toStackOver X))
    (hU : IsDeligneMumford (Z₀.openComplement X).1.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (Z₀.openComplement X).1 ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (Z₀.openComplement X).1)
    (bundleZ : AlgebraicVectorBundleTotalSpaceZeroSection (Z₀.toStackOver X).X hZ.1 r
      (stackFiniteLocallyFree_pullback (Z₀.inclusionOver X).left E))
    (bundleU : AlgebraicVectorBundleTotalSpaceZeroSection (Z₀.openComplement X).1.X hU.1 r
      (stackFiniteLocallyFree_pullback (Z₀.openComplement X).2.left E))
    (hVZ : IsDeligneMumford bundleZ.total ∧
      dmFiniteTypeProperStacks.IsSeparatedStack
        ⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩ ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack
        ⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩)
    (hfZ : IsFlatMorphismDMStacks bundleZ.proj)
    (hrZ : IsPureRelativeDimensionDMStacks bundleZ.proj r)
    (hVU : IsDeligneMumford bundleU.total ∧
      dmFiniteTypeProperStacks.IsSeparatedStack
        ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack
        ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩)
    (hfU : IsFlatMorphismDMStacks bundleU.proj)
    (hrU : IsPureRelativeDimensionDMStacks bundleU.proj r)
    (gVZ : StackOver.Hom ⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩
      ⟨bundle.total, bundle.proj.vcomp X.toBase⟩)
    (eVZ : (gVZ.left ≫ bundle.proj : bundleZ.total.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≅
      bundleZ.proj ≫ (Z₀.inclusionOver X).left)
    (sqVZ : TwoCartesianSquare bundle.proj (Z₀.inclusionOver X).left)
    (gVU : StackOver.Hom ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩
      ⟨bundle.total, bundle.proj.vcomp X.toBase⟩)
    (hgVUflat : IsFlatMorphismDMStacks gVU.left)
    (hgVUpure : IsPureRelativeDimensionDMStacks gVU.left 0)
    (eVU : (gVU.left ≫ bundle.proj : bundleU.total.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≅
      bundleU.proj ≫ (Z₀.openComplement X).2.left)
    (sqVU : TwoCartesianSquare bundle.proj (Z₀.openComplement X).2.left)
    (_hsqVZ : sqVZ.apex = bundleZ.total.toSchPseudofunctor ∧
      HEq sqVZ.fst gVZ.left ∧ HEq sqVZ.snd bundleZ.proj ∧ HEq sqVZ.comm eVZ)
    (_hsqVU : sqVU.apex = bundleU.total.toSchPseudofunctor ∧
      HEq sqVU.fst gVU.left ∧ HEq sqVU.snd bundleU.proj ∧ HEq sqVU.comm eVU) :
    ∃ (pushZ : (rationalCycleGroupDMStack (Z₀.toStackOver X) hZ.1 hZ.2.1 hZ.2.2 d ⧸
          rationalEquivalenceSubspace K (Z₀.toStackOver X) hZ d) →ₗ[ℚ]
        (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 d ⧸
          rationalEquivalenceSubspace K X hX d))
      (restrictX : (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 d ⧸
          rationalEquivalenceSubspace K X hX d) →ₗ[ℚ]
        (rationalCycleGroupDMStack (Z₀.openComplement X).1 hU.1 hU.2.1 hU.2.2 d ⧸
          rationalEquivalenceSubspace K (Z₀.openComplement X).1 hU d))
      (pushVZ : (rationalCycleGroupDMStack
            ⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩
            hVZ.1 hVZ.2.1 hVZ.2.2 (d + (r : ℤ)) ⧸
          rationalEquivalenceSubspace K
            ⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩ hVZ (d + (r : ℤ))) →ₗ[ℚ]
        (rationalCycleGroupDMStack ⟨bundle.total, bundle.proj.vcomp X.toBase⟩
            hV.1 hV.2.1 hV.2.2 (d + (r : ℤ)) ⧸
          rationalEquivalenceSubspace K ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ hV (d + (r : ℤ))))
      (restrictVU : (rationalCycleGroupDMStack ⟨bundle.total, bundle.proj.vcomp X.toBase⟩
            hV.1 hV.2.1 hV.2.2 (d + (r : ℤ)) ⧸
          rationalEquivalenceSubspace K ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ hV (d + (r : ℤ))) →ₗ[ℚ]
        (rationalCycleGroupDMStack
            ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩
            hVU.1 hVU.2.1 hVU.2.2 (d + (r : ℤ)) ⧸
          rationalEquivalenceSubspace K
            ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ hVU (d + (r : ℤ)))),
      Function.Surjective restrictX ∧ Function.Exact pushVZ restrictVU ∧
      (∀ x, FlatPullback K hV hX
          (Over.homMk bundle.proj rfl :
            StackOver.Hom ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ X) hf r hr d (pushZ x) =
        pushVZ (FlatPullback K hVZ hZ
          (Over.homMk bundleZ.proj rfl :
            StackOver.Hom ⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩
              (Z₀.toStackOver X)) hfZ r hrZ d x)) ∧
      (∀ x, FlatPullback K hVU hU
          (Over.homMk bundleU.proj rfl :
            StackOver.Hom ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩
              (Z₀.openComplement X).1) hfU r hrU d (restrictX x) =
        restrictVU (FlatPullback K hV hX
          (Over.homMk bundle.proj rfl :
            StackOver.Hom ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ X) hf r hr d x)) := by
  classical
  -- Base localization data.
  obtain ⟨hZ', hiX⟩ := chowLocalizationClosedProper X Z₀ hX
  obtain ⟨hjX, hjXdim, _hjopen⟩ := chowLocalizationOpenFlat X Z₀ hX
  have hdescX : Submodule.map (cyclePushforward hZ hX (Z₀.inclusionOver X) hiX d)
      (rationalEquivalenceSubspace K (Z₀.toStackOver X) hZ d) ≤
        rationalEquivalenceSubspace K X hX d :=
    (pushforward_descends K d).choose hZ hX (Z₀.inclusionOver X) hiX
  set pushZ : (rationalCycleGroupDMStack (Z₀.toStackOver X) hZ.1 hZ.2.1 hZ.2.2 d ⧸
        rationalEquivalenceSubspace K (Z₀.toStackOver X) hZ d) →ₗ[ℚ]
      (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 d ⧸
        rationalEquivalenceSubspace K X hX d) :=
    (rationalEquivalenceSubspace K (Z₀.toStackOver X) hZ d).mapQ
      (rationalEquivalenceSubspace K X hX d)
      (cyclePushforward hZ hX (Z₀.inclusionOver X) hiX d)
      (Submodule.map_le_iff_le_comap.mp hdescX) with hpushZdef
  set restrictX : (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 d ⧸
        rationalEquivalenceSubspace K X hX d) →ₗ[ℚ]
      (rationalCycleGroupDMStack (Z₀.openComplement X).1 hU.1 hU.2.1 hU.2.2 d ⧸
        rationalEquivalenceSubspace K (Z₀.openComplement X).1 hU d) :=
    cast (congrArg (fun t : ℤ =>
        (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 d ⧸
          rationalEquivalenceSubspace K X hX d) →ₗ[ℚ]
        (rationalCycleGroupDMStack (Z₀.openComplement X).1 hU.1 hU.2.1 hU.2.2 t ⧸
          rationalEquivalenceSubspace K (Z₀.openComplement X).1 hU t)) (Int.add_zero d))
      (FlatPullback K hU hX (Z₀.openComplement X).2 hjX 0 hjXdim d) with hrestrictXdef
  have hsurjX : Function.Surjective restrictX :=
    (chowLocalizationExactSurjective X Z₀ hX hZ hU hiX hjX hjXdim d hdescX).2
  -- Localization data for the total space along the inverse image closed substack.
  set ZV : ClosedSubstack (⟨bundle.total, bundle.proj.vcomp X.toBase⟩ :
    StackOver (Spec (CommRingCat.of K))).X := Z₀.inverseImage bundle.proj with hZVdef
  obtain ⟨hZV, hiV⟩ := chowLocalizationClosedProper ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ ZV hV
  obtain ⟨hjV, hjVdim, _hjVopen⟩ := chowLocalizationOpenFlat ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ ZV hV
  have hUV : IsDeligneMumford (ZV.openComplement ⟨bundle.total, bundle.proj.vcomp X.toBase⟩).1.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (ZV.openComplement ⟨bundle.total, bundle.proj.vcomp X.toBase⟩).1 ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack (ZV.openComplement ⟨bundle.total, bundle.proj.vcomp X.toBase⟩).1 :=
    chowLocalizationOpenGood ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ ZV hV
  have hdescV : Submodule.map (cyclePushforward hZV hV (ZV.inclusionOver ⟨bundle.total, bundle.proj.vcomp X.toBase⟩) hiV (d + (r : ℤ)))
      (rationalEquivalenceSubspace K (ZV.toStackOver ⟨bundle.total, bundle.proj.vcomp X.toBase⟩) hZV (d + (r : ℤ))) ≤
        rationalEquivalenceSubspace K ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ hV (d + (r : ℤ)) :=
    (pushforward_descends K (d + (r : ℤ))).choose hZV hV (ZV.inclusionOver ⟨bundle.total, bundle.proj.vcomp X.toBase⟩) hiV
  set pushV : (rationalCycleGroupDMStack (ZV.toStackOver ⟨bundle.total, bundle.proj.vcomp X.toBase⟩) hZV.1 hZV.2.1 hZV.2.2 (d + (r : ℤ)) ⧸
        rationalEquivalenceSubspace K (ZV.toStackOver ⟨bundle.total, bundle.proj.vcomp X.toBase⟩) hZV (d + (r : ℤ))) →ₗ[ℚ]
      (rationalCycleGroupDMStack ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ hV.1 hV.2.1 hV.2.2 (d + (r : ℤ)) ⧸
        rationalEquivalenceSubspace K ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ hV (d + (r : ℤ))) :=
    (rationalEquivalenceSubspace K (ZV.toStackOver ⟨bundle.total, bundle.proj.vcomp X.toBase⟩) hZV (d + (r : ℤ))).mapQ
      (rationalEquivalenceSubspace K ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ hV (d + (r : ℤ)))
      (cyclePushforward hZV hV (ZV.inclusionOver ⟨bundle.total, bundle.proj.vcomp X.toBase⟩) hiV (d + (r : ℤ)))
      (Submodule.map_le_iff_le_comap.mp hdescV) with hpushVdef
  set restrictV : (rationalCycleGroupDMStack ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ hV.1 hV.2.1 hV.2.2 (d + (r : ℤ)) ⧸
        rationalEquivalenceSubspace K ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ hV (d + (r : ℤ))) →ₗ[ℚ]
      (rationalCycleGroupDMStack (ZV.openComplement ⟨bundle.total, bundle.proj.vcomp X.toBase⟩).1 hUV.1 hUV.2.1 hUV.2.2 (d + (r : ℤ)) ⧸
        rationalEquivalenceSubspace K (ZV.openComplement ⟨bundle.total, bundle.proj.vcomp X.toBase⟩).1 hUV (d + (r : ℤ))) :=
    cast (congrArg (fun t : ℤ =>
        (rationalCycleGroupDMStack ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ hV.1 hV.2.1 hV.2.2 (d + (r : ℤ)) ⧸
          rationalEquivalenceSubspace K ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ hV (d + (r : ℤ))) →ₗ[ℚ]
        (rationalCycleGroupDMStack (ZV.openComplement ⟨bundle.total, bundle.proj.vcomp X.toBase⟩).1 hUV.1 hUV.2.1 hUV.2.2 t ⧸
          rationalEquivalenceSubspace K (ZV.openComplement ⟨bundle.total, bundle.proj.vcomp X.toBase⟩).1 hUV t))
        (Int.add_zero (d + (r : ℤ))))
      (FlatPullback K hUV hV (ZV.openComplement ⟨bundle.total, bundle.proj.vcomp X.toBase⟩).2 hjV 0 hjVdim (d + (r : ℤ)))
    with hrestrictVdef
  have hexactV : Function.Exact pushV restrictV :=
    (chowLocalizationExactSurjective ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ ZV hV hZV hUV hiV hjV hjVdim (d + (r : ℤ)) hdescV).1
  -- Equivalences of the total spaces over Z₀ and U with the inverse-image stacks.
  obtain ⟨eZ, heZequiv, heZcomp⟩ := diagramExistsEquivToInverseImage hX hV hVZ
    bundle.proj Z₀ gVZ bundleZ.proj sqVZ eVZ _hsqVZ.1 _hsqVZ.2.1 _hsqVZ.2.2.1
  obtain ⟨eU, heUequiv, heUcomp⟩ := diagramExistsEquivToOpenComplementInverseImage
    bundle.proj Z₀ gVU bundleU.proj sqVU eVU _hsqVU.1 _hsqVU.2.1 _hsqVU.2.2.1
  subst heZcomp
  subst heUcomp
  obtain ⟨heZproper, heZflat, heZdim⟩ :=
    equiv_isProper_flat_pureDimensionZero hVZ hZV eZ heZequiv
  obtain ⟨heUproper, heUflat, heUdim⟩ :=
    equiv_isProper_flat_pureDimensionZero hVU hUV eU heUequiv
  have hgVZproper := dmStackProperComposition hVZ hZV hV eZ
    (ZV.inclusionOver ⟨bundle.total, bundle.proj.vcomp X.toBase⟩) heZproper hiV
  have hdescVZ : Submodule.map
      (cyclePushforward hVZ hV (show (⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩ : StackOver (Spec (CommRingCat.of K))).toOver ⟶ (⟨bundle.total, bundle.proj.vcomp X.toBase⟩ : StackOver (Spec (CommRingCat.of K))).toOver from eZ ≫ ZV.inclusionOver ⟨bundle.total, bundle.proj.vcomp X.toBase⟩) hgVZproper (d + (r : ℤ)))
      (rationalEquivalenceSubspace K ⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩ hVZ (d + (r : ℤ))) ≤
        rationalEquivalenceSubspace K ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ hV (d + (r : ℤ)) :=
    (pushforward_descends K (d + (r : ℤ))).choose hVZ hV (show (⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩ : StackOver (Spec (CommRingCat.of K))).toOver ⟶ (⟨bundle.total, bundle.proj.vcomp X.toBase⟩ : StackOver (Spec (CommRingCat.of K))).toOver from eZ ≫ ZV.inclusionOver ⟨bundle.total, bundle.proj.vcomp X.toBase⟩) hgVZproper
  have hdescEZ : Submodule.map (cyclePushforward hVZ hZV eZ heZproper (d + (r : ℤ)))
      (rationalEquivalenceSubspace K ⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩ hVZ (d + (r : ℤ))) ≤
        rationalEquivalenceSubspace K (ZV.toStackOver ⟨bundle.total, bundle.proj.vcomp X.toBase⟩) hZV (d + (r : ℤ)) :=
    (pushforward_descends K (d + (r : ℤ))).choose hVZ hZV eZ heZproper
  have hdescEU : Submodule.map (cyclePushforward hVU hUV eU heUproper (d + (r : ℤ)))
      (rationalEquivalenceSubspace K ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ hVU (d + (r : ℤ))) ≤
        rationalEquivalenceSubspace K (ZV.openComplement ⟨bundle.total, bundle.proj.vcomp X.toBase⟩).1 hUV (d + (r : ℤ)) :=
    (pushforward_descends K (d + (r : ℤ))).choose hVU hUV eU heUproper
  set pushVZ : (rationalCycleGroupDMStack ⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩ hVZ.1 hVZ.2.1 hVZ.2.2 (d + (r : ℤ)) ⧸
        rationalEquivalenceSubspace K ⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩ hVZ (d + (r : ℤ))) →ₗ[ℚ]
      (rationalCycleGroupDMStack ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ hV.1 hV.2.1 hV.2.2 (d + (r : ℤ)) ⧸
        rationalEquivalenceSubspace K ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ hV (d + (r : ℤ))) :=
    (rationalEquivalenceSubspace K ⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩ hVZ (d + (r : ℤ))).mapQ
      (rationalEquivalenceSubspace K ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ hV (d + (r : ℤ)))
      (cyclePushforward hVZ hV (show (⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩ : StackOver (Spec (CommRingCat.of K))).toOver ⟶ (⟨bundle.total, bundle.proj.vcomp X.toBase⟩ : StackOver (Spec (CommRingCat.of K))).toOver from eZ ≫ ZV.inclusionOver ⟨bundle.total, bundle.proj.vcomp X.toBase⟩) hgVZproper (d + (r : ℤ)))
      (Submodule.map_le_iff_le_comap.mp hdescVZ) with hpushVZdef
  set restrictVU : (rationalCycleGroupDMStack ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ hV.1 hV.2.1 hV.2.2 (d + (r : ℤ)) ⧸
        rationalEquivalenceSubspace K ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ hV (d + (r : ℤ))) →ₗ[ℚ]
      (rationalCycleGroupDMStack ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ hVU.1 hVU.2.1 hVU.2.2 (d + (r : ℤ)) ⧸
        rationalEquivalenceSubspace K ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ hVU (d + (r : ℤ))) :=
    cast (congrArg (fun t : ℤ =>
        (rationalCycleGroupDMStack ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ hV.1 hV.2.1 hV.2.2 (d + (r : ℤ)) ⧸
          rationalEquivalenceSubspace K ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ hV (d + (r : ℤ))) →ₗ[ℚ]
        (rationalCycleGroupDMStack ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ hVU.1 hVU.2.1 hVU.2.2 t ⧸
          rationalEquivalenceSubspace K ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ hVU t)) (Int.add_zero (d + (r : ℤ))))
      (FlatPullback K hVU hV (show (⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ : StackOver (Spec (CommRingCat.of K))).toOver ⟶ (⟨bundle.total, bundle.proj.vcomp X.toBase⟩ : StackOver (Spec (CommRingCat.of K))).toOver from eU ≫ (ZV.openComplement ⟨bundle.total, bundle.proj.vcomp X.toBase⟩).2) hgVUflat 0 hgVUpure (d + (r : ℤ)))
    with hrestrictVUdef
  set pushEZ : (rationalCycleGroupDMStack ⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩ hVZ.1 hVZ.2.1 hVZ.2.2 (d + (r : ℤ)) ⧸
        rationalEquivalenceSubspace K ⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩ hVZ (d + (r : ℤ))) →ₗ[ℚ]
      (rationalCycleGroupDMStack (ZV.toStackOver ⟨bundle.total, bundle.proj.vcomp X.toBase⟩) hZV.1 hZV.2.1 hZV.2.2 (d + (r : ℤ)) ⧸
        rationalEquivalenceSubspace K (ZV.toStackOver ⟨bundle.total, bundle.proj.vcomp X.toBase⟩) hZV (d + (r : ℤ))) :=
    (rationalEquivalenceSubspace K ⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩ hVZ (d + (r : ℤ))).mapQ
      (rationalEquivalenceSubspace K (ZV.toStackOver ⟨bundle.total, bundle.proj.vcomp X.toBase⟩) hZV (d + (r : ℤ)))
      (cyclePushforward hVZ hZV eZ heZproper (d + (r : ℤ)))
      (Submodule.map_le_iff_le_comap.mp hdescEZ) with hpushEZdef
  set pushEU : (rationalCycleGroupDMStack ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ hVU.1 hVU.2.1 hVU.2.2 (d + (r : ℤ)) ⧸
        rationalEquivalenceSubspace K ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ hVU (d + (r : ℤ))) →ₗ[ℚ]
      (rationalCycleGroupDMStack (ZV.openComplement ⟨bundle.total, bundle.proj.vcomp X.toBase⟩).1 hUV.1 hUV.2.1 hUV.2.2 (d + (r : ℤ)) ⧸
        rationalEquivalenceSubspace K (ZV.openComplement ⟨bundle.total, bundle.proj.vcomp X.toBase⟩).1 hUV (d + (r : ℤ))) :=
    (rationalEquivalenceSubspace K ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ hVU (d + (r : ℤ))).mapQ
      (rationalEquivalenceSubspace K (ZV.openComplement ⟨bundle.total, bundle.proj.vcomp X.toBase⟩).1 hUV (d + (r : ℤ)))
      (cyclePushforward hVU hUV eU heUproper (d + (r : ℤ)))
      (Submodule.map_le_iff_le_comap.mp hdescEU) with hpushEUdef
  set flatEZ : (rationalCycleGroupDMStack (ZV.toStackOver ⟨bundle.total, bundle.proj.vcomp X.toBase⟩) hZV.1 hZV.2.1 hZV.2.2 (d + (r : ℤ)) ⧸
        rationalEquivalenceSubspace K (ZV.toStackOver ⟨bundle.total, bundle.proj.vcomp X.toBase⟩) hZV (d + (r : ℤ))) →ₗ[ℚ]
      (rationalCycleGroupDMStack ⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩ hVZ.1 hVZ.2.1 hVZ.2.2 (d + (r : ℤ)) ⧸
        rationalEquivalenceSubspace K ⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩ hVZ (d + (r : ℤ))) :=
    cast (congrArg (fun t : ℤ =>
        (rationalCycleGroupDMStack (ZV.toStackOver ⟨bundle.total, bundle.proj.vcomp X.toBase⟩) hZV.1 hZV.2.1 hZV.2.2 (d + (r : ℤ)) ⧸
          rationalEquivalenceSubspace K (ZV.toStackOver ⟨bundle.total, bundle.proj.vcomp X.toBase⟩) hZV (d + (r : ℤ))) →ₗ[ℚ]
        (rationalCycleGroupDMStack ⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩ hVZ.1 hVZ.2.1 hVZ.2.2 t ⧸
          rationalEquivalenceSubspace K ⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩ hVZ t)) (Int.add_zero (d + (r : ℤ))))
      (FlatPullback K hVZ hZV eZ heZflat 0 heZdim (d + (r : ℤ))) with hflatEZdef
  set flatEU : (rationalCycleGroupDMStack (ZV.openComplement ⟨bundle.total, bundle.proj.vcomp X.toBase⟩).1 hUV.1 hUV.2.1 hUV.2.2 (d + (r : ℤ)) ⧸
        rationalEquivalenceSubspace K (ZV.openComplement ⟨bundle.total, bundle.proj.vcomp X.toBase⟩).1 hUV (d + (r : ℤ))) →ₗ[ℚ]
      (rationalCycleGroupDMStack ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ hVU.1 hVU.2.1 hVU.2.2 (d + (r : ℤ)) ⧸
        rationalEquivalenceSubspace K ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ hVU (d + (r : ℤ))) :=
    cast (congrArg (fun t : ℤ =>
        (rationalCycleGroupDMStack (ZV.openComplement ⟨bundle.total, bundle.proj.vcomp X.toBase⟩).1 hUV.1 hUV.2.1 hUV.2.2 (d + (r : ℤ)) ⧸
          rationalEquivalenceSubspace K (ZV.openComplement ⟨bundle.total, bundle.proj.vcomp X.toBase⟩).1 hUV (d + (r : ℤ))) →ₗ[ℚ]
        (rationalCycleGroupDMStack ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ hVU.1 hVU.2.1 hVU.2.2 t ⧸
          rationalEquivalenceSubspace K ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ hVU t)) (Int.add_zero (d + (r : ℤ))))
      (FlatPullback K hVU hUV eU heUflat 0 heUdim (d + (r : ℤ))) with hflatEUdef
  have hdeg : (d + (r : ℤ)) + ((0 : ℕ) : ℤ) = (d + (r : ℤ)) := by simp
  have hcastcast : ∀ {α : ℤ → Type (u + 1)} {a b c : ℤ} (h1 : a = b) (h2 : b = c) (x : α a),
      cast (congrArg α h2) (cast (congrArg α h1) x) =
        cast (congrArg α (h1.trans h2)) x := by
    intro α a b c h1 h2 x
    subst h1
    subst h2
    rfl
  have hcastapplyZV : ∀ {a b : ℤ} (h : a = b)
      (F : (rationalCycleGroupDMStack (ZV.toStackOver ⟨bundle.total, bundle.proj.vcomp X.toBase⟩) hZV.1 hZV.2.1 hZV.2.2 (d + (r : ℤ)) ⧸
          rationalEquivalenceSubspace K (ZV.toStackOver ⟨bundle.total, bundle.proj.vcomp X.toBase⟩) hZV (d + (r : ℤ))) →ₗ[ℚ]
        (rationalCycleGroupDMStack ⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩ hVZ.1 hVZ.2.1 hVZ.2.2 a ⧸
          rationalEquivalenceSubspace K ⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩ hVZ a))
      (x : rationalCycleGroupDMStack (ZV.toStackOver ⟨bundle.total, bundle.proj.vcomp X.toBase⟩) hZV.1 hZV.2.1 hZV.2.2 (d + (r : ℤ)) ⧸
          rationalEquivalenceSubspace K (ZV.toStackOver ⟨bundle.total, bundle.proj.vcomp X.toBase⟩) hZV (d + (r : ℤ))),
      (cast (congrArg (fun t : ℤ =>
          (rationalCycleGroupDMStack (ZV.toStackOver ⟨bundle.total, bundle.proj.vcomp X.toBase⟩) hZV.1 hZV.2.1 hZV.2.2 (d + (r : ℤ)) ⧸
            rationalEquivalenceSubspace K (ZV.toStackOver ⟨bundle.total, bundle.proj.vcomp X.toBase⟩) hZV (d + (r : ℤ))) →ₗ[ℚ]
          (rationalCycleGroupDMStack ⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩ hVZ.1 hVZ.2.1 hVZ.2.2 t ⧸
            rationalEquivalenceSubspace K ⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩ hVZ t)) h) F) x =
        cast (congrArg (fun t : ℤ =>
          rationalCycleGroupDMStack ⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩ hVZ.1 hVZ.2.1 hVZ.2.2 t ⧸
            rationalEquivalenceSubspace K ⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩ hVZ t) h) (F x) := by
    intro a b h F x
    subst h
    rfl
  have hcastapplyUV : ∀ {a b : ℤ} (h : a = b)
      (F : (rationalCycleGroupDMStack (ZV.openComplement ⟨bundle.total, bundle.proj.vcomp X.toBase⟩).1 hUV.1 hUV.2.1 hUV.2.2 (d + (r : ℤ)) ⧸
          rationalEquivalenceSubspace K (ZV.openComplement ⟨bundle.total, bundle.proj.vcomp X.toBase⟩).1 hUV (d + (r : ℤ))) →ₗ[ℚ]
        (rationalCycleGroupDMStack ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ hVU.1 hVU.2.1 hVU.2.2 a ⧸
          rationalEquivalenceSubspace K ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ hVU a))
      (x : rationalCycleGroupDMStack (ZV.openComplement ⟨bundle.total, bundle.proj.vcomp X.toBase⟩).1 hUV.1 hUV.2.1 hUV.2.2 (d + (r : ℤ)) ⧸
          rationalEquivalenceSubspace K (ZV.openComplement ⟨bundle.total, bundle.proj.vcomp X.toBase⟩).1 hUV (d + (r : ℤ))),
      (cast (congrArg (fun t : ℤ =>
          (rationalCycleGroupDMStack (ZV.openComplement ⟨bundle.total, bundle.proj.vcomp X.toBase⟩).1 hUV.1 hUV.2.1 hUV.2.2 (d + (r : ℤ)) ⧸
            rationalEquivalenceSubspace K (ZV.openComplement ⟨bundle.total, bundle.proj.vcomp X.toBase⟩).1 hUV (d + (r : ℤ))) →ₗ[ℚ]
          (rationalCycleGroupDMStack ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ hVU.1 hVU.2.1 hVU.2.2 t ⧸
            rationalEquivalenceSubspace K ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ hVU t)) h) F) x =
        cast (congrArg (fun t : ℤ =>
          rationalCycleGroupDMStack ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ hVU.1 hVU.2.1 hVU.2.2 t ⧸
            rationalEquivalenceSubspace K ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ hVU t) h) (F x) := by
    intro a b h F x
    subst h
    rfl
  have hcastapplyVU : ∀ {a b : ℤ} (h : a = b)
      (F : (rationalCycleGroupDMStack ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ hV.1 hV.2.1 hV.2.2 (d + (r : ℤ)) ⧸
          rationalEquivalenceSubspace K ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ hV (d + (r : ℤ))) →ₗ[ℚ]
        (rationalCycleGroupDMStack ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ hVU.1 hVU.2.1 hVU.2.2 a ⧸
          rationalEquivalenceSubspace K ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ hVU a))
      (x : rationalCycleGroupDMStack ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ hV.1 hV.2.1 hV.2.2 (d + (r : ℤ)) ⧸
          rationalEquivalenceSubspace K ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ hV (d + (r : ℤ))),
      (cast (congrArg (fun t : ℤ =>
          (rationalCycleGroupDMStack ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ hV.1 hV.2.1 hV.2.2 (d + (r : ℤ)) ⧸
            rationalEquivalenceSubspace K ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ hV (d + (r : ℤ))) →ₗ[ℚ]
          (rationalCycleGroupDMStack ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ hVU.1 hVU.2.1 hVU.2.2 t ⧸
            rationalEquivalenceSubspace K ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ hVU t)) h) F) x =
        cast (congrArg (fun t : ℤ =>
          rationalCycleGroupDMStack ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ hVU.1 hVU.2.1 hVU.2.2 t ⧸
            rationalEquivalenceSubspace K ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ hVU t) h) (F x) := by
    intro a b h F x
    subst h
    rfl
  have hcastapplyVUV : ∀ {a b : ℤ} (h : a = b)
      (F : (rationalCycleGroupDMStack ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ hV.1 hV.2.1 hV.2.2 (d + (r : ℤ)) ⧸
          rationalEquivalenceSubspace K ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ hV (d + (r : ℤ))) →ₗ[ℚ]
        (rationalCycleGroupDMStack (ZV.openComplement ⟨bundle.total, bundle.proj.vcomp X.toBase⟩).1 hUV.1 hUV.2.1 hUV.2.2 a ⧸
          rationalEquivalenceSubspace K (ZV.openComplement ⟨bundle.total, bundle.proj.vcomp X.toBase⟩).1 hUV a))
      (x : rationalCycleGroupDMStack ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ hV.1 hV.2.1 hV.2.2 (d + (r : ℤ)) ⧸
          rationalEquivalenceSubspace K ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ hV (d + (r : ℤ))),
      (cast (congrArg (fun t : ℤ =>
          (rationalCycleGroupDMStack ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ hV.1 hV.2.1 hV.2.2 (d + (r : ℤ)) ⧸
            rationalEquivalenceSubspace K ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ hV (d + (r : ℤ))) →ₗ[ℚ]
          (rationalCycleGroupDMStack (ZV.openComplement ⟨bundle.total, bundle.proj.vcomp X.toBase⟩).1 hUV.1 hUV.2.1 hUV.2.2 t ⧸
            rationalEquivalenceSubspace K (ZV.openComplement ⟨bundle.total, bundle.proj.vcomp X.toBase⟩).1 hUV t)) h) F) x =
        cast (congrArg (fun t : ℤ =>
          rationalCycleGroupDMStack (ZV.openComplement ⟨bundle.total, bundle.proj.vcomp X.toBase⟩).1 hUV.1 hUV.2.1 hUV.2.2 t ⧸
            rationalEquivalenceSubspace K (ZV.openComplement ⟨bundle.total, bundle.proj.vcomp X.toBase⟩).1 hUV t) h) (F x) := by
    intro a b h F x
    subst h
    rfl
  have hcastapplyXU : ∀ {a b : ℤ} (h : a = b)
      (F : (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 d ⧸
          rationalEquivalenceSubspace K X hX d) →ₗ[ℚ]
        (rationalCycleGroupDMStack (Z₀.openComplement X).1 hU.1 hU.2.1 hU.2.2 a ⧸
          rationalEquivalenceSubspace K (Z₀.openComplement X).1 hU a))
      (x : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 d ⧸
          rationalEquivalenceSubspace K X hX d),
      (cast (congrArg (fun t : ℤ =>
          (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 d ⧸
            rationalEquivalenceSubspace K X hX d) →ₗ[ℚ]
          (rationalCycleGroupDMStack (Z₀.openComplement X).1 hU.1 hU.2.1 hU.2.2 t ⧸
            rationalEquivalenceSubspace K (Z₀.openComplement X).1 hU t)) h) F) x =
        cast (congrArg (fun t : ℤ =>
          rationalCycleGroupDMStack (Z₀.openComplement X).1 hU.1 hU.2.1 hU.2.2 t ⧸
            rationalEquivalenceSubspace K (Z₀.openComplement X).1 hU t) h) (F x) := by
    intro a b h F x
    subst h
    rfl
  have hcancelZ : ∀ z, pushEZ (flatEZ z) = z := by
    intro z
    obtain ⟨β, rfl⟩ :=
      (rationalEquivalenceSubspace K (ZV.toStackOver ⟨bundle.total, bundle.proj.vcomp X.toBase⟩) hZV (d + (r : ℤ))).mkQ_surjective z
    have hflat : flatEZ
        ((rationalEquivalenceSubspace K (ZV.toStackOver ⟨bundle.total, bundle.proj.vcomp X.toBase⟩) hZV (d + (r : ℤ))).mkQ β) =
        (rationalEquivalenceSubspace K ⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩ hVZ (d + (r : ℤ))).mkQ
          (cast (congrArg (rationalCycleGroupDMStack ⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩ hVZ.1 hVZ.2.1 hVZ.2.2) hdeg)
            ((flatPullbackCycleMap hVZ hZV eZ heZflat 0 heZdim
              (flat_pullback_dimension_over_field K hVZ hZV eZ heZflat 0 heZdim)
              (d + (r : ℤ))) β)) := by
      rw [hflatEZdef]
      rw [hcastapplyZV, diagramFlatPullback_mkQ]
      exact (diagramMkQ_cast hVZ hdeg _).symm
      all_goals exact hdeg
    have hpush : ∀ γ, pushEZ
        ((rationalEquivalenceSubspace K ⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩ hVZ (d + (r : ℤ))).mkQ γ) =
        (rationalEquivalenceSubspace K (ZV.toStackOver ⟨bundle.total, bundle.proj.vcomp X.toBase⟩) hZV (d + (r : ℤ))).mkQ
          ((cyclePushforward hVZ hZV eZ heZproper (d + (r : ℤ))) γ) := by
      intro γ
      show ((rationalEquivalenceSubspace K ⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩ hVZ (d + (r : ℤ))).mapQ _ _ _) _ = _
      exact LinearMap.congr_fun
        (Submodule.mapQ_mkQ _ _ _ (h := Submodule.map_le_iff_le_comap.mp hdescEZ)) γ
    rw [hflat, hpush,
      diagramCyclePushforward_cast hVZ hZV eZ heZproper hdeg
        ((flatPullbackCycleMap hVZ hZV eZ heZflat 0 heZdim
          (flat_pullback_dimension_over_field K hVZ hZV eZ heZflat 0 heZdim) (d + (r : ℤ))) β)]
    exact congrArg _ (cyclePushforward_comp_flatPullback_of_isEquivalence hVZ hZV eZ
      heZequiv heZproper heZflat heZdim (d + (r : ℤ)) β)
  have hcancelU : ∀ z, pushEU (flatEU z) = z := by
    intro z
    obtain ⟨β, rfl⟩ :=
      (rationalEquivalenceSubspace K (ZV.openComplement ⟨bundle.total, bundle.proj.vcomp X.toBase⟩).1 hUV (d + (r : ℤ))).mkQ_surjective z
    have hflat : flatEU
        ((rationalEquivalenceSubspace K (ZV.openComplement ⟨bundle.total, bundle.proj.vcomp X.toBase⟩).1 hUV (d + (r : ℤ))).mkQ β) =
        (rationalEquivalenceSubspace K ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ hVU (d + (r : ℤ))).mkQ
          (cast (congrArg (rationalCycleGroupDMStack ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ hVU.1 hVU.2.1 hVU.2.2) hdeg)
            ((flatPullbackCycleMap hVU hUV eU heUflat 0 heUdim
              (flat_pullback_dimension_over_field K hVU hUV eU heUflat 0 heUdim)
              (d + (r : ℤ))) β)) := by
      rw [hflatEUdef]
      rw [hcastapplyUV, diagramFlatPullback_mkQ]
      exact (diagramMkQ_cast hVU hdeg _).symm
      all_goals exact hdeg
    have hpush : ∀ γ, pushEU
        ((rationalEquivalenceSubspace K ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ hVU (d + (r : ℤ))).mkQ γ) =
        (rationalEquivalenceSubspace K (ZV.openComplement ⟨bundle.total, bundle.proj.vcomp X.toBase⟩).1 hUV (d + (r : ℤ))).mkQ
          ((cyclePushforward hVU hUV eU heUproper (d + (r : ℤ))) γ) := by
      intro γ
      show ((rationalEquivalenceSubspace K ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ hVU (d + (r : ℤ))).mapQ _ _ _) _ = _
      exact LinearMap.congr_fun
        (Submodule.mapQ_mkQ _ _ _ (h := Submodule.map_le_iff_le_comap.mp hdescEU)) γ
    rw [hflat, hpush,
      diagramCyclePushforward_cast hVU hUV eU heUproper hdeg
        ((flatPullbackCycleMap hVU hUV eU heUflat 0 heUdim
          (flat_pullback_dimension_over_field K hVU hUV eU heUflat 0 heUdim) (d + (r : ℤ))) β)]
    exact congrArg _ (cyclePushforward_comp_flatPullback_of_isEquivalence hVU hUV eU
      heUequiv heUproper heUflat heUdim (d + (r : ℤ)) β)
  have hpushVZfact : ∀ w, pushVZ w = pushV (pushEZ w) := by
    intro w
    have hpq : IsProperMorphismDMStacks hVZ hV
        (show (⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩ : StackOver (Spec (CommRingCat.of K))).toOver ⟶ (⟨bundle.total, bundle.proj.vcomp X.toBase⟩ : StackOver (Spec (CommRingCat.of K))).toOver from eZ ≫ ZV.inclusionOver ⟨bundle.total, bundle.proj.vcomp X.toBase⟩) :=
      dmStackProperComposition hVZ hZV hV eZ (ZV.inclusionOver ⟨bundle.total, bundle.proj.vcomp X.toBase⟩) heZproper hiV
    have hdescPQ : Submodule.map
        (cyclePushforward hVZ hV
          (show (⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩ : StackOver (Spec (CommRingCat.of K))).toOver ⟶ (⟨bundle.total, bundle.proj.vcomp X.toBase⟩ : StackOver (Spec (CommRingCat.of K))).toOver from eZ ≫ ZV.inclusionOver ⟨bundle.total, bundle.proj.vcomp X.toBase⟩) hpq (d + (r : ℤ)))
        (rationalEquivalenceSubspace K ⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩ hVZ (d + (r : ℤ))) ≤
          rationalEquivalenceSubspace K ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ hV (d + (r : ℤ)) :=
      (pushforward_descends K (d + (r : ℤ))).choose hVZ hV
        (show (⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩ : StackOver (Spec (CommRingCat.of K))).toOver ⟶ (⟨bundle.total, bundle.proj.vcomp X.toBase⟩ : StackOver (Spec (CommRingCat.of K))).toOver from eZ ≫ ZV.inclusionOver ⟨bundle.total, bundle.proj.vcomp X.toBase⟩) hpq
    have hcomp := diagramPushQuot_comp hVZ hZV hV eZ (ZV.inclusionOver ⟨bundle.total, bundle.proj.vcomp X.toBase⟩) heZproper hiV
      hpq (d + (r : ℤ)) hdescEZ hdescV hdescPQ w
    exact hcomp.symm
  have hrestrictVUfact : ∀ y, restrictVU y = flatEU (restrictV y) := by
    intro y
    obtain ⟨β, rfl⟩ :=
      (rationalEquivalenceSubspace K ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ hV (d + (r : ℤ))).mkQ_surjective y
    obtain ⟨hfg, hfgd, hcomp⟩ := flatPullbackCycleMap_comp hVU hUV hV eU (ZV.openComplement ⟨bundle.total, bundle.proj.vcomp X.toBase⟩).2
      heUflat hjV 0 0 heUdim hjVdim (d + (r : ℤ))
    have hLHS : restrictVU
        ((rationalEquivalenceSubspace K ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ hV (d + (r : ℤ))).mkQ β) =
        (rationalEquivalenceSubspace K ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ hVU (d + (r : ℤ))).mkQ
          (cast (congrArg (rationalCycleGroupDMStack ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ hVU.1 hVU.2.1 hVU.2.2) hdeg)
            ((flatPullbackCycleMap hVU hV (show (⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ : StackOver (Spec (CommRingCat.of K))).toOver ⟶ (⟨bundle.total, bundle.proj.vcomp X.toBase⟩ : StackOver (Spec (CommRingCat.of K))).toOver from eU ≫ (ZV.openComplement ⟨bundle.total, bundle.proj.vcomp X.toBase⟩).2) hgVUflat 0 hgVUpure
              (flat_pullback_dimension_over_field K hVU hV (show (⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ : StackOver (Spec (CommRingCat.of K))).toOver ⟶ (⟨bundle.total, bundle.proj.vcomp X.toBase⟩ : StackOver (Spec (CommRingCat.of K))).toOver from eU ≫ (ZV.openComplement ⟨bundle.total, bundle.proj.vcomp X.toBase⟩).2)
                hgVUflat 0 hgVUpure) (d + (r : ℤ))) β)) := by
      rw [hrestrictVUdef]
      rw [hcastapplyVU, diagramFlatPullback_mkQ]
      exact (diagramMkQ_cast hVU hdeg _).symm
      all_goals exact hdeg
    have hRHS : flatEU (restrictV
        ((rationalEquivalenceSubspace K ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ hV (d + (r : ℤ))).mkQ β)) =
        (rationalEquivalenceSubspace K ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ hVU (d + (r : ℤ))).mkQ
          (cast (congrArg (rationalCycleGroupDMStack ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ hVU.1 hVU.2.1 hVU.2.2) hdeg)
            ((flatPullbackCycleMap hVU hUV eU heUflat 0 heUdim
              (flat_pullback_dimension_over_field K hVU hUV eU heUflat 0 heUdim) (d + (r : ℤ)))
              (cast (congrArg (rationalCycleGroupDMStack (ZV.openComplement ⟨bundle.total, bundle.proj.vcomp X.toBase⟩).1
                  hUV.1 hUV.2.1 hUV.2.2) hdeg)
                ((flatPullbackCycleMap hUV hV (ZV.openComplement ⟨bundle.total, bundle.proj.vcomp X.toBase⟩).2 hjV 0 hjVdim
                  (flat_pullback_dimension_over_field K hUV hV (ZV.openComplement ⟨bundle.total, bundle.proj.vcomp X.toBase⟩).2
                    hjV 0 hjVdim) (d + (r : ℤ))) β)))) := by
      have hstep1 : restrictV
          ((rationalEquivalenceSubspace K ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ hV (d + (r : ℤ))).mkQ β) =
          (rationalEquivalenceSubspace K (ZV.openComplement ⟨bundle.total, bundle.proj.vcomp X.toBase⟩).1 hUV (d + (r : ℤ))).mkQ
            (cast (congrArg (rationalCycleGroupDMStack (ZV.openComplement ⟨bundle.total, bundle.proj.vcomp X.toBase⟩).1
                hUV.1 hUV.2.1 hUV.2.2) hdeg)
              ((flatPullbackCycleMap hUV hV (ZV.openComplement ⟨bundle.total, bundle.proj.vcomp X.toBase⟩).2 hjV 0 hjVdim
                (flat_pullback_dimension_over_field K hUV hV (ZV.openComplement ⟨bundle.total, bundle.proj.vcomp X.toBase⟩).2
                  hjV 0 hjVdim) (d + (r : ℤ))) β)) := by
        rw [hrestrictVdef]
        rw [hcastapplyVUV, diagramFlatPullback_mkQ]
        exact (diagramMkQ_cast hUV hdeg _).symm
        all_goals exact hdeg
      rw [hstep1]
      rw [hflatEUdef]
      rw [hcastapplyUV, diagramFlatPullback_mkQ]
      exact (diagramMkQ_cast hVU hdeg _).symm
      all_goals exact hdeg
    rw [hLHS, hRHS]
    have hcastflat : (flatPullbackCycleMap hVU hUV eU heUflat 0 heUdim
          (flat_pullback_dimension_over_field K hVU hUV eU heUflat 0 heUdim) (d + (r : ℤ)))
        (cast (congrArg (rationalCycleGroupDMStack (ZV.openComplement ⟨bundle.total, bundle.proj.vcomp X.toBase⟩).1
            hUV.1 hUV.2.1 hUV.2.2) hdeg)
          ((flatPullbackCycleMap hUV hV (ZV.openComplement ⟨bundle.total, bundle.proj.vcomp X.toBase⟩).2 hjV 0 hjVdim
            (flat_pullback_dimension_over_field K hUV hV (ZV.openComplement ⟨bundle.total, bundle.proj.vcomp X.toBase⟩).2
              hjV 0 hjVdim) (d + (r : ℤ))) β)) =
      cast (congrArg (rationalCycleGroupDMStack ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ hVU.1 hVU.2.1 hVU.2.2)
          (congrArg (· + ((0 : ℕ) : ℤ)) hdeg))
        ((flatPullbackCycleMap hVU hUV eU heUflat 0 heUdim
          (flat_pullback_dimension_over_field K hVU hUV eU heUflat 0 heUdim)
          ((d + (r : ℤ)) + ((0 : ℕ) : ℤ)))
          ((flatPullbackCycleMap hUV hV (ZV.openComplement ⟨bundle.total, bundle.proj.vcomp X.toBase⟩).2 hjV 0 hjVdim
            (flat_pullback_dimension_over_field K hUV hV (ZV.openComplement ⟨bundle.total, bundle.proj.vcomp X.toBase⟩).2
              hjV 0 hjVdim) (d + (r : ℤ))) β)) :=
      diagramFlatCycleMap_cast hVU hUV eU heUflat 0 heUdim _ hdeg _
    rw [hcastflat, hcastcast, ← hcomp β, hcastcast]
    · rfl
    all_goals omega
  have hexactVU : Function.Exact pushVZ restrictVU := by
    intro y
    constructor
    · intro hy
      rw [hrestrictVUfact] at hy
      have hrestrict0 : restrictV y = 0 := by
        have hc := hcancelU (restrictV y)
        rw [hy] at hc
        simpa using hc.symm
      obtain ⟨z, hz⟩ := (hexactV y).mp hrestrict0
      obtain ⟨w, hw⟩ : ∃ w, pushEZ w = z := ⟨flatEZ z, hcancelZ z⟩
      exact ⟨w, by rw [hpushVZfact, hw, hz]⟩
    · rintro ⟨w, rfl⟩
      rw [hrestrictVUfact, hpushVZfact]
      have h0 : restrictV (pushV (pushEZ w)) = 0 := (hexactV _).mpr ⟨pushEZ w, rfl⟩
      rw [h0, map_zero]
  have hclosedcomm : ∀ x, FlatPullback K hV hX ((Over.homMk bundle.proj rfl : StackOver.Hom ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ X)) hf r hr d (pushZ x) =
      pushVZ (FlatPullback K hVZ hZ ((Over.homMk bundleZ.proj rfl : StackOver.Hom ⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩ (Z₀.toStackOver X))) hfZ r hrZ d x) := by
    intro x
    obtain ⟨β, rfl⟩ := (rationalEquivalenceSubspace K (Z₀.toStackOver X) hZ d).mkQ_surjective x
    have hpushZmkQ : pushZ ((rationalEquivalenceSubspace K (Z₀.toStackOver X) hZ d).mkQ β) =
        (rationalEquivalenceSubspace K X hX d).mkQ
          ((cyclePushforward hZ hX (Z₀.inclusionOver X) hiX d) β) := by
      show ((rationalEquivalenceSubspace K (Z₀.toStackOver X) hZ d).mapQ _ _ _) _ = _
      exact LinearMap.congr_fun
        (Submodule.mapQ_mkQ _ _ _ (h := Submodule.map_le_iff_le_comap.mp hdescX)) β
    have hsqVZ2 : IsTwoCartesian (show (⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩ : StackOver (Spec (CommRingCat.of K))).toOver ⟶ (⟨bundle.total, bundle.proj.vcomp X.toBase⟩ : StackOver (Spec (CommRingCat.of K))).toOver from eZ ≫ ZV.inclusionOver ⟨bundle.total, bundle.proj.vcomp X.toBase⟩).left bundleZ.proj
        bundle.proj (Z₀.inclusionOver X).left :=
      ⟨sqVZ, _hsqVZ.1, _hsqVZ.2.1, _hsqVZ.2.2.1⟩
    have hcyc := diagramFlatCycle_comp_cyclePush_cartesian hZ hX hV hVZ
      (Z₀.inclusionOver X) hiX ((Over.homMk bundle.proj rfl : StackOver.Hom ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ X)) hf r hr (show (⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩ : StackOver (Spec (CommRingCat.of K))).toOver ⟶ (⟨bundle.total, bundle.proj.vcomp X.toBase⟩ : StackOver (Spec (CommRingCat.of K))).toOver from eZ ≫ ZV.inclusionOver ⟨bundle.total, bundle.proj.vcomp X.toBase⟩) hgVZproper
      ((Over.homMk bundleZ.proj rfl : StackOver.Hom ⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩ (Z₀.toStackOver X))) hfZ hrZ hsqVZ2 d β
    have hpushVZmkQ : ∀ γ, pushVZ
        ((rationalEquivalenceSubspace K ⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩ hVZ (d + (r : ℤ))).mkQ γ) =
        (rationalEquivalenceSubspace K ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ hV (d + (r : ℤ))).mkQ
          ((cyclePushforward hVZ hV (show (⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩ : StackOver (Spec (CommRingCat.of K))).toOver ⟶ (⟨bundle.total, bundle.proj.vcomp X.toBase⟩ : StackOver (Spec (CommRingCat.of K))).toOver from eZ ≫ ZV.inclusionOver ⟨bundle.total, bundle.proj.vcomp X.toBase⟩) hgVZproper
            (d + (r : ℤ))) γ) := by
      intro γ
      show ((rationalEquivalenceSubspace K ⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩ hVZ (d + (r : ℤ))).mapQ _ _ _) _ = _
      exact LinearMap.congr_fun
        (Submodule.mapQ_mkQ _ _ _ (h := Submodule.map_le_iff_le_comap.mp hdescVZ)) γ
    rw [hpushZmkQ, diagramFlatPullback_mkQ hV hX ((Over.homMk bundle.proj rfl : StackOver.Hom ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ X)) hf r hr d _,
      diagramFlatPullback_mkQ hVZ hZ ((Over.homMk bundleZ.proj rfl : StackOver.Hom ⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩ (Z₀.toStackOver X))) hfZ r hrZ d β, hpushVZmkQ]
    exact congrArg _ hcyc
  have hopencomm : ∀ x, FlatPullback K hVU hU ((Over.homMk bundleU.proj rfl : StackOver.Hom ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ (Z₀.openComplement X).1)) hfU r hrU d (restrictX x) =
      restrictVU (FlatPullback K hV hX ((Over.homMk bundle.proj rfl : StackOver.Hom ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ X)) hf r hr d x) := by
    intro x
    obtain ⟨α, rfl⟩ := (rationalEquivalenceSubspace K X hX d).mkQ_surjective x
    have hrestrictXmkQ : restrictX ((rationalEquivalenceSubspace K X hX d).mkQ α) =
        (rationalEquivalenceSubspace K (Z₀.openComplement X).1 hU d).mkQ
          (cast (congrArg (rationalCycleGroupDMStack (Z₀.openComplement X).1 hU.1 hU.2.1 hU.2.2) (Int.add_zero d))
            ((flatPullbackCycleMap hU hX (Z₀.openComplement X).2 hjX 0 hjXdim
              (flat_pullback_dimension_over_field K hU hX (Z₀.openComplement X).2
                hjX 0 hjXdim) d) α)) := by
      rw [hrestrictXdef]
      rw [hcastapplyXU, diagramFlatPullback_mkQ]
      exact (diagramMkQ_cast hU (Int.add_zero d) _).symm
      all_goals exact Int.add_zero d
    have hsqVU2 : IsTwoCartesian (show (⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ : StackOver (Spec (CommRingCat.of K))).toOver ⟶ (⟨bundle.total, bundle.proj.vcomp X.toBase⟩ : StackOver (Spec (CommRingCat.of K))).toOver from eU ≫ (ZV.openComplement ⟨bundle.total, bundle.proj.vcomp X.toBase⟩).2).left bundleU.proj
        bundle.proj
        (Z₀.openComplement X).2.left :=
      ⟨sqVU, _hsqVU.1, _hsqVU.2.1, _hsqVU.2.2.1⟩
    have hcyc := openImmersionFlatPullback_baseChange_cycleLevel X (Z₀.openComplement X).1 ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ hX hU hV hVU
      (Z₀.openComplement X).2 ((Over.homMk bundle.proj rfl : StackOver.Hom ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ X)) ((Over.homMk bundleU.proj rfl : StackOver.Hom ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ (Z₀.openComplement X).1)) (show (⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ : StackOver (Spec (CommRingCat.of K))).toOver ⟶ (⟨bundle.total, bundle.proj.vcomp X.toBase⟩ : StackOver (Spec (CommRingCat.of K))).toOver from eU ≫ (ZV.openComplement ⟨bundle.total, bundle.proj.vcomp X.toBase⟩).2)
      0 r hjX hjXdim hgVUflat hgVUpure hf hr hfU hrU hsqVU2 d α
    have hrestrictVUmkQ : ∀ γ, restrictVU
        ((rationalEquivalenceSubspace K ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ hV (d + (r : ℤ))).mkQ γ) =
        (rationalEquivalenceSubspace K ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ hVU (d + (r : ℤ))).mkQ
          (cast (congrArg (rationalCycleGroupDMStack ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ hVU.1 hVU.2.1 hVU.2.2) hdeg)
            ((flatPullbackCycleMap hVU hV (show (⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ : StackOver (Spec (CommRingCat.of K))).toOver ⟶ (⟨bundle.total, bundle.proj.vcomp X.toBase⟩ : StackOver (Spec (CommRingCat.of K))).toOver from eU ≫ (ZV.openComplement ⟨bundle.total, bundle.proj.vcomp X.toBase⟩).2) hgVUflat 0 hgVUpure
              (flat_pullback_dimension_over_field K hVU hV (show (⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ : StackOver (Spec (CommRingCat.of K))).toOver ⟶ (⟨bundle.total, bundle.proj.vcomp X.toBase⟩ : StackOver (Spec (CommRingCat.of K))).toOver from eU ≫ (ZV.openComplement ⟨bundle.total, bundle.proj.vcomp X.toBase⟩).2)
                hgVUflat 0 hgVUpure) (d + (r : ℤ))) γ)) := by
      intro γ
      rw [hrestrictVUdef]
      rw [hcastapplyVU, diagramFlatPullback_mkQ]
      exact (diagramMkQ_cast hVU hdeg _).symm
      all_goals exact hdeg
    rw [hrestrictXmkQ, diagramFlatPullback_mkQ hVU hU ((Over.homMk bundleU.proj rfl : StackOver.Hom ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ (Z₀.openComplement X).1)) hfU r hrU d _,
      diagramFlatPullback_mkQ hV hX ((Over.homMk bundle.proj rfl : StackOver.Hom ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ X)) hf r hr d α, hrestrictVUmkQ]
    have hcastflat : (flatPullbackCycleMap hVU hU ((Over.homMk bundleU.proj rfl : StackOver.Hom ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ (Z₀.openComplement X).1)) hfU r hrU
          (flat_pullback_dimension_over_field K hVU hU ((Over.homMk bundleU.proj rfl : StackOver.Hom ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ (Z₀.openComplement X).1)) hfU r hrU) d)
        (cast (congrArg (rationalCycleGroupDMStack (Z₀.openComplement X).1 hU.1 hU.2.1 hU.2.2) (Int.add_zero d))
          ((flatPullbackCycleMap hU hX (Z₀.openComplement X).2 hjX 0 hjXdim
            (flat_pullback_dimension_over_field K hU hX (Z₀.openComplement X).2
              hjX 0 hjXdim) d) α)) =
      cast (congrArg (rationalCycleGroupDMStack ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ hVU.1 hVU.2.1 hVU.2.2)
          (congrArg (· + (r : ℤ)) (Int.add_zero d)))
        ((flatPullbackCycleMap hVU hU ((Over.homMk bundleU.proj rfl : StackOver.Hom ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ (Z₀.openComplement X).1)) hfU r hrU
          (flat_pullback_dimension_over_field K hVU hU ((Over.homMk bundleU.proj rfl : StackOver.Hom ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ (Z₀.openComplement X).1)) hfU r hrU)
          (d + ((0 : ℕ) : ℤ)))
          ((flatPullbackCycleMap hU hX (Z₀.openComplement X).2 hjX 0 hjXdim
            (flat_pullback_dimension_over_field K hU hX (Z₀.openComplement X).2
              hjX 0 hjXdim) d) α)) :=
      diagramFlatCycleMap_cast hVU hU ((Over.homMk bundleU.proj rfl : StackOver.Hom ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ (Z₀.openComplement X).1)) hfU r hrU _ (Int.add_zero d) _
    rw [hcastflat, ← hcyc]
    exact congrArg _ (hcastcast (show (d + (r : ℤ)) + ((0 : ℕ) : ℤ) = (d + ((0 : ℕ) : ℤ)) + (r : ℤ) by omega) (congrArg (· + (r : ℤ)) (Int.add_zero d)) _)
  exact ⟨pushZ, restrictX, pushVZ, restrictVU, hsurjX, hexactVU,
    by
      intro x
      exact hclosedcomm x,
    by
      intro x
      exact hopencomm x⟩

end HodgeAtoms.Stack
