module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.has_separated_unramified_diagonal
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».stack_layer.has_separated_unramified_diagonal.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_pullback
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_unramified_base_change_of_comp
import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme.mono_comp_separated
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.unramified_relative_diagonal_of_isom
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.relative_diagonal_test_isom_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.relative_diagonal_test_isom_space_algebraic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.ordinary_scheme_base.scheme_base_iso

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- The two projections of a point of the self-product of `X` over `B` agree after a map from `X`
which factors through `B`. -/
theorem nonempty_twoFiberProduct_points_comp_iso {X B G T : SchPseudofunctor.{0}} (p : X ⟶ B)
    (b : B ⟶ G) (c : X ⟶ G) (hb : Nonempty (p ≫ b ≅ c))
    (t : T ⟶ TauCeti.Stack.twoFiberProduct p p) :
    Nonempty ((t ≫ TauCeti.Stack.twoFiberProduct.fst.{1, 0} p p) ≫ c ≅
      (t ≫ TauCeti.Stack.twoFiberProduct.snd.{1, 0} p p) ≫ c) := by
  obtain ⟨eb⟩ := hb
  exact ⟨Bicategory.whiskerLeftIso _ eb.symm ≪≫ (Bicategory.associator _ p b).symm ≪≫
    Bicategory.whiskerRightIso (Bicategory.associator t _ p ≪≫
      Bicategory.whiskerLeftIso t (twoFibreProductComm.{0, 1} p p) ≪≫
        (Bicategory.associator t _ p).symm) b ≪≫
    Bicategory.associator _ p b ≪≫ Bicategory.whiskerLeftIso _ eb⟩

/-- A map `p : X ⟶ B` of algebraic stacks over `S` has separated unramified relative diagonal as soon
as `X` is Deligne–Mumford and separated over `S`: an isomorphism space of `B` between images of two
points has a section over each isomorphism space of `X`, so the fibres of the relative diagonal are
subspaces of the isomorphism spaces of `X`. -/
theorem hasSeparatedUnramifiedDiagonal_of_base {S : Scheme.{0}} {X : StackOver S}
    (hX : IsDeligneMumford X.X) (hs : dmFiniteTypeProperStacks.IsSeparatedStack X)
    {B : StackInGroupoids.{0}} (hB : IsAlgebraicStack B) (p : StackInGroupoids.Hom X.X B)
    (b : B.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (hb : Nonempty ((p : X.X.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≫ b ≅ X.toBase)) :
    HasSeparatedUnramifiedDiagonal p := by
  refine (hasSeparatedUnramifiedDiagonal_iff p).mpr
    ⟨fun T => inferInstance, fun T => inferInstance, ?_⟩
  intro T t
  obtain ⟨eA, eB, hcompat⟩ := Classical.choose_spec
    ((twoFibreProduct_universal.{0, 1} p p X.X.toSchPseudofunctor).1 (𝟙 _) (𝟙 _) (Iso.refl _))
  simp only [Iso.refl_hom, Category.comp_id] at hcompat
  obtain ⟨R, Srep, Urep, m, s, i, -, hm, hs', hpb⟩ :=
    relativeDiagonalTest_isomPullback hX.isAlgebraicStack hB p
      (relativeStackDiagonal.{0, 1} (C := Scheme.{0}) p) eA eB hcompat T t
  let a : (schemeStack T).toSchPseudofunctor ⟶ X.X.toSchPseudofunctor :=
    t ≫ TauCeti.Stack.twoFiberProduct.fst.{1, 0} p p
  let a' : (schemeStack T).toSchPseudofunctor ⟶ X.X.toSchPseudofunctor :=
    t ≫ TauCeti.Stack.twoFiberProduct.snd.{1, 0} p p
  have hRi : i ≫ Srep.isomToBase = R.toBase := by
    rw [← hm, ← Category.assoc, hpb.w, Category.assoc, hs', Category.comp_id]
  -- The two points of `X` have the same structure map to `S`.
  obtain ⟨e⟩ := nonempty_twoFiberProduct_points_comp_iso p b X.toBase hb t
  have hstr := congrArg (fun f : (schemeStack T).toSchPseudofunctor ⟶
      (schemeStack S).toSchPseudofunctor =>
    pt (yoneda.obj S) ((f.app ⟨op T⟩).toFunctor.obj
      (show ULift.{1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))) (schemeStack_hom_eq_of_iso e)
  have hSepS : IsSeparatedHom Srep.isomToBase :=
    ((isProperHom_iff _).mp
      (((dmFiniteTypeProperStacks_isSeparated_iff X).mp hs).2 T a a' hstr Srep)).1
  have hsMono : Mono s := ⟨fun {Z} f g hfg => by
    have h2 := congrArg (· ≫ Urep.isomToBase) hfg
    simp only [Category.assoc, hs', Category.comp_id] at h2
    exact h2⟩
  have hMono : Mono i := by
    refine ⟨fun {Z} f g hfg => hpb.hom_ext hfg ?_⟩
    apply (cancel_mono s).mp
    rw [Category.assoc, Category.assoc, ← hpb.w, ← Category.assoc, ← Category.assoc, hfg]
  refine ⟨R, ?_, ?_⟩
  · change IsSeparatedHom R.toBase
    rw [← hRi]
    exact isSeparatedHom_comp_of_mono i Srep.isomToBase hSepS
  · obtain ⟨π, hfu, hlft⟩ := unramified_diagonal_of_dm X.X hX T a a' Srep
    have hS : HoldsViaSome @Unramified (m ≫ Urep.isomToBase) := by
      rw [hm]
      exact (holdsViaSome_iff_exists (P := @Unramified) (q := Srep.isomToBase)).mpr
        ⟨π, { toLocallyOfFiniteType := hlft, toFormallyUnramified := hfu }⟩
    exact holdsViaSome_unramified_baseChange_of_comp
      (relativeDiagonalTest_isomSpace_algebraic Urep) m s Urep.isomToBase i R.toBase hpb hS

end HodgeAtoms.Stack
