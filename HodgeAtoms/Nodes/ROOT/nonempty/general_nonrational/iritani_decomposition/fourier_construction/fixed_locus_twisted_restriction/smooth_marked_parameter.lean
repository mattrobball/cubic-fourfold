module
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.gw_smoothing_ambient
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.space_pullback.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.source.squares

import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.regular_flat
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open HodgeAtoms.DmSquare
universe u
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X
open TauCeti.AlgebraicGeometry.Spaces
local notation "Ground" => Spec (CommRingCat.of ℂ)
local notation "sm(" f ";" X "," Y ")" => (id (α := St[schemeStack X] ⟶ St[schemeStack Y]) (schemeStackMap f))

local notation "fib[" f "," V "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f V)


/-- An étale change of a smooth base chart gives a smooth parameter with a Cartesian curve chart. -/
theorem bigJFixed_smooth_marked_parameter {C M : StackInGroupoids.{0}}
    {Y B X T : Scheme.{0}} {f : Y ⟶ B} {p : St[C] ⟶ St[M]}
    {l : St[schemeStack B] ⟶ St[M]} {t : St[schemeStack Y] ⟶ St[C]}
    {c : t ≫ p ≅ sm(f;Y,B) ≫ l}
    (hc : IsTwoCartesianWithCell p l t sm(f;Y,B) c)
    (hl : IsRepresentableWith (HoldsViaSome @Smooth) l)
    (b : X ⟶ B) (g : T ⟶ Y) (q : T ⟶ X) [Etale b] [Etale g] (h : g ≫ f = q ≫ b) :
    let w := sm(b;X,B) ≫ l
    IsRepresentableWith (HoldsViaSome @Smooth) w ∧
    ∃ (D : Scheme.{0}) (d : D ⟶ Y) (s : D ⟶ X) (k : T ⟶ D),
      IsPullback d s f b ∧ Etale k ∧ k ≫ d = g ∧ k ≫ s = q ∧
      ∃ (a : sm(d;D,Y) ≫ sm(f;Y,B) ≅ sm(s;D,X) ≫ sm(b;X,B))
        (χ : (sm(d;D,Y) ≫ t) ≫ p ≅ sm(s;D,X) ≫ w),
        IsTwoCartesianWithCell p w (sm(d;D,Y) ≫ t) sm(s;D,X) χ ∧
        ∀ V x, cellAt χ.hom V x = cellAt c.hom V (fib[schemeStackMap d,V].obj x) ≫
          fib[l,V].map (cellAt a.hom V x) := by
  intro w
  let D := pullback f b
  let d : D ⟶ Y := pullback.fst f b
  let s : D ⟶ X := pullback.snd f b
  have hd : IsPullback d s f b := IsPullback.of_hasPullback _ _
  let k := hd.lift g q h
  have hk : k ≫ d = g := hd.lift_fst _ _ _
  have : Etale d := inferInstanceAs (Etale (pullback.fst f b))
  have : Etale (k ≫ d) := by rw [hk]; infer_instance
  refine ⟨compositionRepresentableSmooth _ _ (isRepresentableWith_smooth_of_etale (schemeStackMap_representableEtale b)) hl,
    D,d,s,k,hd,Etale.of_comp k d,hk,hd.lift_snd _ _ _,?_⟩
  let a : sm(d;D,Y) ≫ sm(f;Y,B) ≅ sm(s;D,X) ≫ sm(b;X,B) := eqToIso
    ((schemeStackMap_comp_eq d f).symm.trans ((congrArg schemeStackMap hd.w).trans (schemeStackMap_comp_eq s b)))
  have hp : IsPullback (AlgSpace.ofScheme.map s) (AlgSpace.ofScheme.map d)
      (AlgSpace.ofScheme.map b) (AlgSpace.ofScheme.map f) := by
    apply IsPullback.of_map (ObjectProperty.ι (IsAlgebraicSpace : ObjectProperty SchemePresheaf.{0}))
    · rw [← CategoryTheory.Functor.map_comp,← CategoryTheory.Functor.map_comp,hd.w]
    · exact hd.flip.map yoneda
  have ha : IsTwoCartesianWithCell sm(f;Y,B) sm(b;X,B) sm(d;D,Y) sm(s;D,X) a :=
    traceKernel_twoCartesian_of_pullback hp _ _ (Iso.refl _) (Iso.refl _) a
  exact ⟨a,bigJFixed_test_paste hc ha⟩
end HodgeAtoms.Stack
