module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.gw_smoothing_ambient
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.space_pullback.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.source.squares

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open HodgeAtoms.DmSquare
universe u
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X
open TauCeti.AlgebraicGeometry.Spaces
local notation "Ground" => Spec (CommRingCat.of ℂ)
local notation "sm(" f ";" X "," Y ")" => (id (α := St[schemeStack X] ⟶ St[schemeStack Y]) (schemeStackMap f))

local notation "fib[" f "," V "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f V)

/-- Normalize the pulled chart using fixed ambient cells and retain its
projection to the ambient base at every point of the test curve. -/
theorem bigJFixed_marked_cells {C M N : StackInGroupoids.{0}}
    {Y B U : Scheme.{0}} {f : Y ⟶ B} {m : U ⟶ Y}
    {p : St[C] ⟶ St[M]} {l : St[schemeStack B] ⟶ St[M]}
    {t : St[schemeStack Y] ⟶ St[C]} {n : St[schemeStack U] ⟶ St[N]} {j : St[N] ⟶ St[C]}
    (c : t ≫
        p ≅
        sm(f;Y,B) ≫
        l)
    (hc : IsTwoCartesianWithCell (F := C) (X := M)
      (F' := schemeStack Y) (X' := schemeStack B)
      p l t (schemeStackMap f) c)
    (e : n ≫
      j ≅
      sm(m;U,Y) ≫ t)
    {X D : Scheme.{0}} (a : X ⟶ U)
    (d : D ⟶ Y) (s : D ⟶ X) (δ : X ⟶ D)
    (hd : IsPullback d s f ((a ≫ m) ≫ f))
    (hδ : δ ≫ s = 𝟙 _) (he : δ ≫ d = a ≫ m) :
    let w : St[schemeStack X] ⟶ St[C] := (sm(a;X,U) ≫ n) ≫ j
    let v : St[schemeStack D] ⟶ St[C] := sm(d;D,Y) ≫ t
    let r := (a ≫ m) ≫ f
    ∃ (q : sm(δ;X,D) ≫ sm(s;D,X) ≅ 𝟙 _) (η : sm(δ;X,D) ≫ v ≅ w)
      (χ : v ≫ p ≅ sm(s;D,X) ≫ (w ≫ p)),
      IsTwoCartesianWithCell p (w ≫ p) v sm(s;D,X) χ ∧
      (∀ V x, cellAt χ.hom V (fib[schemeStackMap δ,V].obj x) ≫
        fib[w ≫ p,V].map (cellAt q.hom V x) = fib[p,V].map (cellAt η.hom V x)) ∧
      ∃ (E : sm(δ;X,D) ≫ sm(d;D,Y) ≅ sm(a;X,U) ≫ sm(m;U,Y))
        (b : sm(d;D,Y) ≫ sm(f;Y,B) ≅ sm(s;D,X) ≫ sm(r;X,B)),
      (∀ V x, cellAt η.hom V x = fib[t,V].map (cellAt E.hom V x) ≫
        cellAt e.inv V (fib[schemeStackMap a,V].obj x)) ∧
      ∃ β : sm(r;X,B) ≫ l ≅ w ≫ p, ∀ V x,
        cellAt χ.hom V x = cellAt c.hom V (fib[schemeStackMap d,V].obj x) ≫
          fib[l,V].map (cellAt b.hom V x) ≫ cellAt β.hom V (fib[schemeStackMap s,V].obj x) := by
  intro w v r
  let b : sm(d;D,Y) ≫ sm(f;Y,B) ≅ sm(s;D,X) ≫ sm(r;X,B) := eqToIso (by
    change (schemeStackMap d).vcomp (schemeStackMap f) = (schemeStackMap s).vcomp (schemeStackMap r)
    rw [← schemeStackMap_comp_eq,← schemeStackMap_comp_eq,hd.w])
  have hp : IsPullback (AlgSpace.ofScheme.map s) (AlgSpace.ofScheme.map d)
      (AlgSpace.ofScheme.map r) (AlgSpace.ofScheme.map f) := by
    apply IsPullback.of_map (ObjectProperty.ι (IsAlgebraicSpace : ObjectProperty SchemePresheaf.{0}))
    · rw [← CategoryTheory.Functor.map_comp,← CategoryTheory.Functor.map_comp,hd.w]
    · exact hd.flip.map yoneda
  have hb : IsTwoCartesianWithCell sm(f;Y,B) sm(r;X,B) sm(d;D,Y) sm(s;D,X) b :=
    traceKernel_twoCartesian_of_pullback hp _ _ (Iso.refl _) (Iso.refl _) b
  let q : sm(δ;X,D) ≫ sm(s;D,X) ≅ 𝟙 _ := eqToIso (by
    change (schemeStackMap δ).vcomp (schemeStackMap s) = _
    rw [← schemeStackMap_comp_eq,hδ,schemeStackMap_id_eq]; rfl)
  have E : sm(δ;X,D) ≫ sm(d;D,Y) = sm(a;X,U) ≫ sm(m;U,Y) := by
      change (schemeStackMap δ).vcomp (schemeStackMap d) = (schemeStackMap a).vcomp (schemeStackMap m)
      rw [← schemeStackMap_comp_eq,← schemeStackMap_comp_eq,he]
  obtain ⟨η,χ,hχ,hN,H,K⟩ := bigJFixed_marked_lift hc hb e (eqToIso E) q
  exact ⟨q,η,χ,hχ,hN,eqToIso E,b,H,K⟩
end HodgeAtoms.Stack
