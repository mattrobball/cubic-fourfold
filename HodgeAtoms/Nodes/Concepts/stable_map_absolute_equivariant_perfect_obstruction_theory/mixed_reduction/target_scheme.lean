module
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_action_square_isos
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.pullback_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.common_refinement_chart.common_smooth_ambient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.scheme_stack_map_representable_flat

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- Flat scheme base change identifies the relative cotangent complexes for any choice of the square cell. -/
theorem isIso_cotangentDescent_of_schemePullback {W A B S : Scheme.{0}}
    {a : W ⟶ A} {b : W ⟶ B} {f : A ⟶ S} {g : B ⟶ S}
    [Flat g] (sq : IsPullback a b f g)
    (hA : IsDeligneMumford (schemeStack A)) (hW : IsDeligneMumford (schemeStack W))
    (hS : IsAlgebraicStack (schemeStack S)) (hB : IsAlgebraicStack (schemeStack B))
    (c : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack W).toSchPseudofunctor) (G := (schemeStack S).toSchPseudofunctor))
      ((schemeStackMap a).vcomp (schemeStackMap f))
      ((schemeStackMap b).vcomp (schemeStackMap g)))
    (P : RelativeDmCotangentPresentation (schemeStackMap f))
    (Q : RelativeDmCotangentPresentation (schemeStackMap b)) :
    IsIso (RelativeDmCotangentDescent hA hW hS hB (schemeStackMap f) (schemeStackMap b)
      (schemeStackMap a) (schemeStackMap g) c P Q).val := by
  obtain ⟨s⟩ := nonempty_twoCartesianSquareAt_schemeStackMap sq
  exact isIso_cotangentDescent_of_cartesianSquareAt hA hW hS hB _ _ _ _
    (schemeStackMap_representableFlat g) s c (iso_eq_of_target_schemeStack _ _) P Q

local notation "s[" f "]" => schemeStackMap f
set_option quotPrecheck false in
local notation "cell[" A "," B ";" f "," g "]" =>
  @Iso _ (Pseudofunctor.StrongTrans.homCategory
    (F := (schemeStack A).toSchPseudofunctor) (G := (schemeStack B).toSchPseudofunctor)) f g

/-- For the two target projections over a trivialization and the translated
overlap, the three relative cotangent comparisons are invertible. The translated
square follows by cancellation over the associated bundle. -/
theorem markedTargetOverlap_schemeIsos
    {Y X P R U V S B : Scheme.{0}}
    {f : Y ⟶ B} {x : X ⟶ S} {u : P ⟶ U} {w : R ⟶ V}
    {q : P ⟶ Y} {p : P ⟶ X} {b : U ⟶ B} {e : U ⟶ S}
    {a a' : R ⟶ P} {g d : V ⟶ U}
    [Flat b] [Flat e] [Flat d]
    (hq : IsPullback q u f b) (hp : IsPullback p u x e)
    (ha : IsPullback a w u g)
    (hn : a' ≫ u = w ≫ d) (hc : a ≫ q = a' ≫ q) (hb : g ≫ b = d ≫ b)
    (hY : IsDeligneMumford (schemeStack Y)) (hX : IsDeligneMumford (schemeStack X))
    (hP : IsDeligneMumford (schemeStack P)) (hR : IsDeligneMumford (schemeStack R))
    (hB : IsAlgebraicStack (schemeStack B)) (hS : IsAlgebraicStack (schemeStack S))
    (hU : IsAlgebraicStack (schemeStack U)) (hV : IsAlgebraicStack (schemeStack V))
    (eq : cell[P,B;s[q].vcomp s[f],s[u].vcomp s[b]])
    (ep : cell[P,S;s[p].vcomp s[x],s[u].vcomp s[e]])
    (n : cell[R,U;s[a'].vcomp s[u],s[w].vcomp s[d]])
    (A : RelativeDmCotangentPresentation s[f]) (L : RelativeDmCotangentPresentation s[x])
    (C : RelativeDmCotangentPresentation s[u]) (Q : RelativeDmCotangentPresentation s[w]) :
    IsIso (RelativeDmCotangentDescent hY hP hB hU s[f] s[u] s[q] s[b] eq A C).val ∧
    IsIso (RelativeDmCotangentDescent hX hP hS hU s[x] s[u] s[p] s[e] ep L C).val ∧
    IsIso (RelativeDmCotangentDescent hP hR hU hV s[u] s[w] s[a'] s[d] n C Q).val := by
  have ht := ha.paste_horiz hq
  rw [hc, hb] at ht
  exact ⟨isIso_cotangentDescent_of_schemePullback hq hY hP hB hU eq A C,
    isIso_cotangentDescent_of_schemePullback hp hX hP hS hU ep L C,
    isIso_cotangentDescent_of_schemePullback (ht.of_right hn hq) hP hR hU hV n C Q⟩

end HodgeAtoms.Stack
