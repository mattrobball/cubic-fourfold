module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.descended_degree_open
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star_degree

import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.reindex_perm
import HodgeAtoms.Nodes.«def».stable_map_marking_relabeling.degree_invariant
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api
public section
open AlgebraicGeometry CategoryTheory Opposite Limits TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack

set_option backward.isDefEq.respectTransparency false
/-- The ordered quotient belongs to the stable substack in the sum
degree. With no branches the quotient simply permutes the marks. -/
theorem bigJFixed_star_object (Y : SmoothProjectiveComplexVariety) (U : Over (Spec (.of ℂ)))
    {n k : ℕ} {m : Fin (n+1) → ℕ}
    (B : ∀ i, MarkedMapObject Y.structureMap U.hom (m i))
    (d : Fin (n+1) → AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (st : ∀ i, (B i).of.obj.IsStableMap)
    (deg : ∀ i, markedMapDescendedDegreeOpen Y.structureMap (m i) U (B i) (d i) = ⊤) :
    letI := degreeStableMapProperty_isClosed Y k (∑ i, d i)
    let A := fun i => (B i).of.obj
    ∀ (u : Fin n ↪ Fin (m 0)) (v : ∀ w : Fin n, Fin (m w.succ))
    (_he : ∀ w, (A 0).ev (u w) = (A w.succ).ev (v w))
    (c : Fin k → Fin (n+1)) (a : ∀ j, Fin (m (c j)))
    (_ha : Function.Injective fun j => (⟨c j, a j⟩ : Σ i, Fin (m i)))
    (_hu : ∀ j w, (⟨c j, a j⟩ : Σ i, Fin (m i)) ≠ ⟨0, u w⟩)
    (_hv : ∀ j w, (⟨c j, a j⟩ : Σ i, Fin (m i)) ≠ ⟨w.succ, v w⟩)
    (_full : ∀ i (y : Fin (m i)), (∃ j, (⟨i,y⟩ : Σ i, Fin (m i)) = ⟨c j,a j⟩) ∨
      (∃ w, (⟨i,y⟩ : Σ i, Fin (m i)) = ⟨0,u w⟩) ∨
      ∃ w : Fin n, (⟨i,y⟩ : Σ i, Fin (m i)) = ⟨w.succ,v w⟩),
    ∃ M : (degreeStableMapProperty Y k (∑ i, d i)).fullsubcategory.obj ⟨op U⟩,
    let G := M.obj.of.obj
    ∃ (ι : ∀ i, (A i).curve.total ⟶ G.curve.total),
      (∀ i, IsClosedImmersion (ι i)) ∧ (∀ i, ι i ≫ G.map = (A i).map) ∧
      (∀ w, (A 0).curve.marking (u w) ≫ ι 0 = (A w.succ).curve.marking (v w) ≫ ι w.succ) ∧
      (∀ j, (A (c j)).curve.marking (a j) ≫ ι (c j) = G.curve.marking j) ∧
      (∀ j, G.ev j = (A (c j)).ev (a j)) ∧
      (∀ (Z : Scheme.{0}) (f : ∀ i, (A i).curve.total ⟶ Z),
        (∀ w, (A 0).curve.marking (u w) ≫ f 0 = (A w.succ).curve.marking (v w) ≫ f w.succ) →
          ∃! b : G.curve.total ⟶ Z, ∀ i, ι i ≫ b = f i) ∧
      (∀ (T : Scheme.{0}) (g : T ⟶ U.left)
        (j : ∀ i, pullback (A i).curve.toBase g ⟶ pullback G.curve.toBase g),
        (∀ i, j i ≫ pullback.fst _ _ = pullback.fst _ _ ≫ ι i) →
        (∀ i, j i ≫ pullback.snd _ _ = pullback.snd _ _) →
        ∀ (Z : Scheme.{0}) (f : ∀ i, pullback (A i).curve.toBase g ⟶ Z),
        (∀ w, ((A 0).curve.pullback g).marking (u w) ≫ f 0 =
          ((A w.succ).curve.pullback g).marking (v w) ≫ f w.succ) →
        ∃! b : pullback G.curve.toBase g ⟶ Z, ∀ i, j i ≫ b = f i) := by
  intro A u v he c a ha hu hv full
  cases n with
  | succ n =>
    as_aux_lemma =>
    obtain ⟨G,ι,hg,stable,cl,hm,hn,mark,ev,glue,bc⟩ :=
      bigJFixed_star A (fun i => (B i).of.property) u v he c a ha hu hv full
    let M : MarkedMapObject Y.structureMap U.hom k := ⟨⟨G,hg⟩⟩
    have hd := bigJFixed_star_degree Y U B u v he d deg M ι hm hn glue
    exact ⟨⟨M,degreeStableMapProperty_intro hd
      (stableMapObjectProperty_prop_iff.mpr (stable.mpr st))⟩,ι,cl,hm,hn,mark,ev,glue,bc⟩
  | zero =>
    as_aux_lemma =>
    let : Unique (Fin (0+1)) := inferInstanceAs (Unique (Fin 1))
    have ec : c = fun _ => 0 := funext fun _ => Subsingleton.elim _ _
    subst c
    have bij : Function.Bijective a := by
      refine ⟨fun x y h => ha (congrArg (fun z => (⟨0,z⟩ : Σ i, Fin (m i))) h),fun t => ?_⟩
      rcases full 0 t with ⟨j,ej⟩ | ⟨w,_⟩ | ⟨w,_⟩
      · exact ⟨j,(eq_of_heq (Sigma.mk.inj ej).2).symm⟩
      · exact Fin.elim0 w
      · exact Fin.elim0 w
    have ek : k = m 0 := Fin.equiv_iff_eq.mp ⟨Equiv.ofBijective a bij⟩
    subst k
    let τ := Equiv.ofBijective a bij
    let G := (A 0).reindex τ.toEmbedding
    let M : MarkedMapObject Y.structureMap U.hom (m 0) := ⟨⟨G,(B 0).of.property⟩⟩
    have hd : markedMapDescendedDegreeOpen Y.structureMap (m 0) U M (∑ i, d i) = ⊤ := by
      rw [Fin.sum_univ_one]
      exact markedMapDescendedDegreeOpen_reindex_perm_eq_top _ _ U (B 0) τ (d 0) (deg 0)
    let ι : ∀ i, (A i).curve.total ⟶ G.curve.total :=
      Fin.cases (𝟙 (A 0).curve.total) (fun j => Fin.elim0 j)
    refine ⟨⟨M,degreeStableMapProperty_intro hd (stableMapObjectProperty_prop_iff.mpr
      (isStableMap_reindex_perm (A 0) τ (st 0)))⟩,ι,?_,?_,fun w => Fin.elim0 w,
      fun j => Category.comp_id _,?_,?_,?_⟩
    · intro i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact inferInstanceAs (IsClosedImmersion (𝟙 (A 0).curve.total))
    · intro i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact Category.id_comp _
    · intro j
      rw [← PrestableMap.marking_comp_map,← PrestableMap.marking_comp_map]
      rfl
    · intro Z f _
      refine ⟨f 0,?_,fun b h => (Category.id_comp b).symm.trans (h 0)⟩
      intro i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact Category.id_comp _
    · intro T g j jf js Z f _
      have ej : j 0 = 𝟙 (pullback (A 0).curve.toBase g) := by
        apply pullback.hom_ext
        · exact (jf 0).trans ((Category.comp_id _).trans (Category.id_comp _).symm)
        · exact (js 0).trans (Category.id_comp _).symm
      refine ⟨f 0,?_,?_⟩
      · intro i
        obtain rfl : i = 0 := Subsingleton.elim _ _
        rw [ej,Category.id_comp]
      · intro b h
        have z := h 0
        rwa [ej,Category.id_comp] at z
end HodgeAtoms
