module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_ranges
public section
namespace HodgeAtoms

/-- The output and the ordered attaching loci determine every piece of
a family star. Only connectedness in each fibre is required. -/
theorem bigJFixed_oriented_star {X S I : Type*} [TopologicalSpace X] [Finite I]
    (π : X → S) (x : S → X) (hx : ∀ u, π (x u) = u)
    (A C : Set X) (B D : I → Set X)
    (ha : IsClosed A) (hc : IsClosed C)
    (hb : ∀ i, IsClosed (B i)) (hd : ∀ i, IsClosed (D i))
    (db : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (dd : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (cov : A ∪ (⋃ i, B i) = Set.univ) (cov' : C ∪ (⋃ i, D i) = Set.univ)
    (out : ∀ u, x u ∈ A ∩ C ∧ ∀ i, x u ∉ B i)
    (nodes : ∀ i, B i ∩ A = D i ∩ C)
    (one : ∀ i u, ((B i ∩ A) ∩ π ⁻¹' {u}).Subsingleton)
    (hit : ∀ i u, ((B i ∩ A) ∩ π ⁻¹' {u}).Nonempty)
    (ca : ∀ i u, IsPreconnected ((A ∩ π ⁻¹' {u}) \ B i))
    (cc : ∀ i u, IsPreconnected ((C ∩ π ⁻¹' {u}) \ D i))
    (cb : ∀ i u, IsPreconnected (B i ∩ π ⁻¹' {u}))
    (cd : ∀ i u, IsPreconnected (D i ∩ π ⁻¹' {u})) :
    A = C ∧ ∀ i, B i = D i := by
  have sub (L R : Set X) (P Q : I → Set X) (hR : IsClosed R)
      (hQ : ∀ i, IsClosed (Q i)) (dis : ∀ i j, i ≠ j → Disjoint (Q i) (Q j))
      (cover : R ∪ (⋃ i, Q i) = Set.univ) (mark : ∀ u, x u ∈ L ∩ R ∧ ∀ i, x u ∉ P i)
      (h : ∀ i, P i ∩ L = Q i ∩ R)
      (conn : ∀ i u, IsPreconnected ((L ∩ π ⁻¹' {u}) \ P i)) : L ⊆ R := by
    intro y hy
    by_contra hny
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp
      ((show y ∈ R ∪ (⋃ j, Q j) from cover.symm ▸ Set.mem_univ y).resolve_left hny)
    let W := ⋃ j : {j // j ≠ i}, Q j
    have hw : IsClosed W := isClosed_iUnion_of_finite fun j => hQ j
    have le : (L ∩ π ⁻¹' {π y}) \ P i ⊆ (R ∪ W) ∪ Q i := by
      intro z _
      rcases (show z ∈ R ∪ (⋃ j, Q j) from cover.symm ▸ Set.mem_univ z) with hz|hz
      · exact .inl (.inl hz)
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hz
      by_cases e : j = i
      · exact .inr (e ▸ hj)
      exact .inl (.inr (Set.mem_iUnion.mpr ⟨⟨j,e⟩,hj⟩))
    have hn : y ∉ P i := fun h' => hny ((Set.ext_iff.mp (h i) y).mp ⟨h',hy⟩).2
    obtain ⟨z,hz,hzw,hzi⟩ := isPreconnected_closed_iff.mp (conn i (π y)) _ _
      (hR.union hw) (hQ i) le
      ⟨x (π y),⟨⟨(mark _).1.1,hx _⟩,(mark _).2 i⟩,.inl (mark _).1.2⟩
      ⟨y,⟨⟨hy,rfl⟩,hn⟩,hi⟩
    rcases hzw with hzr|hzw
    · exact hz.2 ((Set.ext_iff.mp (h i) z).mpr ⟨hzi,hzr⟩).1
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hzw
    exact Set.disjoint_left.mp (dis _ _ j.property) hj hzi
  have eq : A = C := (sub A C B D hc hd dd cov' out nodes ca).antisymm
    (sub C A D B ha hb db cov (fun u => ⟨⟨(out u).1.2,(out u).1.1⟩,fun i h =>
      (out u).2 i ((Set.ext_iff.mp (nodes i) _).mpr ⟨h,(out u).1.2⟩).1⟩)
      (fun i => (nodes i).symm) cc)
  subst C
  refine ⟨rfl,fun i => Set.Subset.antisymm ?_ ?_⟩
  · intro y hy
    obtain ⟨z,⟨hz,za⟩,zu⟩ := hit i (π y)
    have ss : ((B i ∩ π ⁻¹' {π y}) ∩ A).Subsingleton :=
      fun _ h _ k => one i (π y) ⟨⟨h.1.1,h.2⟩,h.1.2⟩ ⟨⟨k.1.1,k.2⟩,k.1.2⟩
    exact bigJFixed_branch_ranges A _ D ha (cb i (π y)) ss hd dd cov' i z ⟨hz,zu⟩
      ((Set.ext_iff.mp (nodes i) z).mp ⟨hz,za⟩).1 ⟨hy,rfl⟩
  · intro y hy
    obtain ⟨z,⟨hz,za⟩,zu⟩ := hit i (π y)
    have ss : ((D i ∩ π ⁻¹' {π y}) ∩ A).Subsingleton :=
      fun p h q k => one i (π y) ⟨(Set.ext_iff.mp (nodes i) p).mpr ⟨h.1.1,h.2⟩,h.1.2⟩
        ⟨(Set.ext_iff.mp (nodes i) q).mpr ⟨k.1.1,k.2⟩,k.1.2⟩
    exact bigJFixed_branch_ranges A _ B ha (cd i (π y)) ss hb db cov i z
      ⟨((Set.ext_iff.mp (nodes i) z).mp ⟨hz,za⟩).1,zu⟩ hz ⟨hy,rfl⟩
end HodgeAtoms
