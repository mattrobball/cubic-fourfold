module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_spread
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_shrink

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti TauCeti.NodeAlgebra
namespace HodgeAtoms

/-- When two disjoint nonempty opens cover the union of two preconnected
sets they separate those sets, up to a unique choice of order. -/
theorem bigJFixed_cut_sides {Y : Type*} [TopologicalSpace Y]
    (U D : Fin 2 → Set Y) (ho : ∀ w, IsOpen (U w)) (hn : ∀ w, (U w).Nonempty)
    (hd : Disjoint (U 0) (U 1)) (hc : U 0 ∪ U 1 = D 0 ∪ D 1)
    (con : ∀ w, _root_.IsPreconnected (D w)) :
    (∀ w, U w = D w) ∨ (∀ w, U (1-w) = D w) := by
  have side (w) : D w ⊆ U 0 ∨ D w ⊆ U 1 := by
    have h : D w ⊆ U 0 ∪ U 1 := by
      rw [hc]; fin_cases w; exact Set.subset_union_left; exact Set.subset_union_right
    by_cases hit : (D w ∩ U 0).Nonempty
    · exact .inl ((con w).subset_left_of_subset_union (ho 0) (ho 1) hd h hit)
    exact .inr fun x hx => (h hx).resolve_left fun a => hit ⟨x,hx,a⟩
  have pair (i j : Fin 2) (d : Disjoint (U i) (U j)) (cov : U i ∪ U j = D 0 ∪ D 1)
      (a : D 0 ⊆ U i) : U i = D 0 ∧ U j = D 1 := by
    have b : D 1 ⊆ U j := by
      have either : D 1 ⊆ U i ∨ D 1 ⊆ U j := by
        by_cases hit : (D 1 ∩ U j).Nonempty
        · exact .inr ((con 1).subset_left_of_subset_union (ho j) (ho i) d.symm
            (by rw [Set.union_comm,cov]; exact Set.subset_union_right) hit)
        exact .inl fun x hx => ((Set.ext_iff.mp cov x).mpr (.inr hx)).resolve_right fun e => hit ⟨x,hx,e⟩
      obtain ⟨x,hx⟩ := hn j
      exact either.resolve_left fun e => Set.disjoint_left.mp d
        ((Set.union_subset a e) ((Set.ext_iff.mp cov x).mp (.inr hx))) hx
    exact ⟨Set.Subset.antisymm (fun x hx => ((Set.ext_iff.mp cov x).mp (.inl hx)).resolve_right
      fun t => Set.disjoint_left.mp d hx (b t)) a,
      Set.Subset.antisymm (fun x hx => ((Set.ext_iff.mp cov x).mp (.inr hx)).resolve_left
        fun t => Set.disjoint_left.mp d (a t) hx) b⟩
  rcases side 0 with l|r
  · obtain ⟨a,b⟩ := pair 0 1 hd hc l
    left; intro w; fin_cases w; exact a; exact b
  · obtain ⟨a,b⟩ := pair 1 0 hd.symm ((Set.union_comm _ _).trans hc) r
    right; intro w; fin_cases w; exact a; exact b

/-- The origin ideal determines the punctured complement on a node chart. -/
theorem bigJFixed_cut_complement {C S : Scheme.{0}} (σ : S ⟶ C) [IsClosedImmersion σ]
    {B : Type} [CommRing B] (f : Spec (.of B) ⟶ C) (x y : B)
    (ker : σ.ker.comap f = (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span {x} ⊔ Ideal.span {y})))).ker) (z : Spec (.of B)) :
    f z ∉ Set.range σ ↔ x ∉ z.asIdeal ∨ y ∉ z.asIdeal := by
  let I := Ideal.span {x} ⊔ Ideal.span {y}
  let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  have : IsClosedImmersion q := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have e := congrArg (fun J => (J.support : Set ↥(Spec (.of B))))
    (show σ.ker.comap f = q.ker from ker)
  rw [Scheme.IdealSheafData.support_comap,TopologicalSpace.Closeds.coe_preimage,
    Scheme.Hom.support_ker,Scheme.Hom.support_ker,(IsClosedImmersion.isClosedEmbedding σ).isClosed_range.closure_eq,
    (IsClosedImmersion.isClosedEmbedding q).isClosed_range.closure_eq] at e
  change z ∉ f ⁻¹' Set.range σ ↔ _
  rw [e]
  change z ∉ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I)) ↔ _
  rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,Ideal.mk_ker]
  change ¬ I ≤ z.asIdeal ↔ _
  unfold I
  rw [sup_le_iff,Ideal.span_singleton_le_iff_mem,Ideal.span_singleton_le_iff_mem,not_and_or]

/-- On an unordered chart through both closures, preconnectedness of the
two punctured branches on a flat test suffices to orient the chart. -/
theorem bigJFixed_cut_orient {C S : Scheme.{0}} (π : C ⟶ S) (σ : S ⟶ C)
    [IsClosedImmersion σ] (U : Fin 2 → C.Opens) [∀ w, QuasiCompact (U w).ι] (hd : Disjoint (U 0 : Set C) (U 1))
    (hc : (U 0 : Set C) ∪ U 1 = (Set.range σ)ᶜ)
    (R B : Type) [CommRing R] [CommRing B] [IsNoetherianRing B] [Algebra (NodeAlgebra R 0) B]
    [Algebra.Etale (NodeAlgebra R 0) B] (a : Spec (.of R) ⟶ S) [Etale a]
    (f : Spec (.of B) ⟶ C) [Etale f]
    (eq : f ≫ π = Spec.algebraMap (NodeAlgebra R 0) B ≫ Spec.algebraMap R (NodeAlgebra R 0) ≫ a)
    {Y : Scheme.{0}} (k : Y ⟶ Spec (.of B)) [Flat k] (p : Y)
    (hits : ∀ w, f (k p) ∈ closure (U w : Set C))
    (con : ∀ w, _root_.IsPreconnected {y : Y |
      algebraMap (NodeAlgebra R 0) B (coord (0 : R) w) ∉ (k y).asIdeal})
    (ker : let x := fun w : Fin 2 => algebraMap (NodeAlgebra R 0) B (coord (0 : R) w)
      σ.ker.comap f = (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (Ideal.span {x 0} ⊔ Ideal.span {x 1})))).ker) :
    bigJFixedSplitChart π σ U (f (k p)) := by
  let M (w : Fin 2) := (k ≫ f) ⁻¹' (U w : Set C)
  let x (w : Fin 2) := algebraMap (NodeAlgebra R 0) B (coord (0 : R) w)
  let D (w : Fin 2) := {y : Y | x w ∉ (k y).asIdeal}
  have hn (w) : (M w).Nonempty := by
    by_contra nh
    exact bigJFixed_cut_germ (k ≫ f) (U w) (fun y hy => nh ⟨y,hy⟩) p (hits w)
  have cov : M 0 ∪ M 1 = D 0 ∪ D 1 := by
    unfold M
    rw [← Set.preimage_union,hc]
    ext y
    exact bigJFixed_cut_complement σ f (x 0) (x 1) ker (k y)
  rcases bigJFixed_cut_sides M D (fun w => (U w).isOpen.preimage (k ≫ f).continuous)
      hn (hd.preimage _) cov con with l|r
  · exact bigJFixed_cut_spread π σ U hd hc R B a f eq k p (fun w => Set.ext_iff.mp (l w)) ker
  · apply bigJFixed_cut_swap
    exact bigJFixed_cut_spread π σ (fun w => U (1-w)) (by simpa only [sub_zero, sub_self] using hd.symm)
      (by simpa only [sub_zero, sub_self] using (Set.union_comm _ _).trans hc)
      R B a f eq k p (fun w => Set.ext_iff.mp (r w)) ker

end HodgeAtoms
