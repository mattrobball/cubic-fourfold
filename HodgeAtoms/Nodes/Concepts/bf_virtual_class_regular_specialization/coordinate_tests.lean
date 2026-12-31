module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.section_tests

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

universe w w'

/-- Pass the pushout on étale sections to coordinate modules, allowing
a change of universe and of the presentation of the ring of scalars. -/
theorem regularSpecialization_coordinateTests {R S : Type*} [CommRing R] [CommRing S]
    {A B M N : ModuleCat.{w'} S} {δ : A ⟶ B} {d : M ⟶ N} {u : A ⟶ M} {v : B ⟶ N}
    (h : IsPushout δ u v d)
    {A' B' M' N' : Type w} [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup M'] [AddCommGroup N']
    [Module R A'] [Module R B'] [Module R M'] [Module R N']
    (k : R → S) (a : A' ≃+ A) (b : B' ≃+ B) (m : M' ≃+ M) (n : N' ≃+ N)
    (ha : ∀ r x, a (r • x) = k r • a x) (hb : ∀ r x, b (r • x) = k r • b x)
    (hm : ∀ r x, m (r • x) = k r • m x) (hn : ∀ r x, n (r • x) = k r • n x) :
    ∃ (δ' : A' →ₗ[R] B') (d' : M' →ₗ[R] N') (u' : A' →ₗ[R] M') (v' : B' →ₗ[R] N'),
      (∀ x, b (δ' x) = δ (a x)) ∧ (∀ y, n (d' y) = d (m y)) ∧
      (∀ x, m (u' x) = u (a x)) ∧ (∀ y, n (v' y) = v (b y)) ∧
      (∀ x, v' (δ' x) = d' (u' x)) ∧
      (∀ y, d' y = 0 → ∃ x, δ' x = 0 ∧ u' x = y) ∧
      (∀ z, v' z ∈ LinearMap.range d' → z ∈ LinearMap.range δ') ∧
      (∀ y, ∃ z, v' z - y ∈ LinearMap.range d') := by
  have lift {X Y : ModuleCat.{w'} S} {X' Y' : Type w} [AddCommGroup X'] [AddCommGroup Y']
      [Module R X'] [Module R Y'] (e : X' ≃+ X) (f : Y' ≃+ Y)
      (he : ∀ r x, e (r • x) = k r • e x) (hf : ∀ r x, f (r • x) = k r • f x)
      (g : X ⟶ Y) : ∃ g' : X' →ₗ[R] Y', ∀ x, f (g' x) = g (e x) := by
    refine ⟨{ toFun := fun x => f.symm (g.hom (e x))
              map_add' := fun x y => by simp
              map_smul' := fun r x => f.injective ?_ }, fun _ => f.apply_symm_apply _⟩
    simp [hf, he]
  obtain ⟨δ', hδ⟩ := lift a b ha hb δ
  obtain ⟨d', hd⟩ := lift m n hm hn d
  obtain ⟨u', hu⟩ := lift a m ha hm u
  obtain ⟨v', hv⟩ := lift b n hb hn v
  obtain ⟨comm, ker, inj, surj⟩ := regularSpecialization_sectionTests h
  refine ⟨δ', d', u', v', hδ, hd, hu, hv, ?_, ?_, ?_, ?_⟩
  · intro x
    apply n.injective
    rw [hv, hd, hδ, hu]
    exact comm _
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := ker (m y) ((hd y).symm.trans (by rw [hy, map_zero]))
    obtain ⟨z, rfl⟩ := a.surjective x
    exact ⟨z, b.injective ((hδ z).trans (hx.trans (map_zero b).symm)), m.injective ((hu z).trans hxy)⟩
  · rintro z ⟨y, hy⟩
    obtain ⟨x, hx⟩ := inj (b z) ⟨m y, (hd y).symm.trans (by rw [hy, hv])⟩
    obtain ⟨w, rfl⟩ := a.surjective x
    exact ⟨w, b.injective ((hδ w).trans hx)⟩
  · intro y
    obtain ⟨z, x, hx⟩ := surj (n y)
    obtain ⟨w, rfl⟩ := b.surjective z
    obtain ⟨s, rfl⟩ := m.surjective x
    refine ⟨w, s, n.injective ?_⟩
    rw [hd, map_sub, hv]
    exact hx

end HodgeAtoms.Stack
