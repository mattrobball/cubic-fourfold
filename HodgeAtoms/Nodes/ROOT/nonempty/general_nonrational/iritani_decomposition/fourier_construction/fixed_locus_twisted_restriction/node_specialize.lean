module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.etale_test
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_baseChange

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti NodeAlgebra
namespace HodgeAtoms

/-- A pointed specialization of a common étale model maps étale to each
original pointed chart. The map respects the section and both coordinates. -/
theorem bigJFixed_node_specialize {P R B S A V : Type}
    [CommRing P] [CommRing R] [CommRing B] [CommRing S] [CommRing A] [CommRing V]
    [Algebra R B] [Algebra A V] (t : P) (φ : P →+* R) (hφ : φ t = 0)
    (x y : B) (hxy : x*y = 0) (σ : B →ₐ[R] R)
    {T : Scheme.{0}} (ψ : T ⟶ Spec (.of (NodeAlgebra P t))) (u : Spec (.of B) ⟶ T)
    (cart : IsPullback u (Spec.map (CommRingCat.ofHom
      (NodeAlgebra.lift (0 : R) x y (by rw [hxy,map_zero])).toRingHom)) ψ
      (Spec.map (CommRingCat.ofHom (mapRingHom φ hφ))))
    {L : Scheme.{0}} (b : L ⟶ Spec (.of P)) [Etale b]
    (j : Spec (.of S) ⟶ T) [Etale j] (z : Spec (.of S) ⟶ L)
    (hj : j ≫ ψ ≫ Spec.algebraMap P (NodeAlgebra P t) = z ≫ b)
    (f : NodeAlgebra P t →+* S) (hf : Spec.map (CommRingCat.ofHom f) = j ≫ ψ)
    (r : Spec (.of A) ⟶ L) (g : Spec (.of A) ⟶ Spec (.of R)) [Etale g]
    (hg : g ≫ Spec.map (CommRingCat.ofHom φ) = r ≫ b)
    (l : S →+* V) (τ : V →ₐ[A] A)
    (hl : IsPullback (Spec.map (CommRingCat.ofHom l)) (Spec.algebraMap A V) z r)
    (hτ : Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ Spec.algebraMap A V = 𝟙 _)
    (hσ : Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ Spec.map (CommRingCat.ofHom l) ≫ j =
      g ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ u) :
    ∃ m : B →+* V, let h := Spec.map (CommRingCat.ofHom m)
      Etale h ∧ h ≫ u = Spec.map (CommRingCat.ofHom l) ≫ j ∧
      h ≫ Spec.algebraMap R B = Spec.algebraMap A V ≫ g ∧
      Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ h = g ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) ∧
      m x = l (f (coord t 0)) ∧ m y = l (f (coord t 1)) := by
  have hp := cart.paste_vert (bigJFixed_smoothing_baseChange φ hφ).flip
  have he : Spec.map (CommRingCat.ofHom (NodeAlgebra.lift (0 : R) x y
      (by rw [hxy,map_zero])).toRingHom) ≫ Spec.algebraMap R (NodeAlgebra R 0) = Spec.algebraMap R B := by
    unfold Spec.algebraMap
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    ext a
    exact (NodeAlgebra.lift (0 : R) x y (by rw [hxy,map_zero])).commutes a
  rw [he] at hp
  have hd := (IsPullback.of_hasPullback (Spec.algebraMap R B) g).paste_horiz hp
  rw [hg] at hd
  obtain ⟨k,hk,hu,hs⟩ := bigJFixed_etale_test _ b j z hj r _ _ hd _ _ hl
  let m₀ := k ≫ pullback.fst (Spec.algebraMap R B) g
  have h₁ : m₀ ≫ u = Spec.map (CommRingCat.ofHom l) ≫ j := by unfold m₀; rw [Category.assoc]; exact hu
  have h₂ : m₀ ≫ Spec.algebraMap R B = Spec.algebraMap A V ≫ g := by
    unfold m₀
    rw [Category.assoc,pullback.condition,← Category.assoc,hs]
  obtain ⟨m,hm⟩ := Spec.map_surjective m₀
  have h₃ : Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ Spec.algebraMap R B = 𝟙 _ := by
    unfold Spec.algebraMap
    rw [← Spec.map_comp,← Spec.map_id]
    apply congrArg Spec.map
    ext a
    exact σ.commutes a
  refine ⟨m.hom,?_⟩
  dsimp only
  change Etale (Spec.map m) ∧ _
  have H (i : Fin 2) : m.hom (NodeAlgebra.lift (0 : R) x y (by rw [hxy,map_zero]) (coord 0 i)) =
      l (f (coord t i)) := by
    have eq := congrArg (fun a => Spec.map m ≫ a) cart.w
    simp only [← Category.assoc,hm,h₁] at eq
    rw [Category.assoc,← hf,← hm,← Spec.map_comp,← Spec.map_comp,← Spec.map_comp] at eq
    have hh := ConcreteCategory.congr_hom (Spec.map_injective eq.symm) (coord t i)
    change m.hom ((NodeAlgebra.lift (0 : R) x y (by rw [hxy,map_zero]))
      (mapRingHom φ hφ (coord t i))) = _ at hh
    rw [mapRingHom_coord] at hh
    exact hh
  refine ⟨by rw [hm]; unfold m₀; infer_instance,hm ▸ h₁,hm ▸ h₂,?_,?_,?_⟩
  · apply hp.hom_ext
    · change (_ ≫ Spec.map m) ≫ u = _
      rw [hm,Category.assoc,h₁,hσ,Category.assoc]
    · change (_ ≫ Spec.map m) ≫ Spec.algebraMap R B = _
      rw [hm,Category.assoc,h₂,← Category.assoc,hτ,Category.id_comp,Category.assoc,h₃,Category.comp_id]
  · simpa using H 0
  · simpa using H 1
end HodgeAtoms
