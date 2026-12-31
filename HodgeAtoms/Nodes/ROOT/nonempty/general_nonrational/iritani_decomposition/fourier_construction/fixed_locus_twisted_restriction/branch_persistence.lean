module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_persistence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_axis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.axis_independent

public section
open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry TauCeti.NodeAlgebra
open IsLocalRing
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- A singular point persists if two étale projections agree on a
nonconstant test from one smooth branch and differ on tests from the
other branch. No choice of order on the node coordinates is required. -/
theorem bigJFixed_branch_persistence {R K : Type} [CommRing R] [Field K] (a : R)
    {X W : Scheme.{0}} [X.Over (Spec (.of R))] [W.Over (Spec (.of R))]
    [PrestableFamily (X ↘ Spec (.of R))] [SyntomicOfRelativeDimension 1 (W ↘ Spec (.of R))]
    (g : W ⟶ X) [Etale g] [g.IsOver (Spec (.of R))]
    (ψ : W ⟶ Spec (.of (NodeAlgebra R a))) [Etale ψ]
    (h : ψ ≫ Spec.algebraMap R (NodeAlgebra R a) = (W ↘ Spec (.of R)))
    {P : Scheme.{0}} (p q : P ⟶ W) [Etale p] [Etale q]
    (over : p ≫ (W ↘ Spec (.of R)) = q ≫ (W ↘ Spec (.of R)))
    (r : P ⟶ Spec (.of K)) (s : Spec (.of K) ⟶ P) (hs : s ≫ r = 𝟙 _)
    (same : s ≫ p = s ≫ q) :
    let z := s (closedPoint K)
    let w := p z
    let π := p ≫ (W ↘ Spec (.of R))
    g w ∉ (X ↘ Spec (.of R)).smoothLocus →
    let i := Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom)
    let j := Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom K K))
    ∀ v u : Spec (.of (TrivSqZeroExt K K)) ⟶ P, i ≫ v = s → i ≫ u = s →
      v ≫ π = j ≫ s ≫ π → u ≫ π = j ≫ s ≫ π →
      v ≫ p = v ≫ q → u ≫ p ≠ u ≫ q → j ≫ i ≫ v ≠ v →
    ∀ (γ : R →+* K), Spec.map (CommRingCat.ofHom γ) = s ≫ π → γ a = 0 →
    (∀ l, coord a l ∈ (ψ w).asIdeal) →
    ∀ {A B : Scheme.{0}} (α : A ⟶ Spec (.of K)) (β : B ⟶ Spec (.of K))
      [Smooth α] [Smooth β] (k : A ⟶ X) (b : B ⟶ X),
      k ≫ (X ↘ Spec (.of R)) = α ≫ Spec.map (CommRingCat.ofHom γ) →
      b ≫ (X ↘ Spec (.of R)) = β ≫ Spec.map (CommRingCat.ofHom γ) →
    ∀ (V : Spec (.of (TrivSqZeroExt K K)) ⟶ A)
      (U U' : Spec (.of (TrivSqZeroExt K K)) ⟶ B),
      V ≫ k = v ≫ p ≫ g → U ≫ b = u ≫ p ≫ g → U' ≫ b = u ≫ q ≫ g → i ≫ U = i ≫ U' →
      ∃ (D : Scheme.{0}) (t : D ⟶ (X.singularLocus R).subscheme),
        Etale (t ≫ (X.singularLocus R).subschemeι ≫ (X ↘ Spec (.of R))) ∧
        g w ∈ Set.range (t ≫ (X.singularLocus R).subschemeι) := by
  intro z w π hw i j v u hv hu bv bu fix move non γ hγ ha origin A B α β _ _ k b hk hb V U U' vk ub ub' uu
  have hbase : ψ ≫ Spec.algebraMap R (NodeAlgebra R a) = g ≫ (X ↘ Spec (.of R)) :=
    h.trans (HomIsOver.comp_over (f := g) (S := Spec (.of R))).symm
  obtain ⟨l,dl⟩ := bigJFixed_test_axis a γ ha α k _ hk g ψ hbase (i ≫ V) (s ≫ p)
    (by rw [Category.assoc,vk,← Category.assoc,hv,Category.assoc])
  obtain ⟨m,em⟩ := bigJFixed_test_axis a γ ha β b _ hb g ψ hbase (i ≫ U) (s ≫ p)
    (by rw [Category.assoc,ub,← Category.assoc,hu,Category.assoc])
  obtain ⟨d,hd⟩ := Spec.map_surjective (v ≫ p ≫ ψ)
  obtain ⟨e,he⟩ := Spec.map_surjective (u ≫ p ≫ ψ)
  obtain ⟨e',he'⟩ := Spec.map_surjective (u ≫ q ≫ ψ)
  have dz := dl V (v ≫ p) rfl (by rw [← Category.assoc,hv]) (by rw [Category.assoc,vk])
    d.hom (by rw [Category.assoc]; exact hd)
  have ez := em U (u ≫ p) rfl (by rw [← Category.assoc,hu]) (by rw [Category.assoc,ub])
    e.hom (by rw [Category.assoc]; exact he)
  have ez' := em U' (u ≫ q) uu.symm (by rw [← Category.assoc,hu,same]) (by rw [Category.assoc,ub'])
    e'.hom (by rw [Category.assoc]; exact he')
  have scalar (y : Spec (.of (TrivSqZeroExt K K)) ⟶ P)
      (d₁ : CommRingCat.of (NodeAlgebra R a) ⟶ CommRingCat.of (TrivSqZeroExt K K))
      (hd₁ : Spec.map d₁ = y ≫ p ≫ ψ) (hy : y ≫ π = j ≫ s ≫ π) (r : R) :
      d₁.hom (algebraMap R (NodeAlgebra R a) r) = TrivSqZeroExt.inl (γ r) := by
    have eq : CommRingCat.ofHom (algebraMap R (NodeAlgebra R a)) ≫ d₁ =
        CommRingCat.ofHom γ ≫ CommRingCat.ofHom (TrivSqZeroExt.inlHom K K) := by
      apply Spec.map_injective
      rw [Spec.map_comp,Spec.map_comp,hd₁,hγ,Category.assoc,Category.assoc]
      change y ≫ p ≫ ψ ≫ Spec.algebraMap R (NodeAlgebra R a) = _
      rw [h]
      exact hy
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom eq) r
  have node (o) : (d.hom (coord a o)).fst = 0 := by
    let f := d ≫ CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom
    have hpt : Spec.map f (closedPoint K) = ψ w := by
      have eq : Spec.map f = s ≫ p ≫ ψ := by
        unfold f
        rw [Spec.map_comp,hd,← Category.assoc,hv]
      rw [eq]; rfl
    have mem := origin o
    rw [← hpt] at mem
    change (d.hom (coord a o)).fst ∈ maximalIdeal K at mem
    simpa using mem
  have lm : l ≠ 1 - l := by fin_cases l <;> decide
  obtain ⟨dn,el⟩ := bigJFixed_axis_independent a (p ≫ ψ) v u d.hom e.hom hd he γ
    (scalar _ _ hd bv) (scalar _ _ he bu) l (1-l) lm dz
    (hv.trans hu.symm) non (by
      intro c eq
      apply move
      rw [← eq, Category.assoc,Category.assoc,fix])
  have ml : m = 1 - l := by
    have ne : m ≠ l := by rintro rfl; exact el ez
    fin_cases m <;> fin_cases l <;> first | rfl | contradiction
  rw [ml] at ez ez'
  fin_cases l
  · let t := NodeAlgebra.lift a (coord a 1) (coord a 0) (by rw [mul_comm,coord_zero_mul_coord_one])
    have inv : t.comp t = AlgHom.id R _ := by
      apply NodeAlgebra.hom_ext <;> simp [t]
    let T := Spec.map (CommRingCat.ofHom t.toRingHom)
    have tt : T ≫ T = 𝟙 _ := by
      unfold T
      rw [← Spec.map_comp,← Spec.map_id]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (fun x => DFunLike.congr_fun inv x)))
    have : IsIso T := ⟨T,tt,tt⟩
    have eq : T ≫ Spec.algebraMap R (NodeAlgebra R a) = Spec.algebraMap R (NodeAlgebra R a) := by
      unfold T Spec.algebraMap
      rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext t.commutes))
    refine bigJFixed_chart_persistence a g (ψ ≫ T) (by rw [Category.assoc,eq,h]) p q over r s hs same
      hw v u hv hu bv bu fix move (d.hom.comp t.toRingHom) (e.hom.comp t.toRingHom)
      (e'.hom.comp t.toRingHom) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact (Spec.map_comp (CommRingCat.ofHom t.toRingHom) d).trans (by rw [hd,Category.assoc,Category.assoc])
    · exact (Spec.map_comp (CommRingCat.ofHom t.toRingHom) e).trans (by rw [he,Category.assoc,Category.assoc])
    · exact (Spec.map_comp (CommRingCat.ofHom t.toRingHom) e').trans (by rw [he',Category.assoc,Category.assoc])
    · intro o; fin_cases o <;> simp [t,node]
    · simpa [t] using dn
    · simpa [t] using congrArg TrivSqZeroExt.snd dz
    · simpa [t] using congrArg TrivSqZeroExt.snd ez
    · simpa [t] using congrArg TrivSqZeroExt.snd ez'
  · exact bigJFixed_chart_persistence a g ψ h p q over r s hs same hw v u hv hu bv bu fix move
      d.hom e.hom e'.hom hd he he' node dn (congrArg TrivSqZeroExt.snd dz)
      (congrArg TrivSqZeroExt.snd ez) (congrArg TrivSqZeroExt.snd ez')

end HodgeAtoms
