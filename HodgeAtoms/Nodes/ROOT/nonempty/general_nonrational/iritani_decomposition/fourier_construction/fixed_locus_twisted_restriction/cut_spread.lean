module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_family
public import Mathlib.AlgebraicGeometry.Noetherian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_refine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_shrink
import TauCeti.RingTheory.RingHom.Etale
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti TauCeti.NodeAlgebra
namespace HodgeAtoms

/-- The labelling on a split chart may be reversed by the node involution. -/
theorem bigJFixed_cut_swap {C S : Scheme.{0}} {π : C ⟶ S} {σ : S ⟶ C} {z : C}
    {U : Fin 2 → C.Opens} (h : bigJFixedSplitChart π σ (fun w => U (1-w)) z) :
    bigJFixedSplitChart π σ U z := by
  obtain ⟨R,B,_,_,alg,et,a,f,ha,hf,hz,eq,tr,ker⟩ := h
  let e := TauCeti.NodeAlgebra.lift (0 : R) (coord (0 : R) 1) (coord (0 : R) 0)
    (by rw [mul_comm, coord_zero_mul_coord_one])
  have inv : e.comp e = AlgHom.id R _ := by
    apply TauCeti.NodeAlgebra.hom_ext <;> simp [e]
  have bij : Function.Bijective e.toRingHom := Function.Involutive.bijective fun z =>
    DFunLike.congr_fun inv z
  let b := algebraMap (NodeAlgebra R 0) B
  let c := b.comp e.toRingHom
  have hc : c.Etale := (RingHom.etale_algebraMap.mpr et).comp (RingHom.Etale.of_bijective bij)
  have coord' (w : Fin 2) : c (coord 0 w) = b (coord 0 (1-w)) := by
    fin_cases w
    · exact congrArg b (lift_coord_zero _ _ _ _)
    · exact congrArg b (lift_coord_one _ _ _ _)
  have base : c.comp (algebraMap R (NodeAlgebra R 0)) =
      b.comp (algebraMap R (NodeAlgebra R 0)) := by
    ext x
    exact congrArg b (e.commutes x)
  let := c.toAlgebra
  refine ⟨R,B,inferInstance,inferInstance,this,RingHom.etale_algebraMap.mp hc,a,f,ha,hf,hz,?_,?_,?_⟩
  · rw [eq]
    unfold Spec.algebraMap
    rw [← Category.assoc,← Category.assoc,← Spec.map_comp,← Spec.map_comp]
    exact congrArg (fun r => Spec.map (CommRingCat.ofHom r) ≫ a) base.symm
  · intro x w
    change _ = Set.range (Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away (c (coord 0 w))))))
    rw [coord']
    have t := tr (1-w)
    rw [show 1-(1-w) = w by fin_cases w <;> rfl] at t
    exact t
  · intro x
    have h₀ : x 0 = b (coord 0 1) := coord' 0
    have h₁ : x 1 = b (coord 0 0) := coord' 1
    rw [h₀,h₁,sup_comm]
    exact ker

/-- It suffices to identify the traces after a flat test through the node.
The open neighbourhood where they agree can be made affine. -/
theorem bigJFixed_cut_spread {C S : Scheme.{0}} (π : C ⟶ S) (σ : S ⟶ C)
    [IsClosedImmersion σ] (U : Fin 2 → C.Opens) (hd : Disjoint (U 0 : Set C) (U 1))
    (hc : (U 0 : Set C) ∪ U 1 = (Set.range σ)ᶜ)
    (R B : Type) [CommRing R] [CommRing B] [IsNoetherianRing B] [Algebra (NodeAlgebra R 0) B]
    [Algebra.Etale (NodeAlgebra R 0) B] (a : Spec (.of R) ⟶ S) [Etale a]
    (f : Spec (.of B) ⟶ C) [Etale f]
    (eq : f ≫ π = Spec.algebraMap (NodeAlgebra R 0) B ≫ Spec.algebraMap R (NodeAlgebra R 0) ≫ a)
    {Y : Scheme.{0}} (k : Y ⟶ Spec (.of B)) [Flat k] (p : Y)
    (tr : ∀ w (y : Y), f (k y) ∈ U w ↔
      algebraMap (NodeAlgebra R 0) B (coord (0 : R) w) ∉ (k y).asIdeal)
    (ker : let x := fun w : Fin 2 => algebraMap (NodeAlgebra R 0) B (coord (0 : R) w)
      σ.ker.comap f = (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (Ideal.span {x 0} ⊔ Ideal.span {x 1})))).ker) :
    bigJFixedSplitChart π σ U (f (k p)) := by
  let x (w : Fin 2) := algebraMap (NodeAlgebra R 0) B (coord (0 : R) w)
  let V : Fin 2 → (Spec (.of B)).Opens := fun w => PrimeSpectrum.basicOpen (x w)
  let W : Fin 2 → (Spec (.of B)).Opens := fun w => f ⁻¹ᵁ U w
  have dis : Disjoint (V 0 : Set ↥(Spec (.of B))) (V 1) := by
    apply Set.disjoint_left.mpr
    intro z h₀ h₁
    have he : x 0 * x 1 = 0 := by unfold x; rw [← map_mul,coord_zero_mul_coord_one,map_zero,map_zero]
    exact (z.isPrime.mem_or_mem (show x 0 * x 1 ∈ z.asIdeal by rw [he]; exact z.asIdeal.zero_mem)).elim h₀ h₁
  have cov : (W 0 : Set ↥(Spec (.of B))) ∪ W 1 = (V 0 : Set ↥(Spec (.of B))) ∪ V 1 := by
    change f ⁻¹' (U 0 : Set C) ∪ f ⁻¹' (U 1 : Set C) = _
    rw [← Set.preimage_union,hc,Set.preimage_compl]
    let I := Ideal.span {x 0} ⊔ Ideal.span {x 1}
    let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
    have : IsClosedImmersion q := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
    have e : f ⁻¹' Set.range σ = Set.range q := by
      have e := congrArg (fun J => (J.support : Set ↥(Spec (.of B))))
        (show σ.ker.comap f = q.ker from ker)
      rw [Scheme.IdealSheafData.support_comap,TopologicalSpace.Closeds.coe_preimage,
        Scheme.Hom.support_ker,Scheme.Hom.support_ker,(IsClosedImmersion.isClosedEmbedding σ).isClosed_range.closure_eq,
        (IsClosedImmersion.isClosedEmbedding q).isClosed_range.closure_eq] at e
      exact e
    rw [e]
    change (Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I)))ᶜ = _
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,Ideal.mk_ker]
    ext z
    change ¬ I ≤ z.asIdeal ↔ x 0 ∉ z.asIdeal ∨ x 1 ∉ z.asIdeal
    unfold I; rw [sup_le_iff,Ideal.span_singleton_le_iff_mem,Ideal.span_singleton_le_iff_mem,not_and_or]
  obtain ⟨N,hn,he⟩ := bigJFixed_cut_shrink k W V (hd.preimage f) cov
    (fun w => Set.ext (tr w)) dis
  refine bigJFixed_cut_refine π σ U R B a f (k p) eq N (hn ⟨p,rfl⟩) ?_ ker
  intro w z hz
  have m : (z ∈ N ∧ z ∈ W w) ↔ (z ∈ N ∧ z ∈ V w) := SetLike.ext_iff.mp (he w) z
  exact ⟨fun a => (m.mp ⟨hz,a⟩).2,fun b => (m.mpr ⟨hz,b⟩).2⟩

end HodgeAtoms
