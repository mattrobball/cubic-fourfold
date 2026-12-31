module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_ratio
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_overlap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_coords
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_mixed

public section
open CategoryTheory AlgebraicGeometry TauCeti NodeAlgebra
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- The change of parameter on an étale node overlap is the mixed
coefficient of the coordinate change at the section. The same principal
neighbourhood works for all further tests. -/
theorem bigJFixed_node_transition {R B S : Type} [CommRing R] [CommRing B] [CommRing S]
    (t u : R) (ht : IsSMulRegular R t)
    (f : NodeAlgebra R t →+* B) (g : NodeAlgebra R u →+* B)
    [Etale (Spec.map (CommRingCat.ofHom f))] [Etale (Spec.map (CommRingCat.ofHom g))]
    (h : Spec.map (CommRingCat.ofHom f) ≫ Spec.algebraMap R (NodeAlgebra R t) =
      Spec.map (CommRingCat.ofHom g) ≫ Spec.algebraMap R (NodeAlgebra R u))
    (q : B →+* S) (hx : q (f (coord t 0)) = 0) (hy : q (f (coord t 1)) = 0)
    (p : Ideal S) (hp : p ≠ ⊤) :
    let z := f.comp (algebraMap R (NodeAlgebra R t))
    let x := f (coord t 0)
    let y := f (coord t 1)
    ∃ (a b c d : B) (s r : R),
      g (coord u 0) = a*x + b*y ∧ g (coord u 1) = c*x + d*y ∧
      q (z s) ∉ p ∧ s*u = r*t ∧
      ∀ {V : Type} [CommRing V] (v : B →+* V), v x = 0 → v y = 0 → IsUnit (v (z s)) →
        v (a*c) = 0 ∧ v (b*d) = 0 ∧ v (z r) = v (z s) * v (a*d+b*c) := by
  intro z x y
  have hflat : AlgebraicGeometry.Flat (Spec.map (CommRingCat.ofHom f)) := inferInstance
  have hf : f.Flat := (HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Flat)).mp hflat
  let := f.toAlgebra
  have : Module.Flat (NodeAlgebra R t) B := hf
  obtain ⟨h₀,h₁⟩ := bigJFixed_smoothing_coords t ht B
  have hi := bigJFixed_node_overlap t u f g h
  have H (i : Fin 2) : g (coord u i) ∈ Ideal.span {x,y} := by
    rw [show Ideal.span {x,y} = _ from hi]
    apply Ideal.subset_span
    fin_cases i <;> simp
  obtain ⟨a,b,hab⟩ := Ideal.mem_span_pair.mp (H 0)
  obtain ⟨c,d,hcd⟩ := Ideal.mem_span_pair.mp (H 1)
  have hu : z u = g (coord u 0) * g (coord u 1) := by
    unfold Spec.algebraMap at h
    rw [← Spec.map_comp,← Spec.map_comp] at h
    rw [← map_mul,coord_zero_mul_coord_one]
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective h)) u
  have hm : z u ∈ Ideal.span {x,y} := hu.symm ▸ Ideal.mul_mem_right _ _ (H 0)
  obtain ⟨s,r,hs,hr⟩ := bigJFixed_node_ratio t u f hf hm q hx hy p hp
  refine ⟨a,b,c,d,s,r,hab.symm,hcd.symm,hs,hr,?_⟩
  intro V _ v vx vy hv
  have he : (z s*a*x + z s*b*y) * (c*x + d*y) = z r * (x*y) := by
    have ht' : x*y = z t := by unfold x y; rw [← map_mul,coord_zero_mul_coord_one]; rfl
    rw [mul_assoc,mul_assoc,← mul_add,hab,hcd,mul_assoc,← hu,ht',
      ← map_mul,hr,map_mul]
  obtain ⟨ha,hb,hd⟩ := bigJFixed_smoothing_mixed x y (z s*a) (z s*b) c d (z r) h₀ h₁ he v vx vy
  rw [mul_assoc,map_mul] at ha hb
  rw [mul_assoc,mul_assoc,← mul_add,map_mul] at hd
  exact ⟨hv.mul_left_cancel (ha.trans (mul_zero _).symm),
    hv.mul_left_cancel (hb.trans (mul_zero _).symm),hd⟩
end HodgeAtoms
