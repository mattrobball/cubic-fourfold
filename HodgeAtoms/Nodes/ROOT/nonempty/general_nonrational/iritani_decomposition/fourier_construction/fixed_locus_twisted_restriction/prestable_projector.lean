module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projector_nilpotent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projector_bridge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.boundary_projector
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partial_inverse
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_triangle_projector
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.invariant_source

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory

namespace HodgeAtoms.Stack

/-- The shifted prestable summand inferred from the two obstruction projectors
also has a lift for the fourth power of the actual action difference. The latter is
tested at the absolute cotangent only after composing with the obstruction arrow. -/

theorem bigJFixed_prestable_projector {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {U V S K X Y Z : DerivedCategory C} {a : U ⟶ V} {b : V ⟶ S} {j : S ⟶ U⟦(1 : ℤ)⟧}
    (full : Triangle.mk a b j ∈ distTriang _) (r : U ⟶ K)
    (hs : S.IsGE (-1)) (ht : S.IsLE 0)
    (hr : ∀ i : ℤ, 0 ≤ i → IsIso ((homologyFunctor C i).map r))
    (u : U ⟶ U) (v : V ⟶ V) (k : K ⟶ K) (x : S ⟶ S)
    (ha : u ≫ a = a ≫ v) (hk : u ≫ r = r ≫ k)
    (hb : v ≫ b = b ≫ x)
    (hj : x ≫ j ≫ r⟦(1 : ℤ)⟧' = j ≫ r⟦(1 : ℤ)⟧' ≫ k⟦(1 : ℤ)⟧')
    (A : Retract X U) (B : Retract Y V) (D : Retract Z K)
    (hA : bigJFixed_spectral_retract u A) (hB : bigJFixed_spectral_retract v B)
    (hD : bigJFixed_spectral_retract k D) :
    ∃ (W : DerivedCategory C) (P R : Retract W S),
      b ≫ P.r ≫ P.i = B.r ≫ B.i ≫ b ∧
      j ≫ A.r⟦(1 : ℤ)⟧' ≫ A.i⟦(1 : ℤ)⟧' = P.r ≫ P.i ≫ j ∧
      bigJFixed_spectral_retract ((x ≫ x) ≫ x ≫ x) R ∧
      b ≫ R.r ≫ R.i = B.r ≫ B.i ≫ b ∧ IsIso (P.i ≫ R.r) := by
  obtain ⟨ai,ar,au⟩ := (bigJFixed_spectral_retract_iff ..).mp hA
  obtain ⟨bi,br,bv⟩ := (bigJFixed_spectral_retract_iff ..).mp hB
  obtain ⟨di,dr,dk⟩ := (bigJFixed_spectral_retract_iff ..).mp hD
  have ea := bigJFixed_projector_compatibility A B u v ai ar bi br au bv a ha
  have er := bigJFixed_projector_compatibility A D u k ai ar di dr au dk r hk
  obtain ⟨W,P,pb,pj⟩ := bigJFixed_arm_triangle_projector full A B ea
  let F := shiftFunctor (DerivedCategory C) (1 : ℤ)
  let J := j ≫ F.map r
  have hn := bigJFixed_projector_nilpotent full r hs ht hr
  have test (t : S ⟶ S)
      (h : bigJFixed_boundary_squares b J (v + B.r ≫ B.i) (F.map k + F.map (D.r ≫ D.i)) t) :
      IsIso t := by
    obtain ⟨h₁,h₂⟩ := (bigJFixed_boundary_squares_iff ..).mp h
    rw [← F.map_add] at h₂
    refine bigJFixed_partial_inverse full r (u + A.r ≫ A.i) (v + B.r ≫ B.i)
      (k + D.r ≫ D.i) t ?_ ?_ h₁.symm ?_ ?_
    · rw [Preadditive.add_comp, Preadditive.comp_add, ha, Category.assoc A.r, ea]
    · rw [Preadditive.add_comp, Preadditive.comp_add, hk, Category.assoc A.r, er]
    · dsimp only [J] at h₂
      rw [Category.assoc] at h₂
      exact h₂
    · exact fun m l o => hn m m m m ⟨l,o⟩ ⟨l,o⟩ ⟨l,o⟩ ⟨l,o⟩
  have hx : bigJFixed_boundary_squares b J v (F.map k) x :=
    (bigJFixed_boundary_squares_iff ..).mpr ⟨hb.symm, by simp only [J,Category.assoc]; exact hj⟩
  have hy : bigJFixed_boundary_squares b J (B.r ≫ B.i) (F.map (D.r ≫ D.i)) (P.r ≫ P.i) := by
    refine (bigJFixed_boundary_squares_iff ..).mpr ⟨pb.trans (Category.assoc ..).symm, ?_⟩
    dsimp only [J,F]
    rw [← Category.assoc, Category.assoc P.r, ← pj, Category.assoc j, Category.assoc, Category.assoc,
      ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, er]
  obtain ⟨R,hR,hxR⟩ := bigJFixed_boundary_projector P hx hy
    (by simp) (by rw [← F.map_comp]; simp)
    (by rw [Category.assoc, bi, comp_zero]) (by rw [← Category.assoc, br, zero_comp])
    (by rw [← F.map_comp, Category.assoc, di, comp_zero, F.map_zero])
    (by rw [← F.map_comp, ← Category.assoc, dr, zero_comp, F.map_zero]) bv
    (by rw [← F.map_add]; infer_instance) test hn
  obtain ⟨rb,rj⟩ := (bigJFixed_boundary_squares_iff ..).mp hR
  have hrb := rb.trans (Category.assoc ..)
  refine ⟨W,P,R,pb,pj,hxR,hrb,
    bigJFixed_projector_bridge full P R (pb.trans hrb.symm) r ?_ hs hr⟩
  have he := ((bigJFixed_boundary_squares_iff ..).mp hy).2.trans rj.symm
  simpa only [J,F,Category.assoc] using he

end HodgeAtoms.Stack
