module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projector_nilpotent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projector_bridge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.boundary_projector
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partial_inverse
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_triangle_projector
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.invariant_source

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prestable_projector
public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory

namespace HodgeAtoms.Stack

/-- Compare the ambient triangle projector with a fourth-power
spectral summand on the isomorphic restricted cotangent object. -/
theorem bigJFixed_prestable_transport {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {U V S T K X Y Z : DerivedCategory C} {a : U ⟶ V} {b : V ⟶ S} {j : S ⟶ U⟦(1 : ℤ)⟧}
    (full : Triangle.mk a b j ∈ distTriang _) (r : U ⟶ K)
    (hs : S.IsGE (-1)) (ht : S.IsLE 0)
    (hr : ∀ i : ℤ, 0 ≤ i → IsIso ((homologyFunctor C i).map r))
    (u : U ⟶ U) (v : V ⟶ V) (k : K ⟶ K) (e : S ≅ T) (x : T ⟶ T)
    (ha : u ≫ a = a ≫ v) (hk : u ≫ r = r ≫ k)
    (hb : v ≫ b ≫ e.hom = b ≫ e.hom ≫ x)
    (hj : x ≫ e.inv ≫ j ≫ r⟦(1 : ℤ)⟧' = e.inv ≫ j ≫ r⟦(1 : ℤ)⟧' ≫ k⟦(1 : ℤ)⟧')
    (A : Retract X U) (B : Retract Y V) (D : Retract Z K)
    (hA : bigJFixed_spectral_retract u A) (hB : bigJFixed_spectral_retract v B)
    (hD : bigJFixed_spectral_retract k D) :
    ∃ (W : DerivedCategory C) (P : Retract W S) (Q : Retract W T),
      b ≫ P.r ≫ P.i = B.r ≫ B.i ≫ b ∧
      j ≫ A.r⟦(1 : ℤ)⟧' ≫ A.i⟦(1 : ℤ)⟧' = P.r ≫ P.i ≫ j ∧
      bigJFixed_spectral_retract ((x ≫ x) ≫ x ≫ x) Q ∧
      b ≫ e.hom ≫ Q.r ≫ Q.i = B.r ≫ B.i ≫ b ≫ e.hom ∧ IsIso (P.i ≫ e.hom ≫ Q.r) := by
  let y := e.hom ≫ x ≫ e.inv
  have hby : v ≫ b = b ≫ y := by
    simpa only [y,Category.assoc,Iso.hom_inv_id,Category.comp_id] using
      congrArg (· ≫ e.inv) hb
  have hjy : y ≫ j ≫ r⟦(1 : ℤ)⟧' = j ≫ r⟦(1 : ℤ)⟧' ≫ k⟦(1 : ℤ)⟧' := by
    simpa only [y,Category.assoc,Iso.hom_inv_id_assoc] using congrArg (e.hom ≫ ·) hj
  obtain ⟨W,P,R,h₁,h₂,h₃,h₄,h₅⟩ := bigJFixed_prestable_projector full r hs ht hr
    u v k y ha hk hby hjy A B D hA hB hD
  refine ⟨W,P,R.trans (Retract.ofIso e),h₁,h₂,?_,?_,?_⟩
  · obtain ⟨hi,ho,hu⟩ := (bigJFixed_spectral_retract_iff ..).mp h₃
    refine (bigJFixed_spectral_retract_iff ..).mpr ⟨?_,?_,?_⟩
    · simpa only [Retract.trans,Retract.ofIso,y,Category.assoc,Iso.inv_hom_id_assoc,
        Iso.inv_hom_id,Category.comp_id,zero_comp] using congrArg (· ≫ e.hom) hi
    · simpa only [Retract.trans,Retract.ofIso,y,Category.assoc,Iso.inv_hom_id_assoc,
        comp_zero] using congrArg (e.inv ≫ ·) ho
    · have hh : IsIso (e.inv ≫ (((y ≫ y) ≫ y ≫ y) + R.r ≫ R.i) ≫ e.hom) := by infer_instance
      simpa only [Retract.trans,Retract.ofIso,y,Preadditive.comp_add,Preadditive.add_comp,
        Category.assoc,Iso.inv_hom_id_assoc,Iso.inv_hom_id,Category.comp_id] using hh
  · simpa only [Retract.trans,Retract.ofIso,Category.assoc,Iso.hom_inv_id_assoc] using
      congrArg (· ≫ e.hom) h₄
  · simpa only [Retract.trans,Retract.ofIso,Category.assoc,Iso.hom_inv_id_assoc] using h₅

end HodgeAtoms.Stack
