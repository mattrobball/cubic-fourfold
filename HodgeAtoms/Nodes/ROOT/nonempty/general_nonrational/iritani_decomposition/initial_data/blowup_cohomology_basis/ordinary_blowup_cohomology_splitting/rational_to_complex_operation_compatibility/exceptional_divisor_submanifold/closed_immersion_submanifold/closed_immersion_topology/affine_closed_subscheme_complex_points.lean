module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic

public section

open CategoryTheory AlgebraicGeometry Limits

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.closed_immersion_topology

/-- On an affine open, the complex points of the restriction of a closed subscheme are
exactly the common zero locus of any finite generating list for its ideal. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.closed_immersion_topology.affine_closed_subscheme_complex_points"]
theorem affine_closed_subscheme_complex_points
    {Y W U : Over (Spec (CommRingCat.of ℂ))}
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    (i : W ⟶ Y) [IsClosedImmersion i.left]
    (j : U ⟶ Y) [IsOpenImmersion j.left] [IsAffine U.left] :
    let V : Over (Spec (CommRingCat.of ℂ)) :=
      Over.mk (pullback.fst j.left i.left ≫ U.hom)
    let q : V ⟶ U := Over.homMk (pullback.fst j.left i.left)
    ∀ (r : ℕ) (h : Fin r → Γ(U.left, ⊤)),
      Ideal.span (Set.range h) =
          q.left.ker.ideal ⟨⊤, isAffineOpen_top U.left⟩ →
      Set.range (Point.map q) =
        {z : ComplexPoint U | ∀ k : Fin r,
          (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (z.left.appTop (h k)) = 0} := by
  classical
  intro V q r h hgen
  have hq : IsClosedImmersion q.left := by
    change IsClosedImmersion (pullback.fst j.left i.left)
    infer_instance
  ext z
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx⟩ k
    have hx' : x.left ≫ q.left = z.left := congrArg Over.Hom.left hx
    have hk : h k ∈ q.left.ker.ideal ⟨⊤, isAffineOpen_top U.left⟩ := by
      rw [← hgen]
      exact Ideal.subset_span ⟨k, rfl⟩
    have hqk : q.left.appTop (h k) = 0 := by
      apply RingHom.mem_ker.mp
      have hk' := hk
      rw [Scheme.Hom.ker_apply] at hk'
      exact hk'
    rw [← hx', Scheme.Hom.comp_appTop]
    simp [hqk]
  · intro hz
    have : IsAffine (Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))).left := by
      change IsAffine (Spec (CommRingCat.of ℂ))
      infer_instance
    let : IsAffineHom z.left := isAffineHom_of_isAffine z.left
    have htop :
        q.left.ker.ideal ⟨⊤, isAffineOpen_top U.left⟩ ≤
          z.left.ker.ideal ⟨⊤, isAffineOpen_top U.left⟩ := by
      calc
        q.left.ker.ideal ⟨⊤, isAffineOpen_top U.left⟩ = Ideal.span (Set.range h) := hgen.symm
        _ ≤ RingHom.ker z.left.appTop.hom := by
          apply Ideal.span_le.mpr
          rintro _ ⟨k, rfl⟩
          apply RingHom.mem_ker.mpr
          apply (ConcreteCategory.bijective_of_isIso
            (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).1
          simpa using hz k
        _ = z.left.ker.ideal ⟨⊤, isAffineOpen_top U.left⟩ :=
          (Scheme.Hom.ker_apply z.left ⟨⊤, isAffineOpen_top U.left⟩).symm
    have hker : q.left.ker ≤ z.left.ker := Scheme.IdealSheafData.le_of_isAffine htop
    let f : Spec (CommRingCat.of ℂ) ⟶ V.left :=
      IsClosedImmersion.lift q.left z.left hker
    have hfac : f ≫ q.left = z.left := IsClosedImmersion.lift_fac q.left z.left hker
    let x : Point ℂ V := Over.homMk f (by
      change (f ≫ q.left) ≫ U.hom = _
      rw [hfac]
      exact z.w)
    refine ⟨x, ?_⟩
    change x ≫ q = z
    ext
    exact hfac

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.closed_immersion_topology
