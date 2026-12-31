module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.singular_etale
public import TauCeti.AlgebraicGeometry.Curves.Node.SingularLocus
import Hironaka.Scheme.BlowUp.InverseImage
import Hironaka.Scheme.BlowUp.AffineBlowUp.Universal.Membership

public section
open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
namespace HodgeAtoms

/-- On a common affine étale neighbourhood of two standard node models
over the same base, both pairs of coordinates generate the same ideal. -/
theorem bigJFixed_node_overlap {R B : Type} [CommRing R] [CommRing B] (t u : R)
    (f : NodeAlgebra R t →+* B) (g : NodeAlgebra R u →+* B)
    [Etale (Spec.map (CommRingCat.ofHom f))] [Etale (Spec.map (CommRingCat.ofHom g))]
    (h : Spec.map (CommRingCat.ofHom f) ≫ Spec.algebraMap R (NodeAlgebra R t) =
      Spec.map (CommRingCat.ofHom g) ≫ Spec.algebraMap R (NodeAlgebra R u)) :
    Ideal.span {f (NodeAlgebra.coord t 0), f (NodeAlgebra.coord t 1)} =
      Ideal.span {g (NodeAlgebra.coord u 0), g (NodeAlgebra.coord u 1)} := by
  let X := Spec (.of B)
  let p := Spec.map (CommRingCat.ofHom f) ≫ Spec.algebraMap R (NodeAlgebra R t)
  let : X.Over (Spec (.of R)) := OverClass.ofHom p
  have hn : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of R)) :=
    (NodeAlgebra.atWorstNodalOfRelativeDimensionOne t).comp_of_etale _
  have := hn.syntomic
  have aux (a : R) (k : NodeAlgebra R a →+* B) [Etale (Spec.map (CommRingCat.ofHom k))]
      (hk : Spec.map (CommRingCat.ofHom k) ≫ Spec.algebraMap R (NodeAlgebra R a) = p) :
      (X.singularLocus R).ideal ⟨⊤,isAffineOpen_top _⟩ =
        (Ideal.span {k (NodeAlgebra.coord a 0),k (NodeAlgebra.coord a 1)}).map
          (Scheme.ΓSpecIso (.of B)).inv.hom := by
    have he := bigJFixed_singular_etale (R := R) (S := R) (X := X)
      (Y := Spec (.of (NodeAlgebra R a))) hn (NodeAlgebra.atWorstNodalOfRelativeDimensionOne a)
      (Spec.map (CommRingCat.ofHom k)) (𝟙 _) (by rw [Category.comp_id]; exact hk)
    have hnode : AtWorstNodalOfRelativeDimensionOne (Spec (.of (NodeAlgebra R a)) ↘ Spec (.of R)) :=
      NodeAlgebra.atWorstNodalOfRelativeDimensionOne a
    have hna := hnode.syntomic
    have ha : (Spec (.of (NodeAlgebra R a))).singularLocus R =
        Scheme.IdealSheafData.ofIdealTop ((Ideal.span {NodeAlgebra.coord a 0,NodeAlgebra.coord a 1}).map
          (Scheme.ΓSpecIso (.of (NodeAlgebra R a))).inv.hom) := by
      apply Scheme.IdealSheafData.ext_of_isAffine
      rw [ofIdealTop_ideal_top,NodeAlgebra.singularLocus_ideal_top]
    rw [he,ha,Scheme.IdealSheafData.comap_ofIdealTop_Spec_map,ofIdealTop_ideal_top,
      Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
    rfl
  have he := (aux t f rfl).symm.trans (aux u g h.symm)
  have hi : Function.Bijective (Scheme.ΓSpecIso (.of B)).inv.hom :=
    (Scheme.ΓSpecIso (.of B)).symm.commRingCatIsoToRingEquiv.bijective
  simpa only [Ideal.comap_map_of_bijective _ hi] using
    congrArg (Ideal.comap (Scheme.ΓSpecIso (.of B)).inv.hom) he
end HodgeAtoms
