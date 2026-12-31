module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.etale_stalk
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_localization
import Mathlib.Algebra.Category.Ring.Instances

public section
open AlgebraicGeometry CategoryTheory TauCeti TauCeti.NodeAlgebra
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- An étale nodal chart gives a flat formally étale local model over
the base stalk. The two coordinates are restrictions of the original
chart, and the scalar map is the one on local spectra. -/
theorem bigJFixed_node_stalk {R : Type} [CommRing R] (a : R)
    {W : Scheme.{0}} (π : W ⟶ Spec (.of R))
    (ψ : W ⟶ Spec (.of (NodeAlgebra R a))) [Etale ψ]
    (h : ψ ≫ Spec.algebraMap R (NodeAlgebra R a) = π) (w : W) :
    let I := (π w).asIdeal
    ∀ [_i : I.IsPrime],
    let L := Localization.AtPrime I
    let b := algebraMap R L a
    let C := W.presheaf.stalk w
    ∃ (_ : Algebra L C) (_ : IsLocalHom (algebraMap L C))
      (g : NodeAlgebra L b →ₐ[L] C) (f : CommRingCat.of (NodeAlgebra R a) ⟶ C),
      g.toRingHom.FormallyEtale ∧ g.toRingHom.Flat ∧
      Spec.map f = W.fromSpecStalk w ≫ ψ ∧
      (∀ i, g (coord b i) = f.hom (coord a i)) ∧
      Spec.algebraMap L C ≫ Spec.algebraMap R L = W.fromSpecStalk w ≫ π := by
  intro I inst L b C
  let e := Spec.stalkIso (.of R) (π w)
  let α : CommRingCat.of L ⟶ C := e.inv ≫ π.stalkMap w
  let β := CommRingCat.ofHom (algebraMap R L) ≫ α
  let : Algebra L C := α.hom.toAlgebra
  let : Algebra R C := β.hom.toAlgebra
  have : IsScalarTower R L C := IsScalarTower.of_algebraMap_eq' rfl
  have hl : IsLocalHom (algebraMap L C) := by
    have := isLocalHom_of_isIso e.inv
    exact RingHom.isLocalHom_comp (π.stalkMap w).hom e.inv.hom
  have hb : Spec.map β = W.fromSpecStalk w ≫ π := by
    unfold β α e
    erw [← Category.assoc,Spec.algebraMap_stalkIso_inv (R := .of R) (π w),Spec.map_comp,
      ← Scheme.SpecMap_stalkMap_fromSpecStalk π,Spec.fromSpecStalk_eq]
  obtain ⟨f,hf,he,hflat⟩ := bigJFixed_etale_stalk ψ w
  have hc : CommRingCat.ofHom (algebraMap R (NodeAlgebra R a)) ≫ f = β := by
    apply Spec.map_injective
    rw [Spec.map_comp,hf,Category.assoc,hb,← h]
  let F : NodeAlgebra R a →ₐ[R] C :=
    { f.hom with commutes' := fun u => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hc) u }
  obtain ⟨g,hg,hg',co⟩ := bigJFixed_node_localization (L := L) I.primeCompl a F he hflat
  refine ⟨inferInstance,hl,g,f,hg,hg',hf,co,?_⟩
  rw [← hb]
  exact (Spec.map_comp (CommRingCat.ofHom (algebraMap R L)) α).symm

end HodgeAtoms
