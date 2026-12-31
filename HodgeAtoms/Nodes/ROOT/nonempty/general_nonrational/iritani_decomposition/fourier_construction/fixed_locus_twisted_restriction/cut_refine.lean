module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_family
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import StacksFrontier.AlgebraicGeometry.Perfect.SupportClosedSubset.EquationsBaseChange
import StacksFrontier.AlgebraicGeometry.F6Rank89.IdealSheafStalk
import StacksFrontier.AlgebraicGeometry.AffineSymmetricAlgebra.BaseChange

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti TauCeti.NodeAlgebra
namespace HodgeAtoms

/-- The ideal of the coordinate origin pulls back to the ideal of the
two coordinate images, including for nonreduced charts. -/
theorem bigJFixed_cut_origin_baseChange {B L : Type} [CommRing B] [CommRing L]
    (b : B →+* L) (x y : B) :
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {x} ⊔ Ideal.span {y})))).ker.comap
      (Spec.map (CommRingCat.ofHom b)) =
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {b x} ⊔ Ideal.span {b y})))).ker := by
  rw [Stacks.AlgebraicGeometry.Scheme.ker_SpecMap,Stacks.AlgebraicGeometry.Scheme.ker_SpecMap,
    Stacks.IdealSheaf.comap_ofIdealTop,Spec.map_appTop,Ideal.map_map,← CommRingCat.hom_comp,
    Iso.inv_hom_id_assoc,CommRingCat.hom_ofHom,CommRingCat.hom_ofHom,Ideal.mk_ker,Ideal.mk_ker,
    CommRingCat.hom_comp,← Ideal.map_map,CommRingCat.hom_ofHom,Ideal.map_sup,
    Ideal.map_span,Ideal.map_span,Set.image_singleton,Set.image_singleton]

/-- A chart matching the labelled branches on an open neighbourhood
can be refined to an affine split chart with both trace identities global. -/
theorem bigJFixed_cut_refine {C S : Scheme.{0}} (π : C ⟶ S) (σ : S ⟶ C) (U : Fin 2 → C.Opens)
    (R B : Type) [CommRing R] [CommRing B] [Algebra (NodeAlgebra R 0) B]
    [Algebra.Etale (NodeAlgebra R 0) B] (a : Spec (.of R) ⟶ S) [Etale a]
    (f : Spec (.of B) ⟶ C) [Etale f] (p : Spec (.of B))
    (eq : f ≫ π = Spec.algebraMap (NodeAlgebra R 0) B ≫ Spec.algebraMap R (NodeAlgebra R 0) ≫ a)
    (W : (Spec (.of B)).Opens) (hp : p ∈ W)
    (tr : ∀ w (z : Spec (.of B)), z ∈ W → (f z ∈ U w ↔
      algebraMap (NodeAlgebra R 0) B (coord (0 : R) w) ∉ z.asIdeal))
    (ker : let x := fun w : Fin 2 => algebraMap (NodeAlgebra R 0) B (coord (0 : R) w)
      σ.ker.comap f = (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (Ideal.span {x 0} ⊔ Ideal.span {x 1})))).ker) :
    bigJFixedSplitChart π σ U (f p) := by
  obtain ⟨r,hr,le⟩ := Stacks.AffineBaseChange.exists_basicOpen_le (R := .of B) (U := W) hp
  let L := Localization.Away (r : B)
  let b := algebraMap B L
  let k := Spec.algebraMap B L
  have im : Set.range k = (PrimeSpectrum.basicOpen (r : B) : Set (PrimeSpectrum B)) :=
    PrimeSpectrum.localization_away_comap_range L r
  have hit : p ∈ Set.range k := by rw [im]; exact hr
  obtain ⟨z,hz⟩ := hit
  refine ⟨R,L,inferInstance,inferInstance,inferInstance,inferInstance,a,k ≫ f,inferInstance,
    inferInstance,⟨z,by rw [Scheme.Hom.comp_apply,hz]⟩,?_,?_,?_⟩
  · rw [Category.assoc,eq,Spec.algebraMap_comp_algebraMap_assoc]
  · intro x w
    rw [(U w).range_ι]
    change _ = Set.range (PrimeSpectrum.comap (algebraMap L (Localization.Away (x w))))
    rw [PrimeSpectrum.localization_away_comap_range _ (x w)]
    ext t
    have ht : k t ∈ W := le (by
      change k t ∈ (PrimeSpectrum.basicOpen (r : B) : Set (PrimeSpectrum B))
      rw [← im]; exact Set.mem_range_self t)
    change f (k t) ∈ U w ↔ x w ∉ t.asIdeal
    rw [tr w _ ht]
    unfold x
    rw [IsScalarTower.algebraMap_apply (NodeAlgebra R 0) B L]
    rfl
  · intro x
    rw [Scheme.IdealSheafData.comap_comp,ker]
    unfold x
    rw [IsScalarTower.algebraMap_apply (NodeAlgebra R 0) B L,
      IsScalarTower.algebraMap_apply (NodeAlgebra R 0) B L]
    exact bigJFixed_cut_origin_baseChange b _ _

end HodgeAtoms
