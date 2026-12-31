module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import TauCeti.AlgebraicGeometry.Curves.Genus.Zero
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.basis_proj_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.irreducibleSpace_of_smooth_connectedSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.irreducibleSpace_of_smooth_connectedSpace.isDomain_stalk_of_smooth

attribute [local instance] MvPolynomial.gradedAlgebra

@[expose] public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.smooth_proper_genus_zero_curve_is_projective_line"]
theorem smooth_proper_genus_zero_curve_is_projective_line
    (K : Type) [Field K] [Algebra ℂ K] [IsAlgClosed K]
    (C : Scheme) (s : C ⟶ Spec (.of K))
    [IsProper s] [Smooth s] [ConnectedSpace C]
    (hDim : topologicalKrullDim C = 1)
    (hH1 : Subsingleton
      (Cohomology (SheafOfModules.unit C.ringCatSheaf) 1)) :
    ∃ e : C ≅ Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K),
      e.hom ≫ Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 2) K) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap K (MvPolynomial.homogeneousSubmodule (Fin 2) K 0))) = s := by
  let : C.Over (Spec (.of K)) := ⟨s⟩
  have : IsProper (C ↘ Spec (.of K)) := ‹IsProper s›
  have : Smooth (C ↘ Spec (.of K)) := ‹Smooth s›
  have : IrreducibleSpace C := irreducibleSpace_of_smooth_connectedSpace s
  have : ∀ x : C, IsDomain (C.presheaf.stalk x) := fun x => isDomain_stalk_of_smooth s x
  have : AlgebraicGeometry.IsReduced C := isReduced_of_isReduced_stalk C
  have : AlgebraicGeometry.IsIntegral C := isIntegral_of_irreducibleSpace_of_isReduced C
  have : SmoothOfRelativeDimension 1 (C ↘ Spec (.of K)) :=
    TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_of_topologicalKrullDim_eq _
      (by simpa using hDim)
  have := Scheme.IsCurveOver.of_smooth K C
  have := TauCeti.AlgebraicGeometry.isDiscreteValuationRing_stalk_of_smooth (X := C) K
  have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace s
  obtain ⟨x, -, hx⟩ := IsClosed.exists_closed_singleton (S := (Set.univ : Set C))
    isClosed_univ Set.univ_nonempty
  let p := (pointEquivClosedPoint s).symm ⟨x, hx⟩
  have hH1' : Subsingleton
      (Cohomology (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial C).obj 1) :=
    @Equiv.subsingleton _ _ ((cohomologyFunctor C 1).mapIso
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivialObjIsoUnit C)).addCommGroupIsoToAddEquiv.toEquiv
      hH1
  obtain ⟨e, he⟩ := C.exists_iso_projectiveLine_of_genus_eq_zero_of_section
    (k := K) Module.finrank_zero_of_subsingleton p.2
  let b := basisProjComparison K (Fin 2 → K) (Fin 2) (Pi.basisFun K (Fin 2))
  refine ⟨e ≪≫ b.symm, ?_⟩
  have hb : b.hom ≫ (TauCeti.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K)) =
      Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 2) K) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap K (MvPolynomial.homogeneousSubmodule (Fin 2) K 0))) := by
    change (basisProjComparison K (Fin 2 → K) (Fin 2) (Pi.basisFun K (Fin 2))).hom ≫
      TauCeti.SymmetricAlgebra.projToSpec K (Fin 2 → K) = _
    let E := SymmetricAlgebra.equivMvPolynomial (Pi.basisFun K (Fin 2))
    let f : TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K) →+*ᵍ
        MvPolynomial.homogeneousSubmodule (Fin 2) K :=
      ⟨E.toRingEquiv.toRingHom, fun h =>
        (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff K (Fin 2 → K)
          (Pi.basisFun K (Fin 2)) _ _).2 h⟩
    have hsurj : Function.Surjective f := E.surjective
    have hmap : (basisProjComparison K (Fin 2 → K) (Fin 2) (Pi.basisFun K (Fin 2))).hom =
        Proj.map f (HomogeneousIdeal.irrelevant_le_map_of_surjective f hsurj) :=
      Proj.mapIso_hom f _ _ _
    rw [hmap, TauCeti.SymmetricAlgebra.projToSpec_def, AlgebraicGeometry.Proj.map_toSpecZero_assoc,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    refine congrArg (fun φ => Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom φ))
      (RingHom.ext fun r => Subtype.ext ?_)
    exact E.commutes r
  have hcomp := he.comp_over
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, ← hb, Iso.inv_hom_id_assoc]
  exact hcomp

end HodgeAtoms
