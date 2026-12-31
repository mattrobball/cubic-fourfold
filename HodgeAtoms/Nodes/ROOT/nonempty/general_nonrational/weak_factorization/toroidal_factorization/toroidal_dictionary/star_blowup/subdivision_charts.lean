module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.AffineAlgebra
public import Hironaka.Scheme.BlowUp.AffineBlowUp.Universal.Admissible
public import Hironaka.Scheme.BlowUp.UniversalProperty
public import TauCeti.Geometry.Toric.Algebraic.Fan.Subdivision
public import TauCeti.Geometry.Toric.Algebraic.Fan.Scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.projective_realization.blowup_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.chart_preimage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.toric_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_source_chart.fan_scheme
import Mathlib.AlgebraicGeometry.Noetherian
import TauCeti.Geometry.Toric.Algebraic.Fan.Over

/-!
# Subdivisions whose charts are affine blow-up algebras

The toric morphism of a subdivision of a fan is the blow-up of an ideal sheaf if the charts of the
subdivision are the affine blow-up algebras of the ideal on the charts of the fan.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.Toric

namespace HodgeAtoms

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- On the chart of a cone `C` contained in the cone `σ` the toric morphism of a subdivision is given
by every ring homomorphism which sends the monomials of `σ` to the same monomials of `C`. -/
private theorem affineToricChartι_comp_toFanHom {Φ' Φ : TauCeti.Toric.Fan i}
    (h : Φ'.IsSubdivision Φ) (C : Φ'.cones) (σ : Φ.cones) (hle : C.1 ≤ σ.1)
    (φ : affineCoordinateRing Φ.lattice σ.1 →+* affineCoordinateRing Φ'.lattice C.1)
    (hφ : ∀ (m : dualSemigroup Φ.lattice σ.1) (z : ℂ),
      φ (MonoidAlgebra.single (Multiplicative.ofAdd m) z) = MonoidAlgebra.single
        (Multiplicative.ofAdd (⟨m, dualSemigroup_anti Φ.lattice hle m.2⟩ :
          dualSemigroup Φ'.lattice C.1)) z) :
    Φ'.affineToricChartι C ≫ h.toFanHom.algebraicMap =
      Spec.map (CommRingCat.ofHom φ) ≫ Φ.affineToricChartι σ := by
  have hmaps : Set.MapsTo h.toFanHom.realMap (C.1 : Set V) (σ.1 : Set V) := by
    rw [Fan.IsSubdivision.toFanHom_realMap]
    exact fun x hx => hle hx
  have h1 (m : dualSemigroup Φ.lattice σ.1) (z : ℂ) :
      affineCoordinateRingMap Φ'.lattice Φ.lattice h.toFanHom.latticeMap h.toFanHom.realMap
        h.toFanHom.map_lattice hmaps (MonoidAlgebra.single (Multiplicative.ofAdd m) z) =
          φ (MonoidAlgebra.single (Multiplicative.ofAdd m) z) := by
    refine (affineCoordinateRingMap_single _ _ _ _ _ hmaps m z).trans (Eq.trans ?_ (hφ m z).symm)
    refine congrArg (fun k => MonoidAlgebra.single (Multiplicative.ofAdd k) z) (Subtype.ext ?_)
    refine (coe_dualSemigroupMap _ _ _ _ _ hmaps m).trans (AddMonoidHom.ext fun x => ?_)
    exact congrArg (fun k : N →+ N => (m : N →+ ℤ) (k x)) h.toFanHom_latticeMap
  have h2 : (affineCoordinateRingMap Φ'.lattice Φ.lattice h.toFanHom.latticeMap h.toFanHom.realMap
      h.toFanHom.map_lattice hmaps).toRingHom = φ :=
    MonoidAlgebra.ringHom_ext (fun z => h1 0 z) fun m => h1 m.toAdd 1
  refine (h.toFanHom.affineToricChartι_comp_algebraicMap_of_mapsTo C σ hmaps).trans
    (congrArg (· ≫ Φ.affineToricChartι σ) ?_)
  exact (affineToricSchemeMap_def _ _ _ _ _ hmaps).trans
    (congrArg (fun k => Spec.map (CommRingCat.ofHom k)) h2)

/-- Let `Φ'` be a subdivision of the fan `Φ` and `I` an ideal sheaf on the toric scheme of `Φ`.
Suppose that every cone of `Φ'` lies in a cone `C` of `Φ'` contained in a cone `σ` of `Φ` such that
`I` is given on the chart of `σ` by an ideal `J` and the coordinate ring of `C` is an affine blow-up
algebra of `J`, compatibly with the monomials. Then the toric morphism of the subdivision is the
blow-up along `I`. -/
theorem isBlowUp_toFanHom_of_charts {Φ' Φ : TauCeti.Toric.Fan i} (h : Φ'.IsSubdivision Φ)
    (hne : Nonempty Φ'.cones) (I : Φ.algebraicRealization.IdealSheafData)
    (hI : ∀ C₀ : Φ'.cones, ∃ (C : Φ'.cones) (_ : C₀.1 ≤ C.1) (σ : Φ.cones) (hle : C.1 ≤ σ.1)
      (J : Ideal (affineCoordinateRing Φ.lattice σ.1)) (a : J)
      (e : affineBlowUpAlgebra J (a : affineCoordinateRing Φ.lattice σ.1) ≃+*
        affineCoordinateRing Φ'.lattice C.1),
      I.comap (Φ.affineToricChartι σ) = specIdealSheaf J ∧
        ∀ (m : dualSemigroup Φ.lattice σ.1) (z : ℂ),
          e (algebraMap (affineCoordinateRing Φ.lattice σ.1) _
            (MonoidAlgebra.single (Multiplicative.ofAdd m) z)) = MonoidAlgebra.single
              (Multiplicative.ofAdd (⟨m, dualSemigroup_anti Φ.lattice hle m.2⟩ :
                dualSemigroup Φ'.lattice C.1)) z) :
    IsBlowUp I h.toFanHom.algebraicMap := by
  have hint := isIntegral_algebraicRealization Φ' hne
  have hne' : Nonempty Φ.cones :=
    let ⟨C⟩ := hne
    let ⟨σ, hσ, _⟩ := h.exists_cone_le C.2
    ⟨⟨σ, hσ⟩⟩
  have hint' := isIntegral_algebraicRealization Φ hne'
  have := locallyOfFiniteType_algebraicRealizationStructureMap Φ
  have : IsLocallyNoetherian Φ.algebraicRealization :=
    LocallyOfFiniteType.isLocallyNoetherian Φ.algebraicRealizationStructureMap
  have := isProper_toFanHom_algebraicMap h
  choose C hC σ hle J a e hJ he using hI
  let E (s : Φ'.cones) := (e s).symm.toCommRingCatIso
  have hE (s) : IsIso (Spec.map (E s).hom) := inferInstance
  refine isBlowUp_of_charts I h.toFanHom.algebraicMap (S := Φ'.cones)
    (R := fun s => affineCoordinateRing Φ.lattice (σ s).1) (fun s => Φ.affineToricChartι (σ s))
    J hJ a (fun s => Spec.map (E s).hom ≫ Φ'.affineToricChartι (C s)) (fun s => ?_) fun x => ?_
  · refine (Category.assoc _ _ _).trans ?_
    rw [affineToricChartι_comp_toFanHom h (C s) (σ s) (hle s)
      ((e s).toRingHom.comp (algebraMap _ _)) (he s), ← Category.assoc, ← Spec.map_comp]
    refine congrArg (fun k => Spec.map k ≫ _) (CommRingCat.hom_ext (RingHom.ext fun p => ?_))
    exact (e s).symm_apply_apply _
  · obtain ⟨s, z, rfl⟩ := Φ'.exists_affineToricChartι_apply_eq x
    obtain ⟨w, hw⟩ := range_affineToricChartι_mono Φ' (hC s) ⟨z, rfl⟩
    obtain ⟨t, rfl⟩ := (Spec.map (E s).hom).surjective w
    exact ⟨s, t, (Scheme.Hom.comp_apply _ _ _).trans hw⟩

end HodgeAtoms
