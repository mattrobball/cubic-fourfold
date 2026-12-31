module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist.api
public import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.master_center_weight_family
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.one_cycle_pairing_picard_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api

import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Free

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
namespace HodgeAtoms
open QRR

/-- The determinant of a bundle isomorphic to a given fixed-rank bundle
represents the same line bundle class as its top exterior power. -/
theorem det_class_of_fixed_iso {X : Scheme.{0}} (E : FiniteLocallyFreeSheaf X)
    {r : ℕ} (N : FiniteLocallyFreeSheaf.FixedRank X r) (e : E.obj ≅ N.obj.obj) :
    LineBundleClass.mk (FiniteLocallyFreeSheaf.det E) =
      LineBundleClass.mk ((FiniteLocallyFreeSheaf.determinant X r).obj N) := by
  have hr : FiniteLocallyFreeSheaf.isConstantRank X r E := by
    rw [FiniteLocallyFreeSheaf.isConstantRank_iff,
      FiniteLocallyFreeSheaf.rank_eq_of_iso (E := E) (F := N.obj) e]
    exact (FiniteLocallyFreeSheaf.isConstantRank_iff _ _).mp N.property
  let E' : FiniteLocallyFreeSheaf.FixedRank X r := ⟨E,hr⟩
  let f : E' ≅ N := ObjectProperty.isoMk _ (ObjectProperty.isoMk _ e)
  let g := FiniteLocallyFreeSheaf.detIsoDeterminant E' ≪≫
    (FiniteLocallyFreeSheaf.determinant X r).mapIso f
  exact LineBundleClass.mk_eq_mk_iff.mpr ⟨(TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).ι.mapIso g⟩

local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

variable
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧ ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

local notation "Z" => PSigma.fst (masterCenterNormalData X I r hr hcodim)
local notation "N" => PSigma.fst (PSigma.snd (PSigma.snd (PSigma.snd (PSigma.snd (PSigma.snd (PSigma.snd (masterCenterNormalData X I r hr hcodim)))))))
local notation "V" => masterCenterNormalWeightFamily X I r hr hcodim gKir

/-- The geometric identifications of the two weight spaces imply precisely
the degree identities used to shift inverse Laurent powers. -/
theorem center_normal_degrees_of_iso
    (hm : Nonempty ((V ⟨-1,by decide⟩).obj ≅ (N).obj.obj))
    (hp : Nonempty ((V ⟨1,by decide⟩).obj ≅ (FiniteLocallyFreeSheaf.free (Z).scheme PUnit).obj))
    (d : effectiveNumericalCurveClasses (Z).over.hom) :
    bundleFirstChernDegree Z (V ⟨-1,by decide⟩) d =
        ((masterFourierNovikovExponents X I r hr hcodim gKir).2.2 d).2 ∧
      bundleFirstChernDegree Z (V ⟨1,by decide⟩) d = 0 := by
  obtain ⟨em⟩ := hm
  obtain ⟨ep⟩ := hp
  let B := FiniteLocallyFreeSheaf.FixedRank.free (Z).scheme 1
  have ef : (FiniteLocallyFreeSheaf.free (Z).scheme PUnit).obj ≅ B.obj.obj := by
    dsimp only [B]
    rw [FiniteLocallyFreeSheaf.FixedRank.free_obj, FiniteLocallyFreeSheaf.free_obj,
      FiniteLocallyFreeSheaf.free_obj]
    exact SheafOfModules.freeCongr (Equiv.ofUnique PUnit (ULift.{0} (Fin 1)))
  have cm := det_class_of_fixed_iso (V ⟨-1,by decide⟩) N em
  have cp := det_class_of_fixed_iso (V ⟨1,by decide⟩) B (ep ≪≫ ef)
  have cb : LineBundleClass.mk ((FiniteLocallyFreeSheaf.determinant (Z).scheme 1).obj B) = 1 := by
    rw [← LineBundleClass.mk_trivial (X := (Z).scheme)]
    exact LineBundleClass.mk_eq_mk_iff.mpr
      ⟨(TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Z).scheme).ι.mapIso
        (FiniteLocallyFreeSheaf.determinantFreeIso (Z).scheme 1)⟩
  obtain ⟨φ,hφ⟩ := BlowupCoefficientRings.oneCyclePairing_picardHom (Z).over.hom
  obtain ⟨c,hc⟩ := QuotientAddGroup.mk'_surjective
    (⨅ A : InvertibleSheaf (Z).scheme, (oneCyclePairing (Z).over.hom A).ker) d.val
  rw [bundleFirstChernDegree_apply, bundleFirstChernDegree_apply,
    masterFourierNovikovExponents_center_snd, ← hc, degreeOnNumericalQuotient_mk,
    degreeOnNumericalQuotient_mk, degreeOnNumericalQuotient_mk, ← hφ, ← hφ, ← hφ, cm, cp, cb,
    ofMul_one, map_zero, AddMonoidHom.zero_apply]
  exact ⟨rfl,rfl⟩

end HodgeAtoms
