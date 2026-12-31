module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realizes_subdivision
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_over_to_complex
public import TauCeti.Geometry.Toric.Algebraic.Fan.Subdivision
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_to_over_ring
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import StacksFrontier.AlgebraicGeometry.Schemes.ZariskiAndSeparation.Separated
public import StacksFrontier.AlgebraicGeometry.Spaces.RelativeMorphism
public import StacksFrontier.RingTheory.GeometricallyIntegral.GenericPointIrreducible
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Basic
public import TauCeti.Geometry.Toric.Algebraic.DenseTorus
public import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Finiteness
public import TauCeti.Geometry.Toric.Algebraic.FaceLocalization
public import TauCeti.Geometry.Toric.Algebraic.Fan.AffineSpace.Scheme
public import TauCeti.Geometry.Toric.Algebraic.Fan.DenseTorus
public import TauCeti.Geometry.Toric.Algebraic.Fan.Normal
public import TauCeti.Geometry.Toric.Algebraic.Fan.Product.Isomorphism
public import TauCeti.Geometry.Toric.Algebraic.Fan.Product.Scheme
public import TauCeti.Geometry.Toric.Algebraic.Fan.Product.TorusAction
public import TauCeti.Geometry.Toric.Algebraic.Fan.TorusAction.Action
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.CategoryTheory.ConcreteCategory.Forget
public import TauCeti.RingTheory.Spectrum.Prime.Topology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.subdivision.toric_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_local_package.toric_equivariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_local_package.source_chart_fields
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_morphism.to_over_ring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_source_chart.fan_scheme
import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec

/-!
# The dense torus of the fan of a subdivision in affine coordinates

A point of the toric scheme of the fan of a subdivision over a cell lies in the dense torus exactly
when all its affine coordinates under the toric morphism are nonzero.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory TauCeti.Toric

open scoped CategoryTheory.MonObj TensorProduct

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- A coordinate character is nonnegative on the cones of a subdivision. -/
theorem coord_mem_dualSemigroup {K : ConeComplex.{0}} (Δ : K.Subdivision) (c : K.Cell)
    [Fintype (K.rays c)] (σ : (Δ.fan c).cones) (r : K.rays c) :
    ((Pi.basisFun ℤ (K.rays c)).coord r).toAddMonoidHom ∈
      TauCeti.Toric.dualSemigroup (Δ.fan c).lattice σ.val := by
  have hproj : (Δ.fan c).lattice.realCharacter
      ((Pi.basisFun ℤ (K.rays c)).coord r).toAddMonoidHom = LinearMap.proj r := by
    symm
    apply (Δ.fan c).lattice.eq_realCharacter
    intro n
    simp [Pi.basisFun]
  rw [TauCeti.Toric.mem_dualSemigroup]
  intro x hx
  rw [hproj]
  have hxpos : x ∈ (Δ.fan c).support := (Δ.fan c).subset_support σ.property hx
  rw [Δ.support_eq] at hxpos
  have h0x : (0 : K.rays c → ℝ) ≤ x := hxpos
  exact h0x r

set_option backward.isDefEq.respectTransparency false in
/-- On the chart of a cone `σ`, the coordinate `r` of the toric morphism of a subdivision is the
monomial of the `r`-th coordinate character. -/
theorem toricMap_affineToricChartι_mem_basicOpen_iff {K : ConeComplex.{0}} (Δ : K.Subdivision)
    (c : K.Cell) [Fintype (K.rays c)] (σ : (Δ.fan c).cones) (r : K.rays c)
    (hm : ((Pi.basisFun ℤ (K.rays c)).coord r).toAddMonoidHom ∈
      TauCeti.Toric.dualSemigroup (Δ.fan c).lattice σ.val)
    (y₀ : TauCeti.Toric.affineToricScheme (Δ.fan c).lattice σ.val) :
    (Δ.toricMap c).left.base (((Δ.fan c).affineToricChartι σ).base y₀) ∈
        (𝔸(K.rays c; 𝐒)).basicOpen (AffineSpace.coord 𝐒 r) ↔
      MonoidAlgebra.single (Multiplicative.ofAdd
        (⟨((Pi.basisFun ℤ (K.rays c)).coord r).toAddMonoidHom, hm⟩ :
          TauCeti.Toric.dualSemigroup (Δ.fan c).lattice σ.val)) (1 : ℂ) ∉ y₀.asIdeal := by
  classical
  revert hm y₀
  set b := Pi.basisFun ℤ (K.rays c) with hbdef
  set hi := (Δ.fan c).lattice with hidef
  set Orth := TauCeti.Toric.Fan.affineSpace b hi with hOrthdef
  set φ := (Δ.isSubdivision_affineSpace c).toFanHom with hφdef
  intro hm y₀
  set τ : Orth.cones := ⟨φ.leastCone σ.property, φ.leastCone_mem σ.property⟩ with hτdef
  have hτmax : τ.val.IsFaceOf (TauCeti.Toric.Fan.affineSpaceMaximalCone b hi).val :=
    (TauCeti.Toric.Fan.mem_ofCone_cones _ _).1 τ.property
  have hmaps : Set.MapsTo φ.realMap (σ.val : Set (K.rays c → ℝ)) (τ.val : Set (K.rays c → ℝ)) :=
    φ.mapsTo_leastCone σ.property
  have hτmem : (b.coord r).toAddMonoidHom ∈ TauCeti.Toric.dualSemigroup hi τ.val :=
    TauCeti.Toric.dualSemigroup_anti hi hτmax.le
      (TauCeti.Toric.Fan.coord_mem_dualSemigroup_affineSpace b hi r
        (TauCeti.Toric.Fan.affineSpaceMaximalCone b hi))
  have hA : (Δ.fan c).affineToricChartι σ ≫ φ.algebraicMap =
      TauCeti.Toric.affineToricSchemeMap (Δ.fan c).lattice Orth.lattice φ.latticeMap φ.realMap
        φ.map_lattice hmaps ≫ Orth.affineToricChartι τ :=
    φ.affineToricChartι_comp_algebraicMap_of_mapsTo σ τ hmaps
  have hB : ((Orth.affineToricChartι τ ≫
        (TauCeti.Toric.Fan.affineSpaceAlgebraicIso b hi).hom).appTop
        (AffineSpace.coord 𝐒 r)) =
      (Scheme.ΓSpecIso (CommRingCat.of (TauCeti.Toric.affineCoordinateRing Orth.lattice τ.val))).inv.hom
        (MonoidAlgebra.single (Multiplicative.ofAdd
          (⟨(b.coord r).toAddMonoidHom, hτmem⟩ : TauCeti.Toric.dualSemigroup hi τ.val)) (1 : ℂ)) := by
    have hfaceτ : Orth.affineToricChartι τ =
        TauCeti.Toric.faceAffineToricSchemeMap Orth.lattice hτmax ≫
          Orth.affineToricChartι (TauCeti.Toric.Fan.affineSpaceMaximalCone b hi) :=
      (TauCeti.Toric.Fan.faceAffineToricSchemeMap_comp_affineToricChartι hτmax).symm
    have he1 : (((TauCeti.Toric.faceAffineToricSchemeMap Orth.lattice hτmax ≫
            Orth.affineToricChartι (TauCeti.Toric.Fan.affineSpaceMaximalCone b hi)) ≫
          (TauCeti.Toric.Fan.affineSpaceAlgebraicIso b hi).hom).appTop
          (AffineSpace.coord 𝐒 r)) =
        (TauCeti.Toric.faceAffineToricSchemeMap Orth.lattice hτmax).appTop
          ((Orth.affineToricChartι (TauCeti.Toric.Fan.affineSpaceMaximalCone b hi) ≫
            (TauCeti.Toric.Fan.affineSpaceAlgebraicIso b hi).hom).appTop
            (AffineSpace.coord 𝐒 r)) := by
      simp only [Scheme.Hom.comp_appTop, CategoryTheory.Category.assoc, CommRingCat.comp_apply]
    rw [hfaceτ, he1,
      TauCeti.Toric.Fan.affineToricChartι_comp_affineSpaceAlgebraicIso_hom_appTop_coord]
    have hnat : (TauCeti.Toric.faceAffineToricSchemeMap Orth.lattice hτmax).appTop ≫
          (Scheme.ΓSpecIso (CommRingCat.of
            (TauCeti.Toric.affineCoordinateRing Orth.lattice τ.val))).hom =
        (Scheme.ΓSpecIso (CommRingCat.of
            (TauCeti.Toric.affineCoordinateRing Orth.lattice
              (TauCeti.Toric.Fan.affineSpaceMaximalCone b hi).val))).hom ≫
          CommRingCat.ofHom (TauCeti.Toric.faceAffineCoordinateRingMap Orth.lattice hτmax).toRingHom := by
      rw [TauCeti.Toric.faceAffineToricSchemeMap_def]
      exact Scheme.ΓSpecIso_naturality _
    have happ2 : (Scheme.ΓSpecIso (CommRingCat.of
          (TauCeti.Toric.affineCoordinateRing Orth.lattice τ.val))).hom.hom
        ((TauCeti.Toric.faceAffineToricSchemeMap Orth.lattice hτmax).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of (TauCeti.Toric.affineCoordinateRing Orth.lattice
            (TauCeti.Toric.Fan.affineSpaceMaximalCone b hi).val))).inv.hom
            (MonoidAlgebra.single (Multiplicative.ofAdd
              (⟨(b.coord r).toAddMonoidHom,
                TauCeti.Toric.Fan.coord_mem_dualSemigroup_affineSpace b hi r
                  (TauCeti.Toric.Fan.affineSpaceMaximalCone b hi)⟩ :
                TauCeti.Toric.dualSemigroup Orth.lattice
                  (TauCeti.Toric.Fan.affineSpaceMaximalCone b hi).val)) (1 : ℂ)))) =
        TauCeti.Toric.faceAffineCoordinateRingMap Orth.lattice hτmax
          (MonoidAlgebra.single (Multiplicative.ofAdd
            (⟨(b.coord r).toAddMonoidHom,
              TauCeti.Toric.Fan.coord_mem_dualSemigroup_affineSpace b hi r
                (TauCeti.Toric.Fan.affineSpaceMaximalCone b hi)⟩ :
              TauCeti.Toric.dualSemigroup Orth.lattice
                (TauCeti.Toric.Fan.affineSpaceMaximalCone b hi).val)) (1 : ℂ)) := by
      have h := ConcreteCategory.congr_hom hnat
        ((Scheme.ΓSpecIso (CommRingCat.of (TauCeti.Toric.affineCoordinateRing Orth.lattice
          (TauCeti.Toric.Fan.affineSpaceMaximalCone b hi).val))).inv.hom
          (MonoidAlgebra.single (Multiplicative.ofAdd
            (⟨(b.coord r).toAddMonoidHom,
              TauCeti.Toric.Fan.coord_mem_dualSemigroup_affineSpace b hi r
                (TauCeti.Toric.Fan.affineSpaceMaximalCone b hi)⟩ :
              TauCeti.Toric.dualSemigroup Orth.lattice
                (TauCeti.Toric.Fan.affineSpaceMaximalCone b hi).val)) (1 : ℂ)))
      simpa using h
    calc (TauCeti.Toric.faceAffineToricSchemeMap Orth.lattice hτmax).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of (TauCeti.Toric.affineCoordinateRing Orth.lattice
            (TauCeti.Toric.Fan.affineSpaceMaximalCone b hi).val))).inv.hom
            (MonoidAlgebra.single (Multiplicative.ofAdd
              (⟨(b.coord r).toAddMonoidHom,
                TauCeti.Toric.Fan.coord_mem_dualSemigroup_affineSpace b hi r
                  (TauCeti.Toric.Fan.affineSpaceMaximalCone b hi)⟩ :
                TauCeti.Toric.dualSemigroup Orth.lattice
                  (TauCeti.Toric.Fan.affineSpaceMaximalCone b hi).val)) (1 : ℂ)))
        = (Scheme.ΓSpecIso (CommRingCat.of
            (TauCeti.Toric.affineCoordinateRing Orth.lattice τ.val))).inv.hom
          ((Scheme.ΓSpecIso (CommRingCat.of
            (TauCeti.Toric.affineCoordinateRing Orth.lattice τ.val))).hom.hom
            ((TauCeti.Toric.faceAffineToricSchemeMap Orth.lattice hτmax).appTop
              ((Scheme.ΓSpecIso (CommRingCat.of
                (TauCeti.Toric.affineCoordinateRing Orth.lattice
                  (TauCeti.Toric.Fan.affineSpaceMaximalCone b hi).val))).inv.hom
                (MonoidAlgebra.single (Multiplicative.ofAdd
                  (⟨(b.coord r).toAddMonoidHom,
                    TauCeti.Toric.Fan.coord_mem_dualSemigroup_affineSpace b hi r
                      (TauCeti.Toric.Fan.affineSpaceMaximalCone b hi)⟩ :
                    TauCeti.Toric.dualSemigroup Orth.lattice
                      (TauCeti.Toric.Fan.affineSpaceMaximalCone b hi).val)) (1 : ℂ))))) := by
          simp
      _ = (Scheme.ΓSpecIso (CommRingCat.of
            (TauCeti.Toric.affineCoordinateRing Orth.lattice τ.val))).inv.hom
          (TauCeti.Toric.faceAffineCoordinateRingMap Orth.lattice hτmax
            (MonoidAlgebra.single (Multiplicative.ofAdd
              (⟨(b.coord r).toAddMonoidHom,
                TauCeti.Toric.Fan.coord_mem_dualSemigroup_affineSpace b hi r
                  (TauCeti.Toric.Fan.affineSpaceMaximalCone b hi)⟩ :
                TauCeti.Toric.dualSemigroup Orth.lattice
                  (TauCeti.Toric.Fan.affineSpaceMaximalCone b hi).val)) (1 : ℂ))) :=
          congrArg _ happ2
      _ = (Scheme.ΓSpecIso (CommRingCat.of
            (TauCeti.Toric.affineCoordinateRing Orth.lattice τ.val))).inv.hom
          (MonoidAlgebra.single (Multiplicative.ofAdd
            (⟨(b.coord r).toAddMonoidHom, hτmem⟩ :
              TauCeti.Toric.dualSemigroup hi τ.val)) (1 : ℂ)) := by
          rw [TauCeti.Toric.faceAffineCoordinateRingMap_single]
  have hlat : φ.latticeMap = AddMonoidHom.id (K.rays c → ℤ) := by
    rw [hφdef]
    exact TauCeti.Toric.Fan.IsSubdivision.toFanHom_latticeMap _
  have hC : (TauCeti.Toric.affineToricSchemeMap (Δ.fan c).lattice Orth.lattice φ.latticeMap φ.realMap
        φ.map_lattice hmaps).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of
            (TauCeti.Toric.affineCoordinateRing Orth.lattice τ.val))).inv.hom
          (MonoidAlgebra.single (Multiplicative.ofAdd
            (⟨(b.coord r).toAddMonoidHom, hτmem⟩ : TauCeti.Toric.dualSemigroup hi τ.val)) (1 : ℂ))) =
      (Scheme.ΓSpecIso (CommRingCat.of
          (TauCeti.Toric.affineCoordinateRing hi σ.val))).inv.hom
        (MonoidAlgebra.single (Multiplicative.ofAdd
          (⟨(b.coord r).toAddMonoidHom, hm⟩ : TauCeti.Toric.dualSemigroup hi σ.val)) (1 : ℂ)) := by
    have hnat2 : (TauCeti.Toric.affineToricSchemeMap (Δ.fan c).lattice Orth.lattice φ.latticeMap φ.realMap
          φ.map_lattice hmaps).appTop ≫
          (Scheme.ΓSpecIso (CommRingCat.of
            (TauCeti.Toric.affineCoordinateRing hi σ.val))).hom =
        (Scheme.ΓSpecIso (CommRingCat.of
            (TauCeti.Toric.affineCoordinateRing Orth.lattice τ.val))).hom ≫
          CommRingCat.ofHom (TauCeti.Toric.affineCoordinateRingMap (Δ.fan c).lattice Orth.lattice
            φ.latticeMap φ.realMap φ.map_lattice hmaps).toRingHom := by
      rw [TauCeti.Toric.affineToricSchemeMap_def]
      exact Scheme.ΓSpecIso_naturality _
    have happ2 : (Scheme.ΓSpecIso (CommRingCat.of
          (TauCeti.Toric.affineCoordinateRing hi σ.val))).hom.hom
        ((TauCeti.Toric.affineToricSchemeMap (Δ.fan c).lattice Orth.lattice φ.latticeMap φ.realMap
            φ.map_lattice hmaps).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of
              (TauCeti.Toric.affineCoordinateRing Orth.lattice τ.val))).inv.hom
            (MonoidAlgebra.single (Multiplicative.ofAdd
              (⟨(b.coord r).toAddMonoidHom, hτmem⟩ :
                TauCeti.Toric.dualSemigroup hi τ.val)) (1 : ℂ)))) =
        TauCeti.Toric.affineCoordinateRingMap (Δ.fan c).lattice Orth.lattice φ.latticeMap φ.realMap
            φ.map_lattice hmaps
          (MonoidAlgebra.single (Multiplicative.ofAdd
            (⟨(b.coord r).toAddMonoidHom, hτmem⟩ :
              TauCeti.Toric.dualSemigroup hi τ.val)) (1 : ℂ)) := by
      have h := ConcreteCategory.congr_hom hnat2
        ((Scheme.ΓSpecIso (CommRingCat.of
            (TauCeti.Toric.affineCoordinateRing Orth.lattice τ.val))).inv.hom
          (MonoidAlgebra.single (Multiplicative.ofAdd
            (⟨(b.coord r).toAddMonoidHom, hτmem⟩ :
              TauCeti.Toric.dualSemigroup hi τ.val)) (1 : ℂ)))
      simpa using h
    calc (TauCeti.Toric.affineToricSchemeMap (Δ.fan c).lattice Orth.lattice φ.latticeMap φ.realMap
            φ.map_lattice hmaps).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of
              (TauCeti.Toric.affineCoordinateRing Orth.lattice τ.val))).inv.hom
            (MonoidAlgebra.single (Multiplicative.ofAdd
              (⟨(b.coord r).toAddMonoidHom, hτmem⟩ :
                TauCeti.Toric.dualSemigroup hi τ.val)) (1 : ℂ)))
        = (Scheme.ΓSpecIso (CommRingCat.of
            (TauCeti.Toric.affineCoordinateRing hi σ.val))).inv.hom
          ((Scheme.ΓSpecIso (CommRingCat.of
              (TauCeti.Toric.affineCoordinateRing hi σ.val))).hom.hom
            ((TauCeti.Toric.affineToricSchemeMap (Δ.fan c).lattice Orth.lattice φ.latticeMap φ.realMap
                φ.map_lattice hmaps).appTop
              ((Scheme.ΓSpecIso (CommRingCat.of
                  (TauCeti.Toric.affineCoordinateRing Orth.lattice τ.val))).inv.hom
                (MonoidAlgebra.single (Multiplicative.ofAdd
                  (⟨(b.coord r).toAddMonoidHom, hτmem⟩ :
                    TauCeti.Toric.dualSemigroup hi τ.val)) (1 : ℂ))))) := by
          simp
      _ = (Scheme.ΓSpecIso (CommRingCat.of
            (TauCeti.Toric.affineCoordinateRing hi σ.val))).inv.hom
          (TauCeti.Toric.affineCoordinateRingMap (Δ.fan c).lattice Orth.lattice φ.latticeMap φ.realMap
              φ.map_lattice hmaps
            (MonoidAlgebra.single (Multiplicative.ofAdd
              (⟨(b.coord r).toAddMonoidHom, hτmem⟩ :
                TauCeti.Toric.dualSemigroup hi τ.val)) (1 : ℂ))) :=
          congrArg _ happ2
      _ = (Scheme.ΓSpecIso (CommRingCat.of
            (TauCeti.Toric.affineCoordinateRing hi σ.val))).inv.hom
          (MonoidAlgebra.single (Multiplicative.ofAdd
            (⟨(b.coord r).toAddMonoidHom, hm⟩ :
              TauCeti.Toric.dualSemigroup hi σ.val)) (1 : ℂ)) := by
          rw [TauCeti.Toric.affineCoordinateRingMap_single]
          exact congrArg (fun a => (Scheme.ΓSpecIso (CommRingCat.of
              (TauCeti.Toric.affineCoordinateRing hi σ.val))).inv.hom
            (MonoidAlgebra.single (Multiplicative.ofAdd a) (1 : ℂ)))
            (congrArg Multiplicative.ofAdd (Subtype.ext (by
              simp [hlat])))
  have hkey : (((Δ.fan c).affineToricChartι σ ≫ (Δ.isSubdivision_affineSpace c).toFanHom.algebraicMap ≫
        (TauCeti.Toric.Fan.affineSpaceAlgebraicIso (Pi.basisFun ℤ (K.rays c))
          (Δ.fan c).lattice).hom).appTop
        (AffineSpace.coord 𝐒 r)) =
      (Scheme.ΓSpecIso (CommRingCat.of
          (TauCeti.Toric.affineCoordinateRing hi σ.val))).inv.hom
        (MonoidAlgebra.single (Multiplicative.ofAdd
          (⟨(b.coord r).toAddMonoidHom, hm⟩ : TauCeti.Toric.dualSemigroup hi σ.val)) (1 : ℂ)) := by
    calc (((Δ.fan c).affineToricChartι σ ≫ (Δ.isSubdivision_affineSpace c).toFanHom.algebraicMap ≫
            (TauCeti.Toric.Fan.affineSpaceAlgebraicIso (Pi.basisFun ℤ (K.rays c))
              (Δ.fan c).lattice).hom).appTop
            (AffineSpace.coord 𝐒 r))
        = (TauCeti.Toric.affineToricSchemeMap (Δ.fan c).lattice Orth.lattice φ.latticeMap φ.realMap
            φ.map_lattice hmaps).appTop
            ((Orth.affineToricChartι τ ≫
              (TauCeti.Toric.Fan.affineSpaceAlgebraicIso b hi).hom).appTop
              (AffineSpace.coord 𝐒 r)) := by
          have h2 := ConcreteCategory.congr_hom (congrArg Scheme.Hom.appTop hA)
            ((TauCeti.Toric.Fan.affineSpaceAlgebraicIso b hi).hom.appTop
              (AffineSpace.coord 𝐒 r))
          simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h2 ⊢
          exact h2
      _ = (Scheme.ΓSpecIso (CommRingCat.of
            (TauCeti.Toric.affineCoordinateRing hi σ.val))).inv.hom
          (MonoidAlgebra.single (Multiplicative.ofAdd
            (⟨(b.coord r).toAddMonoidHom, hm⟩ :
              TauCeti.Toric.dualSemigroup hi σ.val)) (1 : ℂ)) := by
          rw [hB, hC]
  have hpre : ∀ {X Y : Scheme} (f : X ⟶ Y) (s : Γ(Y, ⊤)) (x : X),
      f.base x ∈ Y.basicOpen s ↔ x ∈ X.basicOpen (f.appTop s) := by
    intro X Y f s x
    have h := Scheme.preimage_basicOpen_top f s
    rw [← h]
    exact Iff.rfl
  calc ((Δ.toricMap c).left.base (((Δ.fan c).affineToricChartι σ).base y₀) ∈
        (𝔸(K.rays c; 𝐒)).basicOpen (AffineSpace.coord 𝐒 r))
      ↔ y₀ ∈ (TauCeti.Toric.affineToricScheme hi σ.val).basicOpen
          (((Δ.fan c).affineToricChartι σ ≫ (Δ.toricMap c).left).appTop
            (AffineSpace.coord 𝐒 r)) := by
        have h := hpre ((Δ.fan c).affineToricChartι σ ≫ (Δ.toricMap c).left)
          (AffineSpace.coord 𝐒 r) y₀
        simp only [Scheme.Hom.comp_base, TopCat.coe_comp, Function.comp_apply] at h
        exact h
    _ ↔ y₀ ∈ (TauCeti.Toric.affineToricScheme hi σ.val).basicOpen
          ((Scheme.ΓSpecIso (CommRingCat.of
              (TauCeti.Toric.affineCoordinateRing hi σ.val))).inv.hom
            (MonoidAlgebra.single (Multiplicative.ofAdd
              (⟨(b.coord r).toAddMonoidHom, hm⟩ :
                TauCeti.Toric.dualSemigroup hi σ.val)) (1 : ℂ))) := by
        rw [ConeComplex.Subdivision.toricMap_left]
        exact Iff.of_eq (congrArg (fun s => y₀ ∈
          (TauCeti.Toric.affineToricScheme hi σ.val).basicOpen s) hkey)
    _ ↔ MonoidAlgebra.single (Multiplicative.ofAdd
          (⟨(b.coord r).toAddMonoidHom, hm⟩ :
            TauCeti.Toric.dualSemigroup hi σ.val)) (1 : ℂ) ∉ y₀.asIdeal := by
        rw [AlgebraicGeometry.basicOpen_eq_of_affine]
        exact PrimeSpectrum.mem_basicOpen _ _

set_option backward.isDefEq.respectTransparency false in
/-- The dense torus of the fan of a subdivision, characterized by the affine coordinates of
the toric morphism: a point lies in the dense torus exactly when all its affine coordinates
under the toric subdivision morphism are nonzero. -/
theorem toricMap_denseTorus_iff {K : ConeComplex.{0}} (Δ : K.Subdivision) (c : K.Cell)
    [Fintype (K.rays c)] (hne : Nonempty (Δ.fan c).cones) (y : (Δ.fan c).algebraicRealization) :
    y ∈ Set.range ((Δ.fan c).denseTorusι hne).base ↔
      ∀ r, (Δ.toricMap c).left.base y ∉
        (𝔸(K.rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r} := by
  classical
  set b := Pi.basisFun ℤ (K.rays c) with hbdef
  set hi := (Δ.fan c).lattice with hidef
  set Orth := TauCeti.Toric.Fan.affineSpace b hi with hOrthdef
  set φ := (Δ.isSubdivision_affineSpace c).toFanHom with hφdef
  -- The real extension of the `r`-th coordinate character is evaluation at `r`.
  have hproj : ∀ r, hi.realCharacter ((b.coord r).toAddMonoidHom) = LinearMap.proj r := by
    intro r
    symm
    apply hi.eq_realCharacter
    intro n
    simp [hbdef, Pi.basisFun]
  have hmem : ∀ (σ : (Δ.fan c).cones) (r : K.rays c),
      (b.coord r).toAddMonoidHom ∈ TauCeti.Toric.dualSemigroup hi σ.val := by
    intro σ r
    rw [TauCeti.Toric.mem_dualSemigroup]
    intro x hx
    rw [hproj]
    have hxpos : x ∈ (Δ.fan c).support := (Δ.fan c).subset_support σ.property hx
    rw [Δ.support_eq] at hxpos
    have h0x : (0 : K.rays c → ℝ) ≤ x := hxpos
    exact h0x r
  obtain ⟨σ, y₀, hy₀⟩ := (Δ.fan c).exists_affineToricChartι_apply_eq y
  -- The monomial character `m = ∑ e_r` in the dual semigroup of `σ`.
  set m : TauCeti.Toric.dualSemigroup hi σ.val :=
    ∑ r, ⟨(b.coord r).toAddMonoidHom, hmem σ r⟩ with hmdef
  have hmval : (m : (K.rays c → ℤ) →+ ℤ) = ∑ r, (b.coord r).toAddMonoidHom := by
    simp [hmdef]
  have hker : σ.val ⊓ PointedCone.ofSubmodule (LinearMap.ker (hi.realCharacter (m : (K.rays c → ℤ) →+ ℤ))) = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    obtain ⟨hxσ, hxker⟩ := hx
    have hxker2 : x ∈ LinearMap.ker (hi.realCharacter (m : (K.rays c → ℤ) →+ ℤ)) := hxker
    rw [LinearMap.mem_ker] at hxker2
    replace hxker := hxker2
    have hφ : hi.realCharacter (m : (K.rays c → ℤ) →+ ℤ) x = ∑ r, x r := by
      rw [hmval]
      simp [map_sum, hproj]
    rw [hφ] at hxker
    have hxpos : x ∈ (Δ.fan c).support := (Δ.fan c).subset_support σ.property hxσ
    rw [Δ.support_eq] at hxpos
    have h0x : (0 : K.rays c → ℝ) ≤ x := hxpos
    have hx0 : ∀ r, x r = 0 := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
        (fun r _ => h0x r)).1 hxker
      exact fun r => h r (Finset.mem_univ r)
    show x = 0
    funext r
    exact hx0 r
  have hface_m : (σ.val ⊓ PointedCone.ofSubmodule
      (LinearMap.ker (hi.realCharacter (m : (K.rays c → ℤ) →+ ℤ)))).IsFaceOf σ.val :=
    PointedCone.isFaceOf_inf_ker ((TauCeti.Toric.mem_dualSemigroup hi _).1 m.property)
  have hmem2 : (σ.val ⊓ PointedCone.ofSubmodule
      (LinearMap.ker (hi.realCharacter (m : (K.rays c → ℤ) →+ ℤ)))) ∈ (Δ.fan c).cones :=
    (Δ.fan c).mem_of_isFaceOf σ.property hface_m
  have hbot : (⊥ : PointedCone ℝ (K.rays c → ℝ)) ∈ (Δ.fan c).cones := (Δ.fan c).bot_mem hne.some.property
  have hdense : (Δ.fan c).denseTorusι hne = (Δ.fan c).affineToricChartι ⟨⊥, hbot⟩ :=
    (Δ.fan c).denseTorusι_eq_affineToricChartι hne hbot
  have hrange : Set.range (TauCeti.Toric.faceAffineToricSchemeMap hi hface_m).base =
      (PrimeSpectrum.basicOpen (MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : ℂ)) :
        Set (PrimeSpectrum (TauCeti.Toric.affineCoordinateRing hi σ.val))) :=
    TauCeti.Toric.range_faceAffineToricSchemeMap hi ((Δ.fan c).isToricCone σ.property).fg m
  have hchartiff : (((Δ.fan c).affineToricChartι σ).base y₀ ∈
        Set.range ((Δ.fan c).affineToricChartι ⟨σ.val ⊓ PointedCone.ofSubmodule
          (LinearMap.ker (hi.realCharacter (m : (K.rays c → ℤ) →+ ℤ))), hmem2⟩).base) ↔
      y₀ ∈ Set.range (TauCeti.Toric.faceAffineToricSchemeMap hi hface_m).base := by
    have hcomp := TauCeti.Toric.Fan.faceAffineToricSchemeMap_comp_affineToricChartι (Φ := Δ.fan c) (τ := ⟨_, hmem2⟩) (σ := σ) hface_m
    constructor
    · intro h
      obtain ⟨z, hz⟩ := h
      rw [← hcomp] at hz
      simp only [Scheme.Hom.comp_base, TopCat.coe_comp, Function.comp_apply] at hz
      exact ⟨z, ((Δ.fan c).affineToricChartι σ).isOpenEmbedding.isEmbedding.injective hz⟩
    · intro h
      obtain ⟨z, hz⟩ := h
      refine ⟨z, ?_⟩
      rw [← hcomp]
      simp [Scheme.Hom.comp_base, hz]
  have hsingle_aux : ∀ (s : Finset (K.rays c)) (f : K.rays c → TauCeti.Toric.dualSemigroup hi σ.val),
      (∏ r ∈ s, MonoidAlgebra.single (Multiplicative.ofAdd (f r)) (1 : ℂ)) =
        MonoidAlgebra.single (Multiplicative.ofAdd (∑ r ∈ s, f r)) (1 : ℂ) := by
    intro s f
    induction s using Finset.induction with
    | empty => simp [MonoidAlgebra.one_def]
    | insert a s has ih =>
      rw [Finset.prod_insert has, Finset.sum_insert has, ih, MonoidAlgebra.single_mul_single,
        ← ofAdd_add, mul_one]
  have hprod1 : ∀ (y₁ : TauCeti.Toric.affineToricScheme hi σ.val),
      (y₁ ∈ PrimeSpectrum.basicOpen (MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : ℂ))) ↔
        ∀ r, MonoidAlgebra.single (Multiplicative.ofAdd
          (⟨(b.coord r).toAddMonoidHom, hmem σ r⟩ : TauCeti.Toric.dualSemigroup hi σ.val)) (1 : ℂ) ∉
          y₁.asIdeal := by
    intro y₁
    have hsingle : MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : ℂ) =
        ∏ r, MonoidAlgebra.single (Multiplicative.ofAdd
          (⟨(b.coord r).toAddMonoidHom, hmem σ r⟩ : TauCeti.Toric.dualSemigroup hi σ.val)) (1 : ℂ) := by
      rw [hmdef]
      exact (hsingle_aux Finset.univ _).symm
    rw [hsingle, PrimeSpectrum.mem_basicOpen, Ideal.IsPrime.prod_mem_iff]
    constructor
    · intro h r hr
      exact h ⟨r, Finset.mem_univ r, hr⟩
    · intro h hmem
      obtain ⟨r, -, hr⟩ := hmem
      exact h r hr
  have hcoord : ∀ r, ((Δ.toricMap c).left.base (((Δ.fan c).affineToricChartι σ).base y₀) ∈
        (𝔸(K.rays c; 𝐒)).basicOpen (AffineSpace.coord 𝐒 r)) ↔
      MonoidAlgebra.single (Multiplicative.ofAdd
        (⟨(b.coord r).toAddMonoidHom, hmem σ r⟩ : TauCeti.Toric.dualSemigroup hi σ.val)) (1 : ℂ) ∉
        y₀.asIdeal :=
    fun r => toricMap_affineToricChartι_mem_basicOpen_iff Δ c σ r (hmem σ r) y₀
  -- Assemble.
  have hz : ∀ (r : K.rays c) (z : 𝔸(K.rays c; 𝐒)),
      (z ∉ (𝔸(K.rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r}) ↔
        z ∈ (𝔸(K.rays c; 𝐒)).basicOpen (AffineSpace.coord 𝐒 r) := by
    intro r z
    simp [Scheme.zeroLocus_singleton]
  have hchart : (((Δ.fan c).affineToricChartι σ).base y₀ ∈
        Set.range ((Δ.fan c).denseTorusι hne).base) ↔
      ∀ r, MonoidAlgebra.single (Multiplicative.ofAdd
        (⟨(b.coord r).toAddMonoidHom, hmem σ r⟩ : TauCeti.Toric.dualSemigroup hi σ.val)) (1 : ℂ) ∉
        y₀.asIdeal := by
    rw [hdense]
    have hrange2 : Set.range ((Δ.fan c).affineToricChartι ⟨⊥, hbot⟩).base =
        Set.range ((Δ.fan c).affineToricChartι ⟨σ.val ⊓ PointedCone.ofSubmodule
          (LinearMap.ker (hi.realCharacter (m : (K.rays c → ℤ) →+ ℤ))), hmem2⟩).base :=
      congrArg (fun τ => Set.range ((Δ.fan c).affineToricChartι τ).base) (Subtype.ext hker.symm)
    rw [hrange2, hchartiff, hrange]
    exact hprod1 y₀
  subst hy₀
  constructor
  · intro hyr r
    rw [hz r]
    exact (hcoord r).2 (hchart.1 hyr r)
  · intro hforall
    apply hchart.2
    intro r
    exact (hcoord r).1 ((hz r _).1 (hforall r))

end HodgeAtoms
