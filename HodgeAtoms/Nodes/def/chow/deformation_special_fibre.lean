module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.deformation_space
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
import StacksFrontier.AlgebraicGeometry.Constructions.RelativeGluingUniqueness
import HodgeAtoms.Nodes.«def».chow.deformation_special_fibre.fibre_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.ambient_gluing

/-!
# The special fibre of the deformation to the normal cone

The fibre of the deformation space `D(I) → 𝔸¹_X` over the zero section `t = 0` is isomorphic over
`X` to the normal cone `C = Spec_Z(⨁_{n ≥ 0} I^n / I^{n+1})` of the closed subscheme `Z` cut out
by `I` (Fulton, Intersection Theory, 5.1).

After AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit
c496df0d9beea9deaeabcea8492605f9a0a2313b,
StacksFrontier/AlgebraicGeometry/DeformationNormalCone/SpecialFibre.lean
(`ker_normalConeToDeformation_ideal`), Apache-2.0. Their proof runs on their own sheaves of graded
algebras and relative spectrum; it does not transfer to Mathlib's relative gluing used here.
-/

public section

universe u

namespace HodgeAtoms

open AlgebraicGeometry CategoryTheory Limits Opposite
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

variable {X : Scheme.{u}}

/-- The fibre of the deformation space `D(I) → 𝔸¹_X` over the zero section `t = 0` of the affine
line is isomorphic, as a scheme over `X`, to the normal cone `C_Z X` of the closed subscheme
`Z ⊆ X` cut out by `I`, viewed over `X` through `C_Z X → Z → X`. -/
@[blueprint "def.chow.deformation_special_fibre"]
theorem Scheme.IdealSheafData.deformationSpace_fiber_zero (I : X.IdealSheafData) :
    Nonempty (Over.mk (pullback.snd (Scheme.IdealSheafData.deformationSpace I).hom
        (AffineSpace.homOfVector (𝟙 X) fun _ => 0)) ≅
      Over.mk (I.subschemeι.normalConeToBase ≫ I.subschemeι)) := by
  let i := I.subschemeι
  let G := Scheme.AffineZariskiSite.relativeGluingData
    (gradedStructureMap_coequifibered I)
  have hfibre : Nonempty (Over.mk (pullback.snd
      (Scheme.IdealSheafData.deformationSpace I).hom
      (AffineSpace.homOfVector (𝟙 X) fun _ => 0)) ≅ Over.mk G.toBase) := by
    obtain ⟨e, he, -⟩ := Scheme.IdealSheafData.exists_deformationSpace_fibre_charts I
    exact ⟨(Over.isoMk e he).symm⟩
  let G₀ := Scheme.AffineZariskiSite.relativeGluingData
    (gradedStructureMap_coequifibered i.ker)
  obtain ⟨m, hm, hm_base, _⟩ := normalConeAmbientComparison_spec i
  let e := (Over.forget I.subscheme).mapIso (eqToIso (normalConeOverEqAmbientRelSpec i))
  change i.normalCone ≅ _ at e
  have hcone₀ : (Over.mk (i.normalConeToBase ≫ i) : Over X) ≅ Over.mk G₀.toBase := by
    refine Over.isoMk (e.trans m.symm) ?_
    change (e.hom ≫ m.inv) ≫ G₀.toBase = i.normalConeToBase ≫ i
    rw [← hm_base]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    exact congrArg (fun f => f ≫ i) (Over.w (eqToIso (normalConeOverEqAmbientRelSpec i)).hom)
  have htransport : (Over.mk G₀.toBase : Over X) ≅ Over.mk G.toBase :=
    eqToIso (congrArg (fun J : X.IdealSheafData =>
      (Over.mk (Scheme.AffineZariskiSite.relativeGluingData
        (gradedStructureMap_coequifibered J)).toBase : Over X)) I.ker_subschemeι)
  obtain ⟨e₀⟩ := hfibre
  exact ⟨e₀ ≪≫ (hcone₀ ≪≫ htransport).symm⟩

end HodgeAtoms
