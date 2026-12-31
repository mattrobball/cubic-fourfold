module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_ring_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_comparison_obj
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous

@[expose] public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe u v w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

section ComparisonSteps

open CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open Functor.LaxMonoidal

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

/- Two presheaves of modules with the same underlying abelian presheaf are equal when the
identification of their sections is compatible with scalar multiplication. -/

/- Sectionwise scalar multiplication on `moduleDirectImageOverDirectImageRing` is the
direct image of the internal scalar action. The `let`s match that definition, so the
identity is definitional. -/

/- Scalar multiplication on the pullback module is the original action precomposed with
`modulePullbackRingMap`, as a morphism of underlying sheaves of sets. -/

/- Direct image of that identity. `μ` is natural, so precomposing scalars by `u`
passes through `f.R`. -/

/- On sections, the direct image of the structure map is `f.R` of the pulled-back ring map. -/

/- Sectionwise, the two module structures in the pullback comparison have the same scalar
multiplication. -/

/- Direct image along the identity-structure morphism, after scalar pullback, is
restriction of scalars of the original direct image along `f_*` of the structure map. -/

end ComparisonSteps

/-- For a ringed-topos morphism φ and a sheaf of S-modules M, restricting scalars along modulePullbackRingMap φ and applying identity-structure moduleDirectImage equals moduleDirectImage φ applied to M. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_comparison_obj"]
theorem modulePullbackDirectImageComparisonObj
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S)
    (M : SheafOfModules.{w} (ringCatSheaf S)) :
    (SheafOfModules.pushforward.{w} (modulePullbackRingMap φ) ⋙
      moduleDirectImage { geometric := φ.geometric, structureMap := 𝟙 _ }).obj M =
    (moduleDirectImage φ).obj M := by
  -- Identity-structure morphism: same geometric morphism, structure map the identity
  -- on the inverse-image ring sheaf.
  let ψ : RingedToposMorphism R ((ringedInverseImage φ.geometric).obj R) :=
    { geometric := φ.geometric, structureMap := 𝟙 _ }
  change (moduleDirectImage ψ).obj
      ((SheafOfModules.pushforward.{w} (modulePullbackRingMap φ)).obj M) =
    (moduleDirectImage φ).obj M
  let N := (SheafOfModules.pushforward.{w} (modulePullbackRingMap φ)).obj M
  -- Adjuncts of the structure maps, forgotten from commutative rings to rings.
  let aφ := (sheafCompose J (forget₂ CommRingCat RingCat.{w})).map
    (((RingedToposMorphism.ringedInverseDirectAdjunction φ.geometric).homEquiv R S)
      φ.structureMap)
  let aψ := (sheafCompose J (forget₂ CommRingCat RingCat.{w})).map
    (((RingedToposMorphism.ringedInverseDirectAdjunction ψ.geometric).homEquiv R
        ((ringedInverseImage φ.geometric).obj R)) ψ.structureMap)
  -- Direct image of the pushed-forward structure map.
  let b := (sheafCompose J (forget₂ CommRingCat RingCat.{w})).map
    ((ringedDirectImage φ.geometric).map φ.structureMap)
  have hφ : (moduleDirectImage φ).obj M =
      (SheafOfModules.restrictScalars aφ).obj
        (moduleDirectImageOverDirectImageRing φ M) := by
    unfold moduleDirectImage
    rfl
  have hψ : (moduleDirectImage ψ).obj N =
      (SheafOfModules.restrictScalars aψ).obj
        (moduleDirectImageOverDirectImageRing ψ N) := by
    unfold moduleDirectImage
    rfl
  -- Adjunct of φ.structureMap is the unit (adjunct of the identity) followed by f_* of it.
  have hfactor : aφ = aψ ≫ b := by
    dsimp only [aφ, aψ, b, ψ]
    rw [Adjunction.homEquiv_apply, Adjunction.homEquiv_apply]
    simp [← Functor.map_comp]
  -- Geometric direct image commutes with restriction of scalars along the structure map.
  have hdi : moduleDirectImageOverDirectImageRing ψ N =
      (SheafOfModules.restrictScalars b).obj
        (moduleDirectImageOverDirectImageRing φ M) :=
    moduleDirectImageOverDirectImageRing_pullback φ M
  have hscalar :
      (SheafOfModules.restrictScalars aψ).obj
          ((SheafOfModules.restrictScalars b).obj
            (moduleDirectImageOverDirectImageRing φ M)) =
        (SheafOfModules.restrictScalars (aψ ≫ b)).obj
          (moduleDirectImageOverDirectImageRing φ M) := by
    rfl
  rw [hφ, hψ, hdi, hscalar, hfactor]

end CategoryTheory.Sheaf
