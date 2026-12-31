module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.ambient_gluing.normalConeAmbientGluingIso
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_normal_cone_degree_one_embedding
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.ambient_gluing
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.normal_cone_functorial_map.alpha
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.normal_cone_functorial_map.eval_compat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.normal_cone_functorial_map.smooth_surjective

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
open scoped AlgebraicGeometry TensorProduct

namespace HodgeAtoms.Stack.SmoothAmbientConeGeometry

universe u

local notation "UnitModule" X:arg => 𝟙_ (Scheme.Modules X)
local notation "PB" T:arg => Scheme.Modules.pullback (Over.hom T)
local notation "LinearForms" M:arg O:arg =>
  Pseudofunctor.presheafHom (Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁) M O
local notation "GradedChart" j:arg =>
  Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered (Scheme.Hom.ker j))

/-- For a commutative square `i' ≫ q = h ≫ i` with closed immersions `i, i'`, `h` étale,
and `q` smooth, construct the graded normal-cone comparison morphism `α : C' ⟶ h^* C`
induced on affine charts by `Ideal.AssociatedGraded.map`, compatible with degree-one
evaluations via `conormalSquareMap`, and prove that `α` is smooth and surjective. -/
@[blueprint "normal_cone_functorial_map"]
theorem normalConeFunctorialMap {U U' P P' : Scheme.{u}}
    {i : U ⟶ P} {i' : U' ⟶ P'} {h : U' ⟶ U} {q : P' ⟶ P}
    [IsClosedImmersion i] [IsClosedImmersion i'] [Etale h] [Smooth q]
    (eq : i' ≫ q = h ≫ i)
    {j : yoneda.obj (Over.mk i.normalConeToBase) ⟶ LinearForms i.conormal.obj (UnitModule U)}
    {j' : yoneda.obj (Over.mk i'.normalConeToBase) ⟶ LinearForms i'.conormal.obj (UnitModule U')}
    (_hj : IsNormalConeDegreeOneEmbedding i
      (HodgeAtoms.normalConeAmbientGluingIso i) j)
    (_hj' : IsNormalConeDegreeOneEmbedding i'
      (HodgeAtoms.normalConeAmbientGluingIso i') j') :
    let C := Over.mk i.normalConeToBase
    let C' := Over.mk i'.normalConeToBase
    let D := (Over.pullback h).obj C
    let pointD := fun (T : Over U') => ((Over.mapPullbackAdj h).homEquiv T C).symm
    let transport := fun (T : Over U') (M : U.Modules)
        (x : (PB ((Over.map h).obj T)).obj M ⟶
          (PB ((Over.map h).obj T)).obj (UnitModule U)) =>
      (Scheme.Modules.pullbackComp T.hom h).hom.app M ≫ x ≫
        (Scheme.Modules.pullbackComp T.hom h).inv.app (UnitModule U) ≫
        (PB T).map (Scheme.Modules.pullbackObjUnitIso h).hom
    let eval := fun (T : Over U') (b : T ⟶ D) =>
      transport T i.conormal.obj (j.app (op ((Over.map h).obj T)) (pointD T b))
    let eval' := fun (T : Over U') (c : T ⟶ C') =>
      show (PB T).obj i'.conormal.obj ⟶ (PB T).obj (UnitModule U') from j'.app (op T) c
    ∃ α : C' ⟶ D,
      (∀ (O : P.affineOpens) (O' : P'.affineOpens) (le : O'.1 ≤ q ⁻¹ᵁ O.1),
        let φ := (q.app O.1 ≫ P'.presheaf.map (homOfLE le).op).hom
        ∃ hφ : i.ker.ideal O ≤ (i'.ker.ideal O').comap φ,
          ∀ (T : Scheme.{u}) (c : T ⟶ C'.left)
            (χ : T ⟶ Spec (CommRingCat.of (i'.ker.ideal O').AssociatedGraded)),
            c ≫ (HodgeAtoms.normalConeAmbientGluingIso i').hom.left ≫
              pullback.fst (GradedChart i').toBase i' = χ ≫ (GradedChart i').cover.f O' →
            c ≫ α.left ≫ pullback.fst C.hom h ≫
              (HodgeAtoms.normalConeAmbientGluingIso i).hom.left ≫
              pullback.fst (GradedChart i).toBase i =
              χ ≫ Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map φ hφ)) ≫
                (GradedChart i).cover.f O) ∧
      (∀ (T : Over U') (c : T ⟶ C'),
        eval T (c ≫ α) = (PB T).map (conormalSquareMap eq) ≫ eval' T c) ∧
      Smooth α.left ∧ Surjective α.left := by
  obtain ⟨α, hα⟩ := exists_alpha_of_chart eq
  exact ⟨α, hα, eval_compat_of_chart eq α hα _hj _hj',
    smooth_surjective_of_chart eq α hα⟩

end HodgeAtoms.Stack.SmoothAmbientConeGeometry
