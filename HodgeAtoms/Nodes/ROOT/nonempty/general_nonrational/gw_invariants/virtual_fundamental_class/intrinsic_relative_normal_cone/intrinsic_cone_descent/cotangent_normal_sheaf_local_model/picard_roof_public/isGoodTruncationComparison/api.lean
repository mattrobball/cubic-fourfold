module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow.cycle_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isGoodTruncationComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma_natural.cochain_double_map_f
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isGoodTruncationComparison

/-!
# Interface of the comparison of a two-term complex with a truncation
-/

public section

set_option autoImplicit false

universe v u w

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The inclusion of the target of an arrow in the complex with this arrow in degrees zero and
one. -/
noncomputable def doubleInclusion (d : Arrow A) : d.right ⟶ ((cochainDoubleFunctor A 0).obj d).X 1 :=
  (HomologicalComplex.doubleXIso₁ d.hom (show (ComplexShape.up ℤ).Rel 0 1 from rfl)
    (by decide)).inv

/-- The inclusion of the target of an arrow in its two-term complex is killed by the
differential. -/
theorem doubleInclusion_d (d : Arrow A) :
    doubleInclusion d ≫ ((cochainDoubleFunctor A 0).obj d).d 1 2 = 0 := by
  have h : ((cochainDoubleFunctor A 0).obj d).d 1 2 = 0 :=
    HomologicalComplex.double_d_eq_zero₀ d.hom (show (ComplexShape.up ℤ).Rel 0 1 from rfl) 1 2
      (by decide)
  rw [h, comp_zero]

/-- The identification of the term in degree one of the two-term complex of an arrow with its target,
followed by the inclusion of the target, is the identity. -/
theorem doubleXIso₁_hom_doubleInclusion (d : Arrow A) :
    (HomologicalComplex.doubleXIso₁ d.hom (show (ComplexShape.up ℤ).Rel 0 1 from rfl)
      (by decide)).hom ≫ doubleInclusion d = 𝟙 (((cochainDoubleFunctor A 0).obj d).X 1) := by
  delta doubleInclusion
  exact Iso.hom_inv_id _

/-- An arrow followed by the inclusion of its target in its two-term complex is the inclusion of its
source followed by the differential. -/
theorem comp_doubleInclusion (d : Arrow A) :
    d.hom ≫ doubleInclusion d =
      (HomologicalComplex.doubleXIso₀ d.hom (show (ComplexShape.up ℤ).Rel 0 1 from rfl)).inv ≫
        ((cochainDoubleFunctor A 0).obj d).d 0 1 := by
  delta doubleInclusion
  exact ((Iso.inv_hom_id_assoc _ _).symm.trans (congrArg (_ ≫ ·)
    (HomologicalComplex.double_d d.hom (show (ComplexShape.up ℤ).Rel 0 1 from rfl)
      (by decide)).symm))

/-- The inclusion of the target of an arrow in its two-term complex is natural in the arrow. -/
theorem doubleInclusion_map {d d' : Arrow A} (l : d ⟶ d') :
    doubleInclusion d ≫ ((cochainDoubleFunctor A 0).map l).f 1 = l.right ≫ doubleInclusion d' := by
  rw [cochainDoubleFunctor_map_f1_zero]
  delta doubleInclusion
  exact Iso.inv_hom_id_assoc _ _

/-- The inclusion of the target of the good truncation of a complex, preceded by the map of an
arrow identified with it, is killed by the differential. -/
theorem truncation_inclusion_d (K : CochainComplex A ℤ) {d : Arrow A}
    (e : d ≅ (goodTruncationArrow A).obj K) :
    (e.hom.right ≫ kernel.ι (K.d 1 2)) ≫ K.d 1 2 = 0 :=
  (Category.assoc _ _ _).trans
    ((congrArg (e.hom.right ≫ ·) (kernel.condition (K.d 1 2))).trans comp_zero)

/-- For the comparison of the two-term complex of a truncated arrow with the truncation of an object
represented by a complex `K`, the class of the target of the arrow in the homology in degree one of
the truncation is the class of its inclusion in `K`. -/
theorem isGoodTruncationComparison_class [HasDerivedCategory.{w} A] {K : CochainComplex A ℤ}
    {X : DerivedCategory.{w} A} {rep : DerivedCategory.Q.obj K ≅ X} {d : Arrow A}
    {e : d ≅ (goodTruncationArrow A).obj K}
    {iso : DerivedCategory.Q.obj ((cochainDoubleFunctor A 0).obj d) ≅
      (DerivedCategory.TStructure.t.truncGE 0 ⋙ DerivedCategory.TStructure.t.truncLE 1).obj X}
    (h : isGoodTruncationComparison K X rep d e iso) :
    derivedCycleClass K (e.hom.right ≫ kernel.ι (K.d 1 2)) (truncation_inclusion_d K e) ≫
        (DerivedCategory.homologyFunctor A 1).map
          (rep.hom ≫ (DerivedCategory.TStructure.t.truncGEπ 0).app X) =
      derivedCycleClass ((cochainDoubleFunctor A 0).obj d) (doubleInclusion d)
          (doubleInclusion_d d) ≫
        (DerivedCategory.homologyFunctor A 1).map
          (iso.hom ≫ (DerivedCategory.TStructure.t.truncLEι 1).app
            ((DerivedCategory.TStructure.t.truncGE 0).obj X)) := by
  obtain ⟨lower, inclusion, h₁, -, h₂, h₃⟩ := h
  have h₄ : (doubleInclusion d ≫ inclusion.f 1) ≫ (K.truncGE 0).d 1 2 = 0 := by
    rw [Category.assoc, inclusion.comm, ← Category.assoc, doubleInclusion_d, zero_comp]
  rw [← h₁, h₃, Functor.map_comp, Functor.map_comp, ← Category.assoc, ← Category.assoc,
    derivedCycleClass_map inclusion (doubleInclusion d) (doubleInclusion_d d) h₄ rfl,
    derivedCycleClass_map (K.πTruncGE 0) _ _ h₄ ((Category.assoc _ _ _).trans h₂.symm)]

end HodgeAtoms.Stack
