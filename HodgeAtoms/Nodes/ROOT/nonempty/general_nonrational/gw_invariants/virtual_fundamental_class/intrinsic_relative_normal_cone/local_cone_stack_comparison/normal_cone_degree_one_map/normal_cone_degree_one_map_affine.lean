module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.ambient_gluing

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_degree_one_map.normal_cone_degree_one_chart_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_degree_one_map.normal_cone_degree_one_map_of_chart_map

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry
open MonoidalCategory HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

local notation "PB" T:arg => Scheme.Modules.pullback (Over.hom T)
local notation "UnitModule" X:arg => 𝟙_ (Scheme.Modules X)
local notation "LinearForms" M:arg O:arg =>
  Pseudofunctor.presheafHom (Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁) M O

/-- The degree-one linear form on the normal cone exists on affine test schemes. On every
test scheme over U whose underlying scheme is affine, the comparison identification pulled
back from the glued relative spectrum is the one for which the chart factorization is
unconditional to describe. -/
@[blueprint "normal_cone_degree_one_map_affine"]
theorem normalConeDegreeOneMapAffine
    {U P : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i] :
    let C := (Over.mk i.normalConeToBase)
    let D := Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)
    let B := LinearForms i.conormal.obj (UnitModule U)
    ∃ j : yoneda.obj C ⟶ B,
      ∀ (T : Over U), IsAffine T.left → ∀ (c : T ⟶ C) (W : P.affineOpens)
        (χ : T.left ⟶ Spec (CommRingCat.of (i.ker.ideal W).AssociatedGraded)),
        c.left ≫ (Classical.choice (HodgeAtoms.normalConeOverIsoAmbientGluing i)).hom.left ≫
            pullback.fst D.toBase i = χ ≫ D.cover.f W →
        ∀ x : ↥(i.ker.ideal W ^ 1),
          let g := T.hom
          let m : (PB T).obj i.conormal.obj ⟶ (PB T).obj (UnitModule U) :=
            j.app (op T) c
          let m' := (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
            (m ≫ (Scheme.Modules.pullbackObjUnitIso g).hom)
          let m'' := (Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _
            (i.conormalObjIsoPullbackKer.inv ≫ m')
          let xI := i.ker.sectionMk (x : Γ(P, W.1))
            (by simpa only [Scheme.IdealSheafData.sections_eq_ideal, pow_one] using x.property)
          m''.app W.1 xI =
            T.left.presheaf.map (g ⁻¹ᵁ (i ⁻¹ᵁ W.1)).leTop.op
              (χ.appTop ((Scheme.ΓSpecIso _).inv (Ideal.AssociatedGraded.mk _ 1 x))) := by
  intro C D B
  obtain ⟨ψ, hψ⟩ := normalConeDegreeOneChartMap i
  exact normalConeDegreeOneMapOfChartMap i ψ hψ

end HodgeAtoms.Stack
