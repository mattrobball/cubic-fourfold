module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_degree_one_map.normal_cone_degree_one_map_affine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_degree_one_map.normal_cone_degree_one_map_of_affine

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal_public.gradedStructureMap_coequifibered

@[expose] public noncomputable section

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

/-- The natural transformation from points of the normal cone to linear forms, before
injectivity, for every fixed identification with the pullback of the glued spectrum.
The map on points is restriction to degree one, and the chart identity is postulated
as its characterization relative to that identification. -/
@[blueprint "normal_cone_degree_one_map"]
theorem normalConeDegreeOneMap
    {U P : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i] :
    let C := (Over.mk i.normalConeToBase)
    let D := Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)
    let B := LinearForms i.conormal.obj (UnitModule U)
    ∀ e : (Over.mk i.normalConeToBase : Over U) ≅ Over.mk (pullback.snd D.toBase i),
      ∃ j : yoneda.obj C ⟶ B,
        ∀ (T : Over U) (c : T ⟶ C) (W : P.affineOpens)
          (χ : T.left ⟶ Spec (CommRingCat.of (i.ker.ideal W).AssociatedGraded)),
          c.left ≫ e.hom.left ≫ pullback.fst D.toBase i = χ ≫ D.cover.f W →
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
  intro C D B e
  let e0 := Classical.choice (HodgeAtoms.normalConeOverIsoAmbientGluing i)
  obtain ⟨j0, hj0a⟩ := normalConeDegreeOneMapAffine i
  have hj0 := normalConeDegreeOneMapOfAffine i e0 j0 hj0a
  let a := e ≪≫ e0.symm
  let j := yoneda.map a.hom ≫ j0
  refine ⟨j, ?_⟩
  intro T c W χ hc x
  have hc0 : (c ≫ a.hom).left ≫ e0.hom.left ≫ pullback.fst D.toBase i = χ ≫ D.cover.f W := by
    simpa [a, e0] using hc
  simpa [j] using hj0 T (c ≫ a.hom) W χ hc0 x

end HodgeAtoms.Stack
