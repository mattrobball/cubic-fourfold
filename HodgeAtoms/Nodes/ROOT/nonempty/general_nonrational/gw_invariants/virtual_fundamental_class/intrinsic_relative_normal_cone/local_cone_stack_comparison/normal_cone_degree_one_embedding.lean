module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_degree_one_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_degree_one_injective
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

/-- The restriction of a point of the normal cone to the conormal module, characterized
on the charts of the relative spectrum by evaluation on degree-one classes. -/
@[blueprint "normal_cone_degree_one_embedding"]
theorem normalConeDegreeOneEmbedding
    {U P : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i] :
    let C := (Over.mk i.normalConeToBase)
    let D := Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)
    let B := LinearForms i.conormal.obj (UnitModule U)
    ∀ e : (Over.mk i.normalConeToBase : Over U) ≅ Over.mk (pullback.snd D.toBase i),
      ∃ j : yoneda.obj C ⟶ B,
        (∀ T, Function.Injective (j.app (op T))) ∧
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
  intro C0 D0 B0 e
  let e0 := Classical.choice (HodgeAtoms.normalConeOverIsoAmbientGluing i)
  obtain ⟨j0, hj0⟩ := normalConeDegreeOneMap i e0
  let a := e ≪≫ e0.symm
  let j := yoneda.map a.hom ≫ j0
  have hj0_inj := normalConeDegreeOneInjective i j0 hj0
  have hinj : ∀ T, Function.Injective (j.app (op T)) := by
    intro T c1 c2 h
    have h' : j0.app (op T) (c1 ≫ a.hom) = j0.app (op T) (c2 ≫ a.hom) := by
      simpa [j] using h
    have hcomp : c1 ≫ a.hom = c2 ≫ a.hom := hj0_inj T h'
    exact (cancel_mono a.hom).1 hcomp
  refine ⟨j, hinj, ?_⟩
  intro T c W χ hc x
  have hc0 : (c ≫ a.hom).left ≫ e0.hom.left ≫ pullback.fst D0.toBase i = χ ≫ D0.cover.f W := by
    simpa [a, e0] using hc
  simpa [j] using hj0 T (c ≫ a.hom) W χ hc0 x

end HodgeAtoms.Stack
