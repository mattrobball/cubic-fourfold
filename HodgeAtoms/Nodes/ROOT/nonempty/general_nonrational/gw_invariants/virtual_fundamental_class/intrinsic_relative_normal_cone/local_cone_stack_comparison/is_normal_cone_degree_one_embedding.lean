module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal_public.gradedStructureMap_coequifibered
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

local notation "PB" T:arg => Scheme.Modules.pullback (Over.hom T)
local notation "UnitModule" X:arg => 𝟙_ (Scheme.Modules X)
local notation "LinearForms" M:arg O:arg =>
  Pseudofunctor.presheafHom (Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁) M O

/-- The injectivity and affine-chart degree-one evaluation law characterizing the
embedding of points of a normal cone into linear forms on the conormal module
for a fixed comparison `e` with the glued relative spectrum. -/
@[blueprint "is_normal_cone_degree_one_embedding"]
structure IsNormalConeDegreeOneEmbedding
    {U P : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i]
    (e : (Over.mk i.normalConeToBase : Over U) ≅ Over.mk
      (pullback.snd
        (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase i))
    (j : yoneda.obj (Over.mk i.normalConeToBase) ⟶
      LinearForms i.conormal.obj (UnitModule U)) : Prop where
  injective : ∀ T, Function.Injective (j.app (op T))
  chart_eval :
    let C := Over.mk i.normalConeToBase
    let D := Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)
    ∀ (T : Over U) (c : T ⟶ C) (W : P.affineOpens)
      (χ : T.left ⟶ Spec (CommRingCat.of (i.ker.ideal W).AssociatedGraded)),
      c.left ≫ e.hom.left ≫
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
            (χ.appTop ((Scheme.ΓSpecIso _).inv (Ideal.AssociatedGraded.mk _ 1 x)))

end HodgeAtoms.Stack
