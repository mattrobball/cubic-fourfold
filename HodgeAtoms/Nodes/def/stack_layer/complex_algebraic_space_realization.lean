module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
import Mathlib.Topology.Order

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "AS" => Over (AlgSpace.ofScheme.obj S)
set_option quotPrecheck false in
local notation "Pts(" A ")" => {x : (A : AS).left.obj.obj (op S) //
  (A : AS).hom.hom.app (op S) x = 𝟙 S}
set_option quotPrecheck false in
local notation "Chart(" A "," U ")" => {a : (A : AS).left.obj.obj (op (U : Over S).left) //
  (A : AS).hom.hom.app (op (U : Over S).left) a = (U : Over S).hom}

/-- The topological realization of a complex algebraic space. The topology on
its complex points is final for complex points of schemes mapping to it.
Morphisms act by evaluation at the complex point of the base. -/
@[blueprint "complex_algebraic_space_realization"]
def complexAlgebraicSpaceRealization : AS ⥤ TopCat := by
  let eval (A : AS) (U : Over S) (a : Chart(A, U)) (x : ComplexPoint U) : Pts(A) := ⟨
    A.left.obj.map x.left.op a.1, by
      have h := ConcreteCategory.congr_hom (A.hom.hom.naturality x.left.op) a.1
      change A.hom.hom.app (op S) (A.left.obj.map x.left.op a.1) =
        x.left ≫ A.hom.hom.app (op U.left) a.1 at h
      rw [h, a.2]
      exact Over.w x⟩
  let topology (A : AS) : TopologicalSpace (Pts(A)) :=
    ⨆ (U : Over S) (a : Chart(A, U)), TopologicalSpace.coinduced (eval A U a) inferInstance
  let post {A B : AS} (f : A ⟶ B) (x : Pts(A)) : Pts(B) := ⟨
    f.left.hom.app (op S) x.1, by
      have h := congrArg (fun g : A.left ⟶ AlgSpace.ofScheme.obj S =>
        g.hom.app (op S) x.1) (Over.w f)
      exact h.trans x.2⟩
  refine
    { obj := fun A => @TopCat.of (Pts(A)) (topology A)
      map := fun {A B} f => TopCat.ofHom ⟨post f, ?_⟩
      map_id := ?_
      map_comp := ?_ }
  · change @Continuous (Pts(A)) (Pts(B)) (topology A) (topology B) (post f)
    refine continuous_iSup_dom.2 fun U => continuous_iSup_dom.2 fun a =>
      continuous_coinduced_dom.2 ?_
    let fa : Chart(B, U) := ⟨f.left.hom.app (op U.left) a.1, by
      have h := congrArg (fun g : A.left ⟶ AlgSpace.ofScheme.obj S =>
        g.hom.app (op U.left) a.1) (Over.w f)
      exact h.trans a.2⟩
    have hc : @Continuous (ComplexPoint U) (Pts(B)) inferInstance (topology B)
          (eval B U fa) :=
      continuous_iSup_rng (i := U) (continuous_iSup_rng (i := fa) continuous_coinduced_rng)
    apply hc.congr
    intro x
    apply Subtype.ext
    exact (ConcreteCategory.congr_hom (f.left.hom.naturality x.left.op) a.1).symm
  · intro A
    ext x
    rfl
  · intro A B C f g
    ext x
    rfl

/-- A morphism from a complex scheme to an algebraic space induces the
continuous chart map on their complex points. -/
def complexAlgebraicSpaceSchemeMap (U : Over S) {M : AS}
    (g : (Over.post AlgSpace.ofScheme).obj U ⟶ M) :
    TopCat.of (ComplexPoint U) ⟶ complexAlgebraicSpaceRealization.obj M := by
  let a : Chart(M, U) := ⟨g.left.hom.app (op U.left) (𝟙 U.left), by
    have h := congrArg
      (fun f : ((Over.post AlgSpace.ofScheme).obj U).left ⟶ AlgSpace.ofScheme.obj S =>
        f.hom.app (op U.left) (𝟙 U.left)) (Over.w g)
    change M.hom.hom.app (op U.left) (g.left.hom.app (op U.left) (𝟙 U.left)) =
      𝟙 U.left ≫ U.hom at h
    simpa only [Category.id_comp] using h⟩
  let f (x : ComplexPoint U) : Pts(M) := ⟨M.left.obj.map x.left.op a.1, by
    have h := ConcreteCategory.congr_hom (M.hom.hom.naturality x.left.op) a.1
    change M.hom.hom.app (op S) (M.left.obj.map x.left.op a.1) =
      x.left ≫ M.hom.hom.app (op U.left) a.1 at h
    rw [h, a.2]
    exact Over.w x⟩
  letI : TopologicalSpace (Pts(M)) := (complexAlgebraicSpaceRealization.obj M).str
  have hf : Continuous f := by
    change @Continuous (ComplexPoint U) (Pts(M)) inferInstance
      (complexAlgebraicSpaceRealization.obj M).str f
    unfold complexAlgebraicSpaceRealization
    exact continuous_iSup_rng (i := U) (continuous_iSup_rng (i := a) continuous_coinduced_rng)
  exact TopCat.ofHom (⟨f, hf⟩ : C(ComplexPoint U, Pts(M)))

/-- On the algebraic space represented by a complex scheme, the chart at the
identity is a homeomorphism from the usual analytic space of complex points. -/
theorem isHomeomorph_complexAlgebraicSpaceSchemeMap_id (U : Over S) :
    IsHomeomorph (complexAlgebraicSpaceSchemeMap U (𝟙 ((Over.post AlgSpace.ofScheme).obj U))) := by
  let V := (Over.post AlgSpace.ofScheme).obj U
  let inv (x : complexAlgebraicSpaceRealization.obj V) : ComplexPoint U :=
    Over.homMk (show S ⟶ U.left from x.1) (by
      change x.1 ≫ U.hom = 𝟙 S
      exact x.2)
  have hleft : Function.LeftInverse inv (complexAlgebraicSpaceSchemeMap U (𝟙 V)) := by
    intro x
    apply Over.OverMorphism.ext
    change x.left ≫ 𝟙 U.left = x.left
    exact Category.comp_id x.left
  have hright : Function.RightInverse inv (complexAlgebraicSpaceSchemeMap U (𝟙 V)) := by
    intro x
    apply Subtype.ext
    change x.1 ≫ 𝟙 U.left = x.1
    exact Category.comp_id x.1
  have hcontinuous : Continuous inv := by
    unfold complexAlgebraicSpaceRealization
    refine continuous_iSup_dom.2 fun P => continuous_iSup_dom.2 fun a =>
      continuous_coinduced_dom.2 ?_
    let g : P ⟶ U := Over.homMk a.1 a.2
    apply (Point.continuous_map g).congr
    intro x
    apply Over.OverMorphism.ext
    rfl
  exact (Homeomorph.mk
    ⟨complexAlgebraicSpaceSchemeMap U (𝟙 V), inv, hleft, hright⟩
    (complexAlgebraicSpaceSchemeMap U (𝟙 V)).hom.continuous hcontinuous).isHomeomorph

end HodgeAtoms.Stack
