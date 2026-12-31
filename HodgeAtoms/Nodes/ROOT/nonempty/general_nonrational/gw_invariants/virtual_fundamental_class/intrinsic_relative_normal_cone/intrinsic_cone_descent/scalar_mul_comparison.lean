module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_action_comparison_maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_m

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι)

namespace HodgeAtoms.Stack

universe vc uc w

set_option quotPrecheck false in
local notation "RingOnSchemes(" B ")" =>
  (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf B)).obj

set_option quotPrecheck false in
local notation "NativeProjection(" B ", " F ", " P ")" =>
  TauCeti.Stack.twoFiberProduct.snd.{2, 1, 0, 1} (scalarProdSnd (RingOnSchemes(B)) F) (totalStackProj P)

set_option quotPrecheck false in
local notation "NativeDomain(" B ", " F ", " P ")" =>
  TauCeti.Stack.twoFiberProduct.{2, 1, 0, 1} (scalarProdSnd (RingOnSchemes(B)) F) (totalStackProj P)

/-- The native multiplication endpoints and comparison cell over a given inner action
point and outer scalar, with their projections to the acted-on objects and
identifications with the native scalar multiplication, iterated action, and
multiplication comparison isomorphism. -/
structure ScalarMultiplicationAt {C : Type uc} [Category.{vc} C]
    {R : Cᵒᵖ ⥤ CommRingCat.{w}}
    {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w + 1}}
    {P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{w, w + 1}}
    {J : GrothendieckTopology X.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R)}
    (L : StructureSheafLinearPicardStack J ⟨_, hR⟩ P)
    (inner : (TauCeti.Stack.twoFiberProduct.{w + 1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)).CoGrothendieck)
    (r : R.obj (op inner.base)) where
  product : (TauCeti.Stack.twoFiberProduct.{w + 1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)).CoGrothendieck
  iterated : (TauCeti.Stack.twoFiberProduct.{w + 1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)).CoGrothendieck
  product_eq : product =
    (Pseudofunctor.CoGrothendieck.map (scalarMultiply (R := R) (P := P))).obj
      ⟨inner.base, ⟨(Discrete.mk r, inner.fiber.snd.base), inner.fiber, Iso.refl _⟩⟩
  iterated_eq : iterated =
    (Pseudofunctor.CoGrothendieck.map (scalarIterate (nativeScalarAction L))).obj
      ⟨inner.base, ⟨(Discrete.mk r, inner.fiber.snd.base), inner.fiber, Iso.refl _⟩⟩
  productProjection :
    (Pseudofunctor.CoGrothendieck.map
      (TauCeti.Stack.twoFiberProduct.snd.{w + 1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P))).obj inner =
    (Pseudofunctor.CoGrothendieck.map
      (TauCeti.Stack.twoFiberProduct.snd.{w + 1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P))).obj product
  iteratedProjection :
    (Pseudofunctor.CoGrothendieck.map (nativeScalarAction L)).obj inner =
    (Pseudofunctor.CoGrothendieck.map
      (TauCeti.Stack.twoFiberProduct.snd.{w + 1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P))).obj iterated
  cell :
    (Pseudofunctor.CoGrothendieck.map (nativeScalarAction L)).obj product ⟶
    (Pseudofunctor.CoGrothendieck.map (nativeScalarAction L)).obj iterated
  cell_eq : HEq cell
    ((ι (totalStack P) inner.base).map
      (nativeScalarMulIsoApp L ⟨op inner.base⟩
        ⟨(Discrete.mk r, inner.fiber.snd.base), inner.fiber, Iso.refl _⟩).hom)

set_option cleanup.letToHave false in
/-- Evaluate the native multiplication modification of an `O`-linear Picard
stack at an outer scalar and an inner action point over a test object. -/
def nativeScalarMultiplicationAt {C : Type uc} [Category.{vc} C]
    {R : Cᵒᵖ ⥤ CommRingCat.{w}}
    {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w + 1}}
    {P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{w, w + 1}}
    {J : GrothendieckTopology X.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R)}
    (L : StructureSheafLinearPicardStack J
      ⟨(Pseudofunctor.CoGrothendieck.forget X).op ⋙ R, hR⟩ P)
    (inner : (TauCeti.Stack.twoFiberProduct.{w + 1, w, vc, uc} (scalarProdSnd R X)
      (totalStackProj P)).CoGrothendieck)
    (r : R.obj (op inner.base)) : ScalarMultiplicationAt L inner r :=
  ⟨_, _, rfl, rfl, rfl, rfl, _, HEq.rfl⟩

/-- The chosen projection and action comparisons evaluated on a single scalar point. -/
structure ScalarActionComparisonAt {D E : Type*} [Category* D] [Category* E]
    (project act : D ⥤ E) (input output : E) where
  point : D
  projection : input ≅ project.obj point
  action : output ≅ act.obj point

/-- For a structure-sheaf-linear Picard stack, compare multiplication via its
native scalar action. The comparison points lie in the induced Grothendieck
category of the native scalar-action domain; the projection and action functors
are the ones induced by the native projection and action pseudofunctors. -/
def scalarMultiplicationComparisonPasting {C : Type uc} [Category.{vc} C]
    {R : Cᵒᵖ ⥤ CommRingCat.{w}}
    {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w + 1}}
    {P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{w, w + 1}}
    {J : GrothendieckTopology X.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R)}
    {L : StructureSheafLinearPicardStack J ⟨_, hR⟩ P}
    {input inner product iterated : (totalStack P).CoGrothendieck}
    (compareInner : ScalarActionComparisonAt
      (Pseudofunctor.CoGrothendieck.map
        (TauCeti.Stack.twoFiberProduct.snd.{w + 1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)))
      (Pseudofunctor.CoGrothendieck.map (nativeScalarAction L)) input inner)
    (compareProduct : ScalarActionComparisonAt
      (Pseudofunctor.CoGrothendieck.map
        (TauCeti.Stack.twoFiberProduct.snd.{w + 1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)))
      (Pseudofunctor.CoGrothendieck.map (nativeScalarAction L)) input product)
    (compareIterated : ScalarActionComparisonAt
      (Pseudofunctor.CoGrothendieck.map
        (TauCeti.Stack.twoFiberProduct.snd.{w + 1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)))
      (Pseudofunctor.CoGrothendieck.map (nativeScalarAction L)) inner iterated)
    (sourceCell : product ⟶ iterated)
    {r : R.obj (op compareInner.point.base)}
    (native : ScalarMultiplicationAt L compareInner.point r) : Prop :=
  let project := Pseudofunctor.CoGrothendieck.map
    (TauCeti.Stack.twoFiberProduct.snd.{w + 1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P))
  let act := Pseudofunctor.CoGrothendieck.map (nativeScalarAction L)
  ∃ (v : compareProduct.point ≅ native.product) (u : compareIterated.point ≅ native.iterated),
    project.map v.hom =
      compareProduct.projection.inv ≫ compareInner.projection.hom ≫
        eqToHom native.productProjection ∧
    project.map u.hom =
      compareIterated.projection.inv ≫ compareInner.action.hom ≫
        eqToHom native.iteratedProjection ∧
    sourceCell ≫ compareIterated.action.hom ≫ act.map u.hom =
      compareProduct.action.hom ≫ act.map v.hom ≫ native.cell

set_option cleanup.letToHave false in
/-- Evaluate the chosen action-domain comparison at a scalar on a test scheme. -/
def intrinsicConeActionCompareAt {Base : Scheme.{0}} {X N : StackInGroupoids.{0}}
    {baseMap : StackInGroupoids.Hom X (schemeStack Base)}
    {πN : StackInGroupoids.Hom N X}
    {actN : HodgeAtoms.Cones.PointedContractingA1Action X N πN baseMap}
    {Fbig : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {Pic : Pseudofunctor (LocallyDiscrete Fbig.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {Jbig : GrothendieckTopology Fbig.CoGrothendieck}
    {hR : Presheaf.IsSheaf Jbig ((Pseudofunctor.CoGrothendieck.forget Fbig).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (AlgebraicGeometry.Scheme.bigStructureSheaf Base)).obj)}
    {L : StructureSheafLinearPicardStack Jbig ⟨_, hR⟩ Pic}
    {baseComparison : X.toSchPseudofunctor.CoGrothendieck ⥤ Fbig.CoGrothendieck}
    {model : N.toSchPseudofunctor.CoGrothendieck ≌ (totalStack Pic).CoGrothendieck}
    (compare : IntrinsicConeActionComparisonMaps actN L baseComparison model)
    (T : Scheme.{0}) (s : Γ(T, ⊤)) (z : N.toSchPseudofunctor.obj ⟨op T⟩) :
    ScalarActionComparisonAt
      (Pseudofunctor.CoGrothendieck.map (NativeProjection(Base, Fbig, Pic)))
      (Pseudofunctor.CoGrothendieck.map (nativeScalarAction L))
      (model.functor.obj ((ι N.toSchPseudofunctor T).obj z))
      (model.functor.obj ((ι N.toSchPseudofunctor T).obj ((actN.m T s).obj z))) :=
  let sectionAt := HodgeAtoms.Cones.scalarSectionOnTest πN baseMap T s
  let d := (ι (HodgeAtoms.Cones.actionDomain X N πN baseMap) T).obj (sectionAt.obj z)
  ⟨compare.domain.functor.obj d, compare.actedOn.app d, compare.action.app d⟩

set_option cleanup.letToHave false in
/-- The multiplication cell agrees under the fixed comparisons of pointed actions. -/
@[blueprint "intrinsic_cone_scalar_mul_comparison"]
def intrinsicConeScalarMulComparison {Base : Scheme.{0}} {X N : StackInGroupoids.{0}}
    {baseMap : StackInGroupoids.Hom X (schemeStack Base)}
    {πN : StackInGroupoids.Hom N X}
    {actN : HodgeAtoms.Cones.PointedContractingA1Action X N πN baseMap}
    {Fbig : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {Pic : Pseudofunctor (LocallyDiscrete Fbig.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {Jbig : GrothendieckTopology Fbig.CoGrothendieck}
    {hR : Presheaf.IsSheaf Jbig ((Pseudofunctor.CoGrothendieck.forget Fbig).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (AlgebraicGeometry.Scheme.bigStructureSheaf Base)).obj)}
    {L : StructureSheafLinearPicardStack Jbig ⟨_, hR⟩ Pic}
    {baseComparison : X.toSchPseudofunctor.CoGrothendieck ⥤ Fbig.CoGrothendieck}
    {model : N.toSchPseudofunctor.CoGrothendieck ≌ (totalStack Pic).CoGrothendieck}
    (compare : IntrinsicConeActionComparisonMaps actN L baseComparison model) : Prop :=
  ∀ (T : Scheme.{0}) (z : N.toSchPseudofunctor.obj ⟨op T⟩) (s t : Γ(T, ⊤)),
    let inner := intrinsicConeActionCompareAt compare T t z
    let d := (ι (HodgeAtoms.Cones.actionDomain X N πN baseMap) T).obj
      ((HodgeAtoms.Cones.scalarSectionOnTest πN baseMap T t).obj z)
    let sameTest : inner.point.base.left = T :=
      congrArg (fun H => H.obj d) compare.domainOverTests
    ∃ r : (RingOnSchemes(Base)).obj (op inner.point.base),
    (sameTest ▸ r.down) = s ∧
    scalarMultiplicationComparisonPasting inner
      (intrinsicConeActionCompareAt compare T (s * t) z)
      (intrinsicConeActionCompareAt compare T s ((actN.m T t).obj z))
      (model.functor.map ((ι N.toSchPseudofunctor T).map ((actN.assocIso T s t).hom.app z)))
      (nativeScalarMultiplicationAt L inner.point r)

end HodgeAtoms.Stack
