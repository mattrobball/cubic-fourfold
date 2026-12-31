module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_unit_mul

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Cones

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "A(" q ", " p ", " γ ", " T ", " s ")" =>
  (scalarSectionOnTest q p T s ⋙ ((γ).app ⟨op T⟩).toFunctor)

set_option backward.isDefEq.respectTransparency false in
/-- The unit cell corresponds under the section comparison to the inverse linear unit constraint. -/
structure normalSmallUnitEquation
    {Base : Scheme.{0}} {X N : StackInGroupoids.{0}}
    {π : StackInGroupoids.Hom N X} {b : StackInGroupoids.Hom X (schemeStack Base)}
    {α : actionDomain X N π b ⟶ N.toSchPseudofunctor}
    {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {O : Sheaf J CommRingCat.{1}}
    {P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    (L : StructureSheafLinearPicardStack J O P)
    (nM : N.toSchPseudofunctor.CoGrothendieck ⥤ P.CoGrothendieck)
    (r : ∀ z : N.toSchPseudofunctor.CoGrothendieck, Γ(z.base, ⊤) → O.obj.obj (op (nM.obj z).base))
    (c : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (s : Γ(z.base, ⊤)),
      let y := nM.obj z
      nM.obj ⟨z.base, (A(π, b, α, z.base, s)).obj z.fiber⟩ ≅
        ⟨y.base, (L.scalar y.base (r z s)).obj y.fiber⟩)
    (u : ∀ T : Scheme.{0}, 𝟭 (N.toSchPseudofunctor.obj ⟨op T⟩) ≅ A(π, b, α, T, 1)) : Prop where
  formula : (∀ z : N.toSchPseudofunctor.CoGrothendieck,
    let y := (nM).obj z
    let IN := Pseudofunctor.CoGrothendieck.ι N.toSchPseudofunctor z.base
    let IP := Pseudofunctor.CoGrothendieck.ι P y.base
    let scaled (a : O.obj.obj (op y.base)) : P.CoGrothendieck :=
      ⟨y.base, (L.scalar y.base a).obj y.fiber⟩
    ∃ h1 : r z 1 = 1,
      (nM).map (IN.map ((u z.base).hom.app z.fiber)) ≫
          (c z 1).hom ≫ eqToHom (congrArg scaled h1) ≫
          IP.map ((L.scalarOne y.base).hom.app y.fiber) = 𝟙 ((nM).obj z))

set_option backward.isDefEq.respectTransparency false in
/-- The multiplication cell corresponds to the linear multiplication constraint after comparing both successive scalar sections. -/
structure normalSmallMulEquation
    {Base : Scheme.{0}} {X N : StackInGroupoids.{0}}
    {π : StackInGroupoids.Hom N X} {b : StackInGroupoids.Hom X (schemeStack Base)}
    {α : actionDomain X N π b ⟶ N.toSchPseudofunctor}
    {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {O : Sheaf J CommRingCat.{1}}
    {P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    (L : StructureSheafLinearPicardStack J O P)
    (nM : N.toSchPseudofunctor.CoGrothendieck ⥤ P.CoGrothendieck)
    (r : ∀ z : N.toSchPseudofunctor.CoGrothendieck, Γ(z.base, ⊤) → O.obj.obj (op (nM.obj z).base))
    (c : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (s : Γ(z.base, ⊤)),
      let y := nM.obj z
      nM.obj ⟨z.base, (A(π, b, α, z.base, s)).obj z.fiber⟩ ≅
        ⟨y.base, (L.scalar y.base (r z s)).obj y.fiber⟩)
    (a : ∀ (T : Scheme.{0}) (s t : Γ(T, ⊤)), A(π, b, α, T, s * t) ≅ A(π, b, α, T, t) ⋙ A(π, b, α, T, s)) : Prop where
  formula : (∀ (z : N.toSchPseudofunctor.CoGrothendieck) (s t : Γ(z.base, ⊤)),
    let y := (nM).obj z
    let zt : N.toSchPseudofunctor.CoGrothendieck :=
      ⟨z.base, (A(π, b, α, z.base, t)).obj z.fiber⟩
    let IN := Pseudofunctor.CoGrothendieck.ι N.toSchPseudofunctor z.base
    let IP := Pseudofunctor.CoGrothendieck.ι P y.base
    let scaled (a : O.obj.obj (op y.base)) : P.CoGrothendieck :=
      ⟨y.base, (L.scalar y.base a).obj y.fiber⟩
    ∃ (hm : r z (s * t) = r z s * r z t)
      (hRes : r zt s =
        O.obj.map (c z t).hom.base.op (r z s)),
      (c z (s * t)).hom ≫ eqToHom (congrArg scaled hm) ≫
          IP.map ((L.scalarMul y.base (r z s)
            (r z t)).hom.app y.fiber) =
        (nM).map (IN.map ((a z.base s t).hom.app z.fiber)) ≫
          (c zt s).hom ≫
          normalPicardScaledArrowFrom L (c z t).hom
            (r z s) (r zt s) hRes)

end HodgeAtoms.Stack
