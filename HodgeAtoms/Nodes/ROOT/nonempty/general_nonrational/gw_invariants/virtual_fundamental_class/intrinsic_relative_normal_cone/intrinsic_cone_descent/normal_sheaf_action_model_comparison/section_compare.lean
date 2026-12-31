module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.native_identity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.section_objects
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open Pseudofunctor.CoGrothendieck (map)
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false in
local notation "RingOnSchemes(" B ")" =>
  (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf B)).obj

/-- Moving a comparison along a native arrow over an equality does not change its flattened value up to transport. -/
theorem normalNativeSectionCompare {Base : Scheme.{0}}
    {F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {P : Pseudofunctor (LocallyDiscrete F.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology F.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget F).op ⋙ RingOnSchemes(Base))}
    (L : StructureSheafLinearPicardStack J ⟨_, hR⟩ P)
    (a b : (TauCeti.Stack.twoFiberProduct.{2,1,0,1}
      (scalarProdSnd (RingOnSchemes(Base)) F) (totalStackProj P)).CoGrothendieck)
    (u : a ⟶ b) :
    let T := totalStackComparison P
    let Q := map (TauCeti.Stack.twoFiberProduct.snd.{2,1,0,1}
      (scalarProdSnd (RingOnSchemes(Base)) F) (totalStackProj P))
    let A := map (nativeScalarAction L)
    ∀ (e : Q.obj a = Q.obj b), Q.map u = eqToHom e →
      HEq a.fiber.fst.1.as.down b.fiber.fst.1.as.down →
      ∀ {x : (totalStack P).CoGrothendieck} (g : x ⟶ A.obj a),
        HEq (T.map g ≫ T.map (A.map u)) (T.map g) := by
  intro T Q A e h he x g
  have d : T.obj (A.obj a) = T.obj (A.obj b) :=
    (normalNativeScaledObject L a (T.obj (Q.obj b)) b.fiber.fst.1.as
      (congrArg T.obj e) he).2
  have v : T.map (A.map u) = eqToHom d := normalNativeScaledEqToHom L u e h d
  rw [v]
  have aux {x y z : P.CoGrothendieck} (f : x ⟶ y) (i : y = z) :
      HEq (f ≫ eqToHom i) f := by subst z; simp
  exact aux _ _

end HodgeAtoms.Stack
