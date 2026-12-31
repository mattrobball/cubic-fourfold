module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlas.component.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasGeneric

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Cones CategoricalPullback
open CategoryTheory.Pseudofunctor.CoGrothendieck
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient


attribute [local instance] CategoryTheory.uliftCategory

namespace ConeQuotientSetup

attribute [local instance] instLocalSmallBridge

variable {X : Scheme.{0}} (S : ConeQuotientSetup X)

lemma atlas_zero_factor (T : Over X) (cOver : T ⟶ S.H)
    (N G : S.Z.X.toSchPseudofunctor.obj ⟨op T.left⟩ ⥤ S.Z.X.toSchPseudofunctor.obj ⟨op T.left⟩)
    (κ : S.fibFunctor T ⋙ N ≅ S.scaleQ T 0 ⋙ S.fibFunctor T)
    (ζ : N ⟶ G)
    (e : (S.fibFunctor T).obj (S.zeroQuotObj T) =
      G.obj ((S.fibFunctor T).obj (S.trivialQuotObj T cOver)))
    (hζ : ζ.app ((S.fibFunctor T).obj (S.trivialQuotObj T cOver)) =
      κ.hom.app (S.trivialQuotObj T cOver) ≫
        (S.fibFunctor T).map ((S.scaleQZeroIso T).hom.app (S.trivialQuotObj T cOver)) ≫ eqToHom e)
    {a w : S.Z.X.toSchPseudofunctor.obj ⟨op T.left⟩}
    (ha : (S.fibFunctor T).obj (S.trivialQuotObj T cOver) = a)
    (hw : w = (S.fibFunctor T).obj (S.trivialQuotObj T (S.scalePt T 0 cOver)))
    (θ : w ⟶ N.obj a)
    (hθ : θ = eqToHom hw ≫ (S.fibFunctor T).map (S.trivialQuotObjScaleIso T 0 cOver).inv ≫
      κ.inv.app (S.trivialQuotObj T cOver) ≫ N.map (eqToHom ha)) (h : w = G.obj a) :
    θ ≫ ζ.app a = eqToHom h :=
  zero_clause_gen (S.fibFunctor T) N G (S.scaleQ T 0) κ ζ (S.trivialQuotObj T cOver)
    (S.trivialQuotObj T (S.scalePt T 0 cOver)) (S.zeroQuotObj T)
    (S.trivialQuotObjScaleIso T 0 cOver) ((S.scaleQZeroIso T).hom.app (S.trivialQuotObj T cOver))
    e hζ (congrArg (S.trivialQuotObj T) (S.scale_zero T cOver).symm)
    (S.trivialQuotObjScaleIso_zero T cOver) ha hw θ hθ h

end ConeQuotientSetup

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
