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

lemma atlas_natural_point {T T' : Over X} (f : T' ⟶ T) (s : T ⟶ S.H)
    (y' : S.Q.obj ⟨op T'⟩) (h : y' = S.trivialQuotObj T' (f ≫ s))
    (z : (schemeStack S.H.left).toSchPseudofunctor.obj ⟨op T.left⟩) (hz : z = ⟨⟨s.left⟩⟩)
    {m : (schemeStack S.H.left).toSchPseudofunctor.obj ⟨op T'.left⟩}
    (p : m ⟶ ((schemeStack S.H.left).toSchPseudofunctor.map f.left.op.toLoc).toFunctor.obj z)
    (hm : (S.atlasTrans.app ⟨op T'.left⟩).toFunctor.obj m = (S.fibFunctor T').obj y')
    (e : (S.fibFunctor T').obj ((S.Q.map f.op.toLoc).toFunctor.obj (S.trivialQuotObj T s)) =
      (S.Z.X.toSchPseudofunctor.map f.left.op.toLoc).toFunctor.obj
        ((S.atlasTrans.app ⟨op T.left⟩).toFunctor.obj z))
    :
    (S.atlasTrans.app ⟨op T'.left⟩).toFunctor.map p ≫
        (S.atlasTrans.naturality f.left.op.toLoc).hom.toNatTrans.app z =
      eqToHom hm ≫ (S.fibFunctor T').map (eqToHom h ≫ (S.trivialQuotObjPullIso f s).inv) ≫
        eqToHom e := by
  subst hz
  have h₁' : (S.fibFunctor T').obj (S.trivialQuotObj T' (f ≫ s)) =
      (S.atlasTrans.app ⟨op T'.left⟩).toFunctor.obj
        (((schemeStack S.H.left).toSchPseudofunctor.map f.left.op.toLoc).toFunctor.obj
          ⟨⟨s.left⟩⟩) :=
    S.atlasTrans_objOver' T' (f ≫ s) (f.left ≫ s.left) rfl
  have hn' := S.atlasTrans_naturalityOver f s s.left rfl h₁' e
  have e' : (S.atlasTrans.naturality f.left.op.toLoc).hom.toNatTrans.app
        (show (schemeStack S.H.left).toSchPseudofunctor.obj ⟨op T.left⟩ from ⟨⟨s.left⟩⟩) =
      eqToHom h₁'.symm ≫ (S.fibFunctor T').map (S.trivialQuotObjPullIso f s).inv ≫
        eqToHom e := by
    rw [← hn', eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [e', map_point_hom, (S.fibFunctor T').map_comp, eqToHom_map]
  simp only [Category.assoc, eqToHom_trans_assoc]

end ConeQuotientSetup

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
