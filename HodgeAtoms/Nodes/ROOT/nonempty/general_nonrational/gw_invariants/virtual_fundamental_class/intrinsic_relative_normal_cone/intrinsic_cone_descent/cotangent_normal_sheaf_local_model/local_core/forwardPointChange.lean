module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardOverSlice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardChangeArrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardBasePair

public section
open CategoryTheory AlgebraicGeometry Opposite Bicategory
open TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor.CoGrothendieck (map ι)
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack.CotangentLocal

universe w

set_option backward.isDefEq.respectTransparency false in
/-- The base arrows of two points of the pullbacks of `N` along two charts agree after a
change of charts, when each is read from the arrow of its point to the chart point. -/
theorem forwardPoint_change {U V W : Scheme.{0}} {N X : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom N X) (u : StackInGroupoids.Hom (schemeStack U) X)
    (v : StackInGroupoids.Hom (schemeStack V) X) (h : V ⟶ U)
    (cell : (show (schemeStack V).toSchPseudofunctor ⟶ X.toSchPseudofunctor from v) ≅
      schemeStackMap h ≫ u)
    {D : Type 1} [Category.{1} D] {M : Type w} [Category.{1} M]
    (n : N.toSchPseudofunctor.CoGrothendieck ⥤ M) (r : M ⥤ D)
    (base C : X.toSchPseudofunctor.CoGrothendieck ⥤ D) (j : base ≅ C)
    (hm : n ⋙ r = map π ⋙ base)
    (l : (twoFibreProductStack π u).toSchPseudofunctor.obj ⟨op W⟩)
    (y : (twoFibreProductStack π v).toSchPseudofunctor.obj ⟨op W⟩)
    (σ : l.snd ⟶ ((schemeStackMap h).app ⟨op W⟩).toFunctor.obj y.snd)
    (b₀ : (map (schemeStackMap h)).obj
        (⟨V, ⟨⟨𝟙 V⟩⟩⟩ : (schemeStack V).toSchPseudofunctor.CoGrothendieck) ⟶
      (⟨U, ⟨⟨𝟙 U⟩⟩⟩ : (schemeStack U).toSchPseudofunctor.CoGrothendieck))
    {A : r.obj (n.obj ⟨W, l.fst⟩) ⟶ C.obj ((map u).obj ⟨U, ⟨⟨𝟙 U⟩⟩⟩)}
    {A' : r.obj (n.obj ⟨W, y.fst⟩) ⟶ C.obj ((map v).obj ⟨V, ⟨⟨𝟙 V⟩⟩⟩)}
    (hA : ∀ f : (⟨W, l.snd⟩ : (schemeStack U).toSchPseudofunctor.CoGrothendieck) ⟶ ⟨U, ⟨⟨𝟙 U⟩⟩⟩,
      A = (eqToIso hm).hom.app ⟨W, l.fst⟩ ≫
        base.map ((ι X.toSchPseudofunctor W).map l.iso.hom ≫ (map u).map f) ≫ j.hom.app _)
    (hA' : ∀ f : (⟨W, y.snd⟩ : (schemeStack V).toSchPseudofunctor.CoGrothendieck) ⟶ ⟨V, ⟨⟨𝟙 V⟩⟩⟩,
      A' = (eqToIso hm).hom.app ⟨W, y.fst⟩ ≫
        base.map ((ι X.toSchPseudofunctor W).map y.iso.hom ≫ (map v).map f) ≫ j.hom.app _) :
    A = (eqToHom (Functor.congr_obj hm ⟨W, l.fst⟩) ≫
        base.map ((ι X.toSchPseudofunctor W).map (l.iso.hom ≫
          (u.app ⟨op W⟩).toFunctor.map σ ≫ (cell.inv.as.app ⟨op W⟩).toNatTrans.app y.snd ≫
            y.iso.inv)) ≫
        eqToHom (Functor.congr_obj hm ⟨W, y.fst⟩).symm) ≫
      A' ≫ C.map ((ι X.toSchPseudofunctor V).map
        ((cell.hom.as.app ⟨op V⟩).toNatTrans.app ⟨⟨𝟙 V⟩⟩) ≫ (map u).map b₀) := by
  obtain ⟨fV⟩ := exists_toUniversalPoint y.snd
  rw [hA' fV]
  refine (hA ((ι (schemeStack U).toSchPseudofunctor W).map σ ≫
    (map (schemeStackMap h)).map fV ≫ b₀)).trans ?_
  exact forwardBase_point j ((eqToIso hm).hom.app ⟨W, l.fst⟩) ((eqToIso hm).hom.app ⟨W, y.fst⟩)
    _ _ (forwardBase_transport hm (a := ⟨W, l.fst⟩) (a' := ⟨W, y.fst⟩) _) _ _ _
    (chartForward_changeArrow u v (schemeStackMap h) cell l.iso.hom y.iso σ _ fV b₀)

end HodgeAtoms.Stack.CotangentLocal
