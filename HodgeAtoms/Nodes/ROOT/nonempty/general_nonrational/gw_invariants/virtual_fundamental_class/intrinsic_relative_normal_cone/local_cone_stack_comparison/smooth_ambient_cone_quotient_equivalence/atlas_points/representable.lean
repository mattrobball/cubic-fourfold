module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasMap
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import TauCeti.AlgebraicGeometry.GroupScheme.Torsor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientFibre.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionTrivialization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.atlas_points.equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.atlas_points.objects.natural.api

public noncomputable section



open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Cones CategoricalPullback
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry MonObj

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

attribute [local instance] CategoryTheory.uliftCategory

namespace ConeQuotientSetup

variable {X : Scheme.{0}} (S : ConeQuotientSetup X)


attribute [local instance] Q_locallySmall

/-- Given `T : Scheme.{0}` and `t : schemeStack T ⟶ S.Z.X`, represent the 2-fibre product
`schemeStack S.H.left ×_{S.Z.X} schemeStack T` by a scheme `Y : Over T` with `Smooth Y.hom`
and `Surjective Y.hom`. -/
theorem atlas_exists_spaceRep (T : Scheme.{0})
    (t : (schemeStack T).toSchPseudofunctor ⟶ S.Z.X.toSchPseudofunctor) :
    ∃ (Y : Over T) (R : SpaceRep S.atlasTrans t),
      Smooth Y.hom ∧ Surjective Y.hom ∧
      ∃ hSpace : R.space = yoneda.obj Y.left,
        eqToHom hSpace.symm ≫ R.toBase = yoneda.map Y.hom := by
  let J := Scheme.fppfTopology.over X
  let z₀ : (totalProj S.Q₀).Fiber T := (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩
  have hz₀ : z₀ = (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩ := rfl
  let g : T ⟶ X := S.fiberBase z₀
  let T₀ : Over X := Over.mk g
  let x : S.Q.obj ⟨op T₀⟩ := S.fiberObj z₀
  have hSmoothG : Smooth (S.pullbackEGrp g).X.hom := S.pullbackEGrp_smooth g
  let P_T := S.transportTorsorToOver g x.obj.torsor
  have : IsAffineHom (S.pullbackEGrp g).X.hom := S.pullbackEGrp_isAffineHom g
  obtain ⟨Y, hModY, hTorY, _hAffY, ⟨eY⟩⟩ :=
    TauCeti.GroupScheme.exists_isTorsor_nonempty_toTorsor_iso (G := S.pullbackEGrp g) P_T
  have hSurjY : Surjective Y.hom := TauCeti.GroupScheme.surjective_of_isTorsor hTorY
  have hSmoothY : Smooth Y.hom := by
    have : IsZariskiLocalAtTarget @Smooth.{0} :=
      HasRingHomProperty.instIsZariskiLocalAtTarget @Smooth.{0} (Q := @RingHom.Smooth)
    have := MorphismProperty.descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation @Smooth.{0}
    exact MorphismProperty.of_isTorsor @Smooth hSmoothG hTorY
  -- Extract the cone lift function from `x.property`
  have hxFac : NormalConeFactors J S.A S.B S.δ (yoneda.obj S.H) S.jB T₀ x.obj :=
    (normalConeObjectProperty_prop J S.A S.B S.δ (yoneda.obj S.H) S.jB ⟨op T₀⟩ x.obj).mp x.property
  rcases hxFac with ⟨lift, hfac, hliftNat⟩

  have hgeq : g = SliceExtension.g (F := S.Q₀) z₀ := S.fiberBase_eq_g z₀
  let E := S.equivF t z₀ hz₀ g x (S.fiber_mk_eta z₀) hTorY eY lift hfac
  have hE := S.equivF_obj t z₀ hz₀ g x (S.fiber_mk_eta z₀) hTorY eY lift hfac
  have hNat {b b' : Scheme.{0}} (f : b' ⟶ b) (y : b ⟶ Y.left) := S.objOfY_naturality t z₀ hz₀ g x (S.fiber_mk_eta z₀) hTorY eY lift hfac hliftNat f y
  let R : SpaceRep S.atlasTrans t := {
    space := yoneda.obj Y.left
    isAlgebraicSpace := IsAlgebraicSpace.yoneda_obj Y.left
    equiv := E
    isEquivalence := S.equivF_isEquivalence t z₀ hz₀ g hgeq x (S.fiber_mk_eta z₀) hTorY eY lift hfac
    naturality := fun {b b'} f => NatIso.ofComponents
      (fun y => by
        let z := ((Pseudofunctor.ofPresheaf.{1} (yoneda.obj Y.left)).map f.toLoc).toFunctor.obj y
        have ha : z.down.as = f.unop ≫ y.down.as := rfl
        have hy := hE b' z
        rw [ha] at hy
        exact eqToIso (hy.trans ((hNat f.unop y.down.as).trans
          (congrArg (TauCeti.Stack.twoFiberProduct.map S.atlasTrans t f).obj (hE b y).symm))))
      (fun {y₁ y₂} φ => by
        apply CategoricalPullback.hom_ext
        · exact schemeStack_hom_subsingleton ⟨b'⟩ _ _ _ _
        · exact schemeStack_hom_subsingleton ⟨b'⟩ _ _ _ _) }
  refine ⟨Y, R, hSmoothY, hSurjY, rfl, ?_⟩
  ext b y
  change R.toBase.app b y = y ≫ Y.hom
  rw [SpaceRep.toBase_app]
  let z : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj Y.left)).obj ⟨b⟩ := ⟨⟨y⟩⟩
  obtain ⟨_, ho⟩ := S.objOfY_spec t z₀ hz₀ g x (S.fiber_mk_eta z₀) hTorY eY lift hfac z.down.as
  exact congrArg (fun o : CategoricalPullback (S.atlasTrans.app ⟨b⟩).toFunctor
      (t.app ⟨b⟩).toFunctor => o.snd.down.as) ((hE b z).trans ho)

end ConeQuotientSetup
end HodgeAtoms.Stack.SmoothAmbientConeQuotient
