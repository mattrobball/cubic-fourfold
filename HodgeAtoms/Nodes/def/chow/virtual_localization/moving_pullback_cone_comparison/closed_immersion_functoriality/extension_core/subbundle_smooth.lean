module
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.subbundle_objects.api
public import HodgeAtoms.Nodes.def.stack_layer.smooth_from_lifts.objects
import HodgeAtoms.Nodes.def.stack_layer.smooth_from_lifts.finite_type
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.def.chow.eg_pair_pullbacks_bijective.bundle_over_field
import HodgeAtoms.Nodes.def.chow.bundle_space_rep_bridge
import HodgeAtoms.Nodes.def.stack_layer.representable_morphism_faithful
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.faithful_representable

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- A bundle morphism given in universal coordinates by a quotient with locally free
kernel is representable and smooth when the quotient is surjective on affine sections. -/
theorem coneSpecialization_subbundleSmooth {k : Type} [Field k]
    {W : StackOver (Spec (CommRingCat.of k))}
    (hW : IsSeparatedDMFiniteType W) {r c : ℕ}
    (Q U A : StackFiniteLocallyFreeModule W.X)
    (_G : AlgebraicVectorBundleTotalSpaceZeroSection W.X hW.1 c U)
    (V : AlgebraicVectorBundleTotalSpaceZeroSection W.X hW.1 (r + c) A)
    (D : AlgebraicVectorBundleTotalSpaceZeroSection W.X hW.1 r Q)
    (j : U.carrier ⟶ A.carrier) (p : A.carrier ⟶ Q.carrier)
    (h : j ≫ p = 0) (hs : Limits.IsLimit (Limits.KernelFork.ofι j h))
    (b : StackOver.Hom (bundleTotalSpace hW.1 V) (bundleTotalSpace hW.1 D))
    (hb : b.left.vcomp D.proj = V.proj)
    (hp : ∀ x, HEq (D.universal.1 (op ((map b.left).obj x)))
      (p.val.app (op ((map V.proj).obj x)) (V.universal.1 (op x))))
    (surj : ∀ x : W.X.toSchPseudofunctor.CoGrothendieck, IsAffine x.base →
      Function.Surjective (p.val.app (op x))) :
    IsRepresentableWith (HoldsViaSome @Smooth) b.left := by
  have hV : IsRepresentableWith (fun _ _ _ => True) V.proj := by
    refine ⟨V.total.isGroupoid, W.X.isGroupoid, fun T t => ?_⟩
    obtain ⟨R,-⟩ := bundle_spaceRep V.toBundleTotalGeography T t
    exact ⟨R,trivial⟩
  have hr : IsRepresentableWith (fun _ _ _ => True) b.left := by
    apply isRepresentableWith_of_faithful (F := V.total) (G := D.total) b.left
      V.total_is_dm D.total_is_dm.isAlgebraicStack
    intro T
    constructor
    intro x y f g e
    apply faithful_of_representable (X := V.total) (Y := W.X) hV f g
    rw [← hb]
    exact congrArg (fun m => (D.proj.app ⟨T⟩).toFunctor.map m) e
  obtain ⟨-, L, -, hL⟩ := (bundleTotalSpace_isSeparatedDMFiniteType_overBase W hW _ A V).2.2
  obtain ⟨-, N, -, hN⟩ := (bundleTotalSpace_isSeparatedDMFiniteType_overBase W hW _ Q D).2.2
  have : IsLocallyNoetherian N.U :=
    LocallyOfFiniteType.isLocallyNoetherian ((bundleTotalSpace hW.1 D).atlasStr N)
  refine isRepresentableWith_smooth_of_object_lifts (M := V.total) (B := D.total) b.left hr N
    (spaceRep_locallyOfFiniteType_of_smoothAtlas (M := bundleTotalSpace hW.1 V)
      (B := bundleTotalSpace hW.1 D) b.left (StackOver.Hom.str_app b) L hL N) ?_
  intro R' R φ hφ β _ d _ x f
  exact coneSpecialization_objectLift Q U A V D j p h hs b.left hb hp surj (Spec.map φ)
    (AlgebraicGeometry.IsClosedImmersion.spec_of_surjective φ hφ.2.2.2.2.1) x d f
end HodgeAtoms
