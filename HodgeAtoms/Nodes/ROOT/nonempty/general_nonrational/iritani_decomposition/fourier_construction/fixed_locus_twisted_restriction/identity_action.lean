module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.label_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_trivial
public import HodgeAtoms.Nodes.Concepts.fixed_component_localization_inclusion

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
namespace HodgeAtoms
local notation "M" => Pseudofunctor.CoGrothendieck.map
set_option quotPrecheck false

/-- Remove the identity restriction of a group action while retaining
both the fixing and the exact composite with the labelled cocone. -/
theorem bigJFixed_restrict_identity {S : Scheme.{0}} (H : Grp (Over S))
    (X Y Z : FppfSliceStack S) (B : CoherentGroupPresheafAction (yonedaGrp.obj H) Y.val)
    (c : B.action ⟶ (trivialCoherentAction (yonedaGrp.obj H) Z.val).action)
    (α : (trivialCoherentAction (yonedaGrp.obj H) X.val).action ⟶
      (B.restrictGroup (yonedaGrp.map (𝟙 H))).action) :
    ∃ a : (trivialCoherentAction (yonedaGrp.obj H) X.val).action ⟶ B.action,
      HEq a α ∧ Nonempty (a ≫ c ≅
        α ≫ (CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map (𝟙 H)) (A := B)
          (A' := trivialCoherentAction (yonedaGrp.obj H) Z.val) c ≫
          eqToHom (congrArg CoherentGroupPresheafAction.action
            (trivialCoherentAction_restrictGroup (yonedaGrp.map (𝟙 H)) Z.val)))) := by
  let C := trivialCoherentAction (yonedaGrp.obj H) Z.val
  have aux (B' : CoherentGroupPresheafAction (yonedaGrp.obj H) Y.val)
      (C' : CoherentGroupPresheafAction (yonedaGrp.obj H) Z.val) (hb : B' = B) (hc : C' = C)
      (b : B'.action ⟶ C'.action) (he : HEq b c)
      (t : (trivialCoherentAction (yonedaGrp.obj H) X.val).action ⟶ B'.action) :
      ∃ a : (trivialCoherentAction (yonedaGrp.obj H) X.val).action ⟶ B.action,
        HEq a t ∧ Nonempty (a ≫ c ≅ t ≫ (b ≫ eqToHom (congrArg CoherentGroupPresheafAction.action hc))) := by
    subst B' C'
    have h : b = c := eq_of_heq he
    subst b
    exact ⟨t,HEq.rfl,⟨Bicategory.whiskerLeftIso t (ρ_ c).symm⟩⟩
  exact aux _ _ (B.restrictGroup_yonedaGrp_id H)
    (trivialCoherentAction_restrictGroup (yonedaGrp.map (𝟙 H)) Z.val) _
    (restrictGroupHom_yonedaGrp_id_heq H (A := B) (A' := C) c) α

section
variable {S : Scheme.{0}} (H : Grp (Over S)) [IsAffineHom H.X.hom] [Flat H.X.hom]
    [LocallyOfFinitePresentation H.X.hom] (X Y : FppfSliceStack S)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj H) Y.val)
local notation "π" => (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj H))).toPseudofunctor
local notation "A" => trivialCoherentAction (yonedaGrp.obj H) X.val
local notation "P" => stackActionQuotientSlicePresentation H X A
local notation "Q" => stackActionQuotientSlicePresentation H Y (B.restrictGroup (yonedaGrp.map (𝟙 H)))
local notation "D" => (Over.forget S).op.toPseudofunctor
local notation "R" => B.restrictGroup (yonedaGrp.map (𝟙 H))

set_option backward.isDefEq.respectTransparency false in
/-- For restriction through the identity, recover the original cocone
and fixing without a transport on the target stack. -/
theorem bigJFixed_identity_action (α : (A).action ⟶ (R).action)
    {desc : _} (hp : IsTorsorQuotientCoconeEvaluation (𝟙 H) X X A (𝟙 _) desc)
    (Z : StackInGroupoids.{0}) (hZ : (∀ U : (Over S)ᵒᵖ,
      IsGroupoid (((D).comp Z.toSchPseudofunctor).obj ⟨U⟩)) ∧
      ((D).comp Z.toSchPseudofunctor).IsStack (Scheme.fppfTopology.over S))
    (c : B.action ⟶ (π).comp ((D).comp Z.toSchPseudofunctor))
    (d : (Q).1 ⟶ (D).comp Z.toSchPseudofunctor)
    (hd : IsTorsorQuotientCoconeEvaluation (𝟙 H) Y ⟨_,hZ⟩ B c d)
    {k : (Q).1 ⟶ (D).comp (sliceExtension (Q).1)}
    (hk : IsSliceInclusion.{1,0,0,1} (Q).1 k)
    (b : sliceExtension (Q).1 ⟶ Z.toSchPseudofunctor) (e : k ≫ (D).whiskerLeft b ≅ d)
    (L : StackFiniteLocallyFreeModule Z)
    (h : ∀ (z : (stackActionQuotient H X A).X.toSchPseudofunctor.CoGrothendieck)
      (a : z ⟶ z), a.base = 𝟙 z.base →
        (M (trivialActionQuotientProjection H X desc hp).left).map a = 𝟙 _ →
          ∀ s, L.carrier.val.map ((M b).map
            ((M (stackActionQuotientMap H X Y A R α).left).map a)).op s = s)
    : ∃ a : (A).action ⟶ B.action, HEq a α ∧ ∀ (U : Over S) (x : X.val.obj ⟨op U⟩) (g : U ⟶ H.X),
    ∀ s, L.carrier.val.map (bigJFixed_label_loop U x g (a ≫ c)).op s = s := by
  let W : FppfSliceStack S := ⟨_,hZ⟩
  obtain ⟨a,ha,⟨i⟩⟩ := bigJFixed_restrict_identity H X Y W B c α
  refine ⟨a,ha,?_⟩
  intro U x g
  have hd' := (IsTorsorQuotientCoconeEvaluation.iff_restrictGroup (𝟙 H) Y W B c d).mp hd
  have ht := bigJFixed_label_action H X Y R α hp Z hZ _ d hd' hk b e L h U x g
  obtain ⟨m,_,hm⟩ := bigJFixed_label_iso (Y := Z.toSchPseudofunctor) U x i.symm
  exact bigJFixed_label_transport L m _ _ (hm g) ht
end

/-- Transport the scalar test through an absolute descent, on precisely
the arrows in the kernel of the fixed projection. -/
theorem bigJFixed_marked_kernel {P Q R Z : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom P R) (q : StackInGroupoids.Hom P Q)
    (b : StackInGroupoids.Hom Q Z)
    (L : StackFiniteLocallyFreeModule Q) (N : StackFiniteLocallyFreeModule Z)
    (hb : ∀ (z : Q.toSchPseudofunctor.CoGrothendieck) (a : z ⟶ z) (ha : a.base = 𝟙 z.base),
      bigJFixed_scalar_action L a ha 1 → ∀ s, N.carrier.val.map ((M b).map a).op s = s)
    (h : ∀ (z : P.toSchPseudofunctor.CoGrothendieck) (a : z ⟶ z) (ha : a.base = 𝟙 z.base),
      (M p).map a = 𝟙 _ → bigJFixed_scalar_action L ((M q).map a) ha 1) :
    ∀ (z : P.toSchPseudofunctor.CoGrothendieck) (a : z ⟶ z), a.base = 𝟙 z.base →
      (M p).map a = 𝟙 _ → ∀ s, N.carrier.val.map ((M b).map ((M q).map a)).op s = s :=
  fun z t ht ht' => hb _ _ ht (h z t ht ht')

end HodgeAtoms
