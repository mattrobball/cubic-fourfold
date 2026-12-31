module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.closed_substack_class.mem_of_class.derived
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.derived_class_maps.class_of_total

/-!
# Points of a closed substack through classes in the homology of a derived Picard stack
-/

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe t w

variable {S : Scheme.{0}} {F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1}}
  [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)] (site : StackBigFlatSite S F)
  {J : GrothendieckTopology (AsSmall.{1} F.CoGrothendieck)}
  (hJ : J = (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology)
  [HasSheafify J AddCommGrpCat.{1}]
  [∀ U, HasWeakSheafify (J.over U) (Type 1)] [∀ U, (J.over U).WEqualsLocallyBijective (Type 1)]
  {E : StackInGroupoids.{0}} (D : ClosedSubstack E)
  [HasDerivedCategory.{t} (Sheaf J AddCommGrpCat.{1})]

include site hJ in
/-- Let `M` be a full functor from the total category of `E` to that of the Picard stack of an object `P` of
the derived category of sheaves on the big flat site, over the underlying schemes. Let `n` be a family of
points of a closed substack of `E` over schemes, let `N` be objects isomorphic to their images under `M`, and let `y` be a
point of `E` which, if it lies in the closed substack, is flat locally isomorphic to a member of the family.
Then `y` lies in the closed substack if and only if flat locally the class of the image of `y` is the class of
some member of the family, up to an isomorphism of the underlying points of the site. -/
theorem ClosedSubstack.prop_iff_exists_derivedPicardStackClass_eq
    (P : DerivedCategory (Sheaf J AddCommGrpCat.{1}))
    {Pic : Pseudofunctor (LocallyDiscrete (AsSmall.{1} F.CoGrothendieck)ᵒᵖ) Cat}
    (hP : Pic = (PicardStackDiagram.ofArrow J
      ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{1})
        (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J AddCommGrpCat.{1})).toPreadditive)).obj
          (DerivedCategory.Q.objPreimage P))).diagram)
    (M : E.toSchPseudofunctor.CoGrothendieck ⥤ Pic.CoGrothendieck) [M.Full]
    (hM : M ⋙ Pseudofunctor.CoGrothendieck.forget _ ⋙ AsSmall.down ⋙
        Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget S ≅
      Pseudofunctor.CoGrothendieck.forget E.toSchPseudofunctor)
    {I : Scheme.{0} → Type w} (n : ∀ T, I T → E.toSchPseudofunctor.obj ⟨op T⟩)
    (hn : ∀ T i, D.objects.prop ⟨op T⟩ (n T i))
    (N : ∀ T, I T → Pic.CoGrothendieck) (κ : ∀ T i, Nonempty (M.obj ⟨T, n T i⟩ ≅ N T i))
    {T : Scheme.{0}} (y : E.toSchPseudofunctor.obj ⟨op T⟩)
    (hcov : D.objects.prop ⟨op T⟩ y → ∃ R ∈ Scheme.fppfTopology T, ∀ ⦃T' : Scheme.{0}⦄ (f : T' ⟶ T),
      R f → ∃ i, Nonempty (n T' i ≅ (E.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj y)) :
    D.objects.prop ⟨op T⟩ y ↔ ∃ R ∈ Scheme.fppfTopology T, ∀ ⦃T' : Scheme.{0}⦄ (f : T' ⟶ T), R f →
      let y' : E.toSchPseudofunctor.CoGrothendieck :=
        ⟨T', (E.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj y⟩
      ∃ (i : I T') (ρ : (N T' i).base ≅ (M.obj y').base),
        derivedPicardStackClass P hP (N T' i).base (N T' i).fiber =
          ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{1}) 1).obj P).obj.map ρ.hom.op
            (derivedPicardStackClass P hP (M.obj y').base (M.obj y').fiber) := by
  refine ⟨fun hy => ?_, fun ⟨R, hR, h⟩ => D.prop_of_fppf_sieve y R hR fun T' f hf => ?_⟩
  · obtain ⟨R, hR, h⟩ := hcov hy
    refine ⟨R, hR, fun T' f hf => ?_⟩
    obtain ⟨i, ⟨j⟩⟩ := h f hf
    obtain ⟨κ⟩ := κ T' i
    let k := κ.symm ≪≫ M.mapIso ((Pseudofunctor.CoGrothendieck.ι E.toSchPseudofunctor T').mapIso j)
    exact ⟨i, (Pseudofunctor.CoGrothendieck.forget Pic).mapIso k, derivedPicardStackClass_of_hom P hP k.hom⟩
  · obtain ⟨i, ρ, hρ⟩ := h f hf
    let y' : E.toSchPseudofunctor.CoGrothendieck := ⟨T', (E.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj y⟩
    obtain ⟨κ⟩ := κ T' i
    have h₁ := derivedPicardStackClass_of_hom P hP κ.inv
    let H := ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{1}) 1).obj P).obj
    have comp : ∀ {a b c : (AsSmall.{1} F.CoGrothendieck)} (α : a ⟶ b) (β : b ⟶ c) (s : H.obj (op c)),
        H.map (α ≫ β).op s = H.map α.op (H.map β.op s) := fun α β s =>
      ConcreteCategory.congr_hom (H.map_comp β.op α.op) s
    have h₂ : derivedPicardStackClass P hP (M.obj y').base (M.obj y').fiber =
        H.map ρ.inv.op (derivedPicardStackClass P hP (N T' i).base (N T' i).fiber) := by
      refine Eq.trans ?_ (congrArg (H.map ρ.inv.op) hρ).symm
      refine Eq.trans ?_ (comp ρ.inv ρ.hom _)
      rw [ρ.inv_hom_id]
      exact (ConcreteCategory.congr_hom (H.map_id _) _).symm
    refine D.prop_of_derivedPicardStackClass_eq site hJ P hP M hM y' ⟨T', n T' i⟩ (ρ.inv ≫ κ.inv.base) ?_ (hn T' i)
    exact h₂.trans ((congrArg (H.map ρ.inv.op) h₁).trans (comp _ _ _).symm)

end HodgeAtoms.Stack
