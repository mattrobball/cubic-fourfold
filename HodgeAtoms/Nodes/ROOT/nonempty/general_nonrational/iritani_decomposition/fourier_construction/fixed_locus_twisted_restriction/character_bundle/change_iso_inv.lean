module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_change_group
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.induction.change_group.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_bundle.change_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_bundle.change_iso_f0
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_bundle.change_iso_f1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_bundle.change_iso_f2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_bundle.change_iso_f3
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_bundle.change_group_iso
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.mixed_torsor_canonical_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget.presentation_forget_iso
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
set_option quotPrecheck false in
local notation "U(" X "," A ")" => stackActionQuotientSliceStack T X A

theorem bigJFixed_characterBundleIso_trans_base {C : Type*} {D : Type*} [Category* C] [Category* D]
    {F G J : C ⥤ D} (i : F ≅ G) (j : G ≅ J) (H : D ⥤ Scheme) (y : C)
    (hi : ∃ e, H.map (i.hom.app y) = eqToHom e)
    (hj : ∃ e, H.map (j.hom.app y) = eqToHom e) :
    ∃ e, H.map ((i ≪≫ j).hom.app y) = eqToHom e := by
  obtain ⟨e, he⟩ := hi
  obtain ⟨f, hf⟩ := hj
  exact ⟨e.trans f, by rw [Iso.trans_hom, NatTrans.comp_app, H.map_comp, he, hf, eqToHom_trans]⟩

theorem bigJFixed_characterBundleIso_chain_base
    {B : Type*} {C : Type*} {D : Type*} {E : Type*} {J : Type*} {K : Type*}
    [Category* B] [Category* C] [Category* D] [Category* E] [Category* J] [Category* K]
    {F G : B ⥤ K} {a : B ⥤ C} {b : C ⥤ D} {c : D ⥤ K}
    {d : C ⥤ E} {e : E ⥤ K} {f : B ⥤ J} {g : J ⥤ E}
    (i : F ≅ (a ⋙ b) ⋙ c) (j : a ⋙ (b ⋙ c) ≅ a ⋙ (d ⋙ e))
    (k : (a ⋙ d) ⋙ e ≅ (f ⋙ g) ⋙ e) (l : f ⋙ (g ⋙ e) ≅ G)
    (H : K ⥤ Scheme)
    (hi : ∀ y, ∃ h, H.map (i.hom.app y) = eqToHom h)
    (hj : ∀ y, ∃ h, H.map (j.hom.app y) = eqToHom h)
    (hk : ∀ y, ∃ h, H.map (k.hom.app y) = eqToHom h)
    (hl : ∀ y, ∃ h, H.map (l.hom.app y) = eqToHom h) :
    ∃ u : F ≅ G, ∀ y, ∃ h, H.map (u.hom.app y) = eqToHom h := by
  refine ⟨i ≪≫ Functor.associator a b c ≪≫ j ≪≫
      (Functor.associator a d e).symm ≪≫ k ≪≫ Functor.associator f g e ≪≫ l, ?_⟩
  intro y
  refine bigJFixed_characterBundleIso_trans_base i _ H y (hi y) ?_
  refine bigJFixed_characterBundleIso_trans_base (Functor.associator a b c) _ H y
    ⟨rfl, H.map_id _⟩ ?_
  refine bigJFixed_characterBundleIso_trans_base j _ H y (hj y) ?_
  refine bigJFixed_characterBundleIso_trans_base (Functor.associator a d e).symm _ H y
    ⟨rfl, H.map_id _⟩ ?_
  refine bigJFixed_characterBundleIso_trans_base k _ H y (hk y) ?_
  exact bigJFixed_characterBundleIso_trans_base (Functor.associator f g e) l H y
    ⟨rfl, H.map_id _⟩ (hl y)

/-- Total-category identification of the classified torsors for a change of group map with the
descended presentation family. -/
theorem bigJFixed_characterBundleChangeIsoData (ρ : T ⟶ T) (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj T) U(X,A).val).action) :
    ∃ u : Pseudofunctor.CoGrothendieck.map
        ((stackActionQuotientChangeGroupMap T ρ X A c).left ≫
          (stackActionQuotientForget T X A).left) ⋙
        sliceExtensionTotalComparison (quotientSlice (T).X (Over.mk (𝟙 S))) ≅
      sliceExtensionTotalComparison
          (stackActionQuotientSlicePresentation T X (A.restrictGroup (yonedaGrp.map ρ))).1 ⋙
        Pseudofunctor.CoGrothendieck.map
          (torsorQuotientCoconeDescentMap ρ X (stackActionQuotientSliceStack T X A) A c) ⋙
        (stackActionQuotientSlicePresentation T X A).2.val.functor ⋙
        Pseudofunctor.CoGrothendieck.forget
          (((torsorTotalSpace T).op ⋙ coherentEquivariantMapsFunctor T A).toPseudofunctor.comp
            (𝟭 Cat.{1, 1}).toPseudofunctor'),
      ∀ y, ∃ h, (Pseudofunctor.CoGrothendieck.forget (quotientSlice (T).X (Over.mk (𝟙 S))) ⋙
        Over.forget S).map (u.hom.app y) = eqToHom h := by
  exact bigJFixed_characterBundleIso_chain_base
    (bigJFixed_characterBundleChangeIsoF0 ρ X A c)
    (bigJFixed_characterBundleChangeIsoF1 ρ X A c)
    (bigJFixed_characterBundleChangeIsoF2 ρ X A c)
    (bigJFixed_characterBundleChangeIsoF3 ρ X A c)
    (Pseudofunctor.CoGrothendieck.forget (quotientSlice (T).X (Over.mk (𝟙 S))) ⋙ Over.forget S)
    (bigJFixed_characterBundleChangeIsoF0_hom_base ρ X A c)
    (bigJFixed_characterBundleChangeIsoF1_hom_base ρ X A c)
    (bigJFixed_characterBundleChangeIsoF2_hom_base ρ X A c)
    (bigJFixed_characterBundleChangeIsoF3_hom_base ρ X A c)

/-- Total-category identification of the classified torsors for a change of group map with the
descended presentation family. -/
noncomputable def bigJFixed_characterBundleChangeIso (ρ : T ⟶ T) (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj T) U(X,A).val).action) :
    Pseudofunctor.CoGrothendieck.map
        ((stackActionQuotientChangeGroupMap T ρ X A c).left ≫
          (stackActionQuotientForget T X A).left) ⋙
        sliceExtensionTotalComparison (quotientSlice (T).X (Over.mk (𝟙 S))) ≅
      sliceExtensionTotalComparison
          (stackActionQuotientSlicePresentation T X (A.restrictGroup (yonedaGrp.map ρ))).1 ⋙
        Pseudofunctor.CoGrothendieck.map
          (torsorQuotientCoconeDescentMap ρ X (stackActionQuotientSliceStack T X A) A c) ⋙
        (stackActionQuotientSlicePresentation T X A).2.val.functor ⋙
        Pseudofunctor.CoGrothendieck.forget
          (((torsorTotalSpace T).op ⋙ coherentEquivariantMapsFunctor T A).toPseudofunctor.comp
            (𝟭 Cat.{1, 1}).toPseudofunctor') :=
  (bigJFixed_characterBundleChangeIsoData ρ X A c).choose

/-- The inverse change-of-group total identification maps on the base scheme to an `eqToHom`. -/
theorem bigJFixed_characterBundleChangeIso_inv_base (ρ : T ⟶ T) (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj T) U(X,A).val).action)
    (y : (stackActionQuotient T X (A.restrictGroup (yonedaGrp.map ρ))).X.toSchPseudofunctor.CoGrothendieck) :
    ∃ e, (Pseudofunctor.CoGrothendieck.forget (quotientSlice (T).X (Over.mk (𝟙 S))) ⋙
        Over.forget S).map ((bigJFixed_characterBundleChangeIso ρ X A c).inv.app y) =
      eqToHom e :=
  bigJFixed_characterBundleIso_inv_base_of_hom_base
    (bigJFixed_characterBundleChangeIso ρ X A c)
    (Pseudofunctor.CoGrothendieck.forget (quotientSlice (T).X (Over.mk (𝟙 S))) ⋙ Over.forget S) y
    ((bigJFixed_characterBundleChangeIsoData ρ X A c).choose_spec y)

end HodgeAtoms
