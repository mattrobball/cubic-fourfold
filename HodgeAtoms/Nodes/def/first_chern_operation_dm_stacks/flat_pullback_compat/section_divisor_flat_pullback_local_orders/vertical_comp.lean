module

public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernNormalizedDivisor
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.rationalSectionPullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.wholeIntegralClosedSubstack
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.section_divisor_pullback_generically_finite.coeff_q_pullback_compat
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_map_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_reduced_image_representable.representation_finite.representation_finite_transport.sup_fully_faithful

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local irreducible] inducedEtaleRingedToposMorphism inducedEtaleGeometricMorphism
  structureSheafCommRing rationalSectionPullback

theorem cancel_fullyFaithful_iso
    {A B C : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (f g : A ⟶ B) (ι : B ⟶ C)
    (hff : ∀ S : LocallyDiscrete Scheme.{u}ᵒᵖ, (ι.app S).toFunctor.FullyFaithful)
    (α : f ≫ ι ≅ g ≫ ι) :
    Nonempty (f ≅ g) := by
  let isoAt (S : LocallyDiscrete Scheme.{u}ᵒᵖ) :
      ((f.app S).toFunctor ⋙ (ι.app S).toFunctor) ≅
        ((g.app S).toFunctor ⋙ (ι.app S).toFunctor) :=
    { hom := (α.hom.as.app S).toNatTrans
      inv := (α.inv.as.app S).toNatTrans
      hom_inv_id := congrArg (fun ξ => (ξ.as.app S).toNatTrans) α.hom_inv_id
      inv_hom_id := congrArg (fun ξ => (ξ.as.app S).toNatTrans) α.inv_hom_id }
  let liftHom (S : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : (A.obj S)) :
      (f.app S).toFunctor.obj x ⟶ (g.app S).toFunctor.obj x :=
    (hff S).preimage ((isoAt S).hom.app x)
  let liftInv (S : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : (A.obj S)) :
      (g.app S).toFunctor.obj x ⟶ (f.app S).toFunctor.obj x :=
    (hff S).preimage ((isoAt S).inv.app x)
  refine ⟨Pseudofunctor.StrongTrans.isoMk
    (fun S =>
      { hom :=
          { toNatTrans :=
              { app := liftHom S
                naturality := fun {x y} u => (hff S).map_injective (by
                  rw [(ι.app S).toFunctor.map_comp, (ι.app S).toFunctor.map_comp,
                    (hff S).map_preimage, (hff S).map_preimage]
                  exact (isoAt S).hom.naturality u) } }
        inv :=
          { toNatTrans :=
              { app := liftInv S
                naturality := fun {x y} u => (hff S).map_injective (by
                  rw [(ι.app S).toFunctor.map_comp, (ι.app S).toFunctor.map_comp,
                    (hff S).map_preimage, (hff S).map_preimage]
                  exact (isoAt S).inv.naturality u) } }
        hom_inv_id := by
          ext x
          apply (hff S).map_injective
          change (ι.app S).toFunctor.map (liftHom S x ≫ liftInv S x) =
            (ι.app S).toFunctor.map (𝟙 _)
          rw [(ι.app S).toFunctor.map_comp, (hff S).map_preimage,
            (hff S).map_preimage, (ι.app S).toFunctor.map_id]
          exact (isoAt S).hom_inv_id_app x
        inv_hom_id := by
          ext x
          apply (hff S).map_injective
          change (ι.app S).toFunctor.map (liftInv S x ≫ liftHom S x) =
            (ι.app S).toFunctor.map (𝟙 _)
          rw [(ι.app S).toFunctor.map_comp, (hff S).map_preimage,
            (hff S).map_preimage, (ι.app S).toFunctor.map_id]
          exact (isoAt S).inv_hom_id_app x })
    (fun {S T} u => by
      ext x
      apply (hff T).map_injective
      change (ι.app T).toFunctor.map
          (liftHom T ((A.map u).toFunctor.obj x) ≫ (g.naturality u).hom.toNatTrans.app x) =
        (ι.app T).toFunctor.map
          ((f.naturality u).hom.toNatTrans.app x ≫
            (B.map u).toFunctor.map (liftHom S x))
      rw [(ι.app T).toFunctor.map_comp, (ι.app T).toFunctor.map_comp,
        (hff T).map_preimage]
      have hnat_ι := (ι.naturality u).hom.toNatTrans.naturality (liftHom S x)
      change (ι.app T).toFunctor.map ((B.map u).toFunctor.map (liftHom S x)) ≫
          (ι.naturality u).hom.toNatTrans.app ((g.app S).toFunctor.obj x) =
        (ι.naturality u).hom.toNatTrans.app ((f.app S).toFunctor.obj x) ≫
          (C.map u).toFunctor.map ((ι.app S).toFunctor.map (liftHom S x)) at hnat_ι
      rw [(hff S).map_preimage] at hnat_ι
      have h3 : (ι.app T).toFunctor.map ((B.map u).toFunctor.map (liftHom S x)) =
          (ι.naturality u).hom.toNatTrans.app ((f.app S).toFunctor.obj x) ≫
            (C.map u).toFunctor.map ((isoAt S).hom.app x) ≫
            (ι.naturality u).inv.toNatTrans.app ((g.app S).toFunctor.obj x) := by
        have := congrArg (fun k => k ≫ (ι.naturality u).inv.toNatTrans.app _) hnat_ι
        simpa [Category.assoc] using this
      rw [h3]
      have hnat0 := congrArg (fun τ => τ.toNatTrans.app x) (α.hom.as.naturality u)
      have hL : (A.map u ◁ α.hom.as.app T ≫ ((g ≫ ι).naturality u).hom).toNatTrans.app x =
          (isoAt T).hom.app ((A.map u).toFunctor.obj x) ≫
            (ι.app T).toFunctor.map ((g.naturality u).hom.toNatTrans.app x) ≫
            (ι.naturality u).hom.toNatTrans.app ((g.app S).toFunctor.obj x) := by
        rw [Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom]
        dsimp only [CategoryTheory.Bicategory.associator, CategoryTheory.Bicategory.whiskerLeft,
          CategoryTheory.Bicategory.whiskerRight, Pseudofunctor.StrongTrans.comp_app]
        change (α.hom.as.app T).toNatTrans.app ((A.map u).toFunctor.obj x) ≫
            (𝟙 _ ≫ (ι.app T).toFunctor.map ((g.naturality u).hom.toNatTrans.app x) ≫
              𝟙 _ ≫ (ι.naturality u).hom.toNatTrans.app ((g.app S).toFunctor.obj x) ≫ 𝟙 _) = _
        simp only [Category.id_comp, Category.comp_id]
        rfl
      have hR : (((f ≫ ι).naturality u).hom ≫ α.hom.as.app S ▷ C.map u).toNatTrans.app x =
          (ι.app T).toFunctor.map ((f.naturality u).hom.toNatTrans.app x) ≫
            (ι.naturality u).hom.toNatTrans.app ((f.app S).toFunctor.obj x) ≫
            (C.map u).toFunctor.map ((isoAt S).hom.app x) := by
        rw [Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom]
        dsimp only [CategoryTheory.Bicategory.associator, CategoryTheory.Bicategory.whiskerLeft,
          CategoryTheory.Bicategory.whiskerRight, Pseudofunctor.StrongTrans.comp_app]
        change (𝟙 _ ≫ (ι.app T).toFunctor.map ((f.naturality u).hom.toNatTrans.app x) ≫
              𝟙 _ ≫ (ι.naturality u).hom.toNatTrans.app ((f.app S).toFunctor.obj x) ≫ 𝟙 _) ≫
            (C.map u).toFunctor.map ((α.hom.as.app S).toNatTrans.app x) = _
        simp only [Category.id_comp, Category.comp_id, Category.assoc]
        rfl
      have hnat' : (isoAt T).hom.app ((A.map u).toFunctor.obj x) ≫
            (ι.app T).toFunctor.map ((g.naturality u).hom.toNatTrans.app x) ≫
            (ι.naturality u).hom.toNatTrans.app ((g.app S).toFunctor.obj x) =
          (ι.app T).toFunctor.map ((f.naturality u).hom.toNatTrans.app x) ≫
            (ι.naturality u).hom.toNatTrans.app ((f.app S).toFunctor.obj x) ≫
            (C.map u).toFunctor.map ((isoAt S).hom.app x) :=
        hL.symm.trans (hnat0.trans hR)
      have hnat'' := congrArg (fun k => k ≫ (ι.naturality u).inv.toNatTrans.app _) hnat'
      simpa [isoAt, Category.assoc] using hnat'')⟩



/-- The square `N.nu =φZ=> q =ν.nu=>` over `W` (maps `N.source ⟶ W.toStack`), obtained by
cancelling the closed inclusion `W ⟶ Y` from `hgNorm` and `hcomm`. -/
theorem nonempty_iso_nu_comp_comp
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    {X Y : StackOver B} (W : IntegralClosedSubstack Y) (Z : IntegralClosedSubstack X)
    (ν : normalizationDatum Y W) (N : normalizationDatum X Z)
    (g : StackOver.Hom X Y)
    (φZ : StackOver.Hom (Z.W.toStackOver X) (W.W.toStackOver Y))
    (gNorm : StackOver.Hom N.source (ν.sourceWhole.W.toStackOver ν.source))
    (hgNorm : Nonempty
      ((gNorm.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left ≫
          ν.nu.left ≫ (ClosedSubstack.inclusionOver Y W.W).left :
          N.source.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅
        N.nu.left ≫ (ClosedSubstack.inclusionOver X Z.W).left ≫ g.left))
    (hcomm : Nonempty
      (((show Z.W.toStack.toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor from
          φZ.left) ≫
        (show W.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
          (ClosedSubstack.inclusionOver Y W.W).left)) ≅
      ((show Z.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          (ClosedSubstack.inclusionOver X Z.W).left) ≫
        (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from g.left)))) :
    Nonempty (@Iso (N.source.X.toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (N.nu.left.vcomp φZ.left)
      (((gNorm.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left).vcomp
        ν.nu.left))) := by
  obtain ⟨hg⟩ := hgNorm
  obtain ⟨hc⟩ := hcomm
  have h1 : ((((show N.source.X.toSchPseudofunctor ⟶ Z.W.toStack.toSchPseudofunctor from N.nu.left) ≫
        (show Z.W.toStack.toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor from φZ.left)) ≫
      (show W.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
        (ClosedSubstack.inclusionOver Y W.W).left)) ≅
      ((((show N.source.X.toSchPseudofunctor ⟶ ν.sourceWhole.W.toStack.toSchPseudofunctor from gNorm.left) ≫
        (show ν.sourceWhole.W.toStack.toSchPseudofunctor ⟶ ν.source.X.toSchPseudofunctor from
          (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left)) ≫
        (show ν.source.X.toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor from ν.nu.left)) ≫
      (show W.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
        (ClosedSubstack.inclusionOver Y W.W).left))) := by
    refine (CategoryTheory.Bicategory.associator
      (show N.source.X.toSchPseudofunctor ⟶ Z.W.toStack.toSchPseudofunctor from N.nu.left)
      (show Z.W.toStack.toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor from φZ.left)
      (show W.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
        (ClosedSubstack.inclusionOver Y W.W).left)).trans ?_
    refine (CategoryTheory.Bicategory.whiskerLeftIso
      (show N.source.X.toSchPseudofunctor ⟶ Z.W.toStack.toSchPseudofunctor from N.nu.left)
      hc).trans ?_
    refine hg.symm.trans ?_
    refine (CategoryTheory.Bicategory.associator
      (show N.source.X.toSchPseudofunctor ⟶ ν.sourceWhole.W.toStack.toSchPseudofunctor from gNorm.left)
      (show ν.sourceWhole.W.toStack.toSchPseudofunctor ⟶ ν.source.X.toSchPseudofunctor from
        (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left)
      ((show ν.source.X.toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor from ν.nu.left) ≫
        (show W.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
          (ClosedSubstack.inclusionOver Y W.W).left))).symm.trans ?_
    refine (CategoryTheory.Bicategory.associator
      ((show N.source.X.toSchPseudofunctor ⟶ ν.sourceWhole.W.toStack.toSchPseudofunctor from gNorm.left) ≫
        (show ν.sourceWhole.W.toStack.toSchPseudofunctor ⟶ ν.source.X.toSchPseudofunctor from
          (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left))
      (show ν.source.X.toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor from ν.nu.left)
      (show W.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
        (ClosedSubstack.inclusionOver Y W.W).left)).symm.trans ?_
    exact Iso.refl _
  have h2 := cancel_fullyFaithful_iso
    ((show N.source.X.toSchPseudofunctor ⟶ Z.W.toStack.toSchPseudofunctor from N.nu.left) ≫
      (show Z.W.toStack.toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor from φZ.left))
    (((show N.source.X.toSchPseudofunctor ⟶ ν.sourceWhole.W.toStack.toSchPseudofunctor from gNorm.left) ≫
      (show ν.sourceWhole.W.toStack.toSchPseudofunctor ⟶ ν.source.X.toSchPseudofunctor from
        (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left)) ≫
      (show ν.source.X.toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor from ν.nu.left))
    (show W.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
      (ClosedSubstack.inclusionOver Y W.W).left)
    (fun S => closedSubstack_inclusionOver_fullyFaithful Y W.W S.as) h1
  exact h2

/-- Step 1 (composition): the section order at `E` of `N.nu^* s_Z` equals that of
`q^* (ν.nu^* s)`, where `s_Z = φZ^* s` and `q = gNorm` followed by the source-whole
inclusion. The two iterated pullbacks agree up to the square comparison isomorphism, and
section orders are invariant under transport along isomorphisms. -/
theorem sectionOrder_comp_pullback_eq
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    {X Y : StackOver B} (W : IntegralClosedSubstack Y) (Z : IntegralClosedSubstack X)
    (hWDM : IsDeligneMumford W.W.toStack) (hZDM : IsDeligneMumford Z.W.toStack)
    (ν : normalizationDatum Y W) (N : normalizationDatum X Z)
    (φZ : StackOver.Hom (Z.W.toStackOver X) (W.W.toStackOver Y))
    (q : StackInGroupoids.Hom N.source.X ν.source.X)
    (e : @Iso (N.source.X.toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (N.nu.left.vcomp φZ.left) (q.vcomp ν.nu.left))
    (F : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor))
    (hF : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf W.W.toStack.toSchPseudofunctor) F)
    (s : rationalSection W.W.toStack F)
    (fPts : dmFiniteTypeProperStacks.points Z.W.toStack →
      dmFiniteTypeProperStacks.points W.W.toStack)
    (hfPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) fPts)
    (hfPtsEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) Z.W.toStack) (x : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack T t x) =
        dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
          (Pseudofunctor.StrongTrans.vcomp t φZ.left) x)
    (hPullDense : ∀ A : Set (dmFiniteTypeProperStacks.points W.W.toStack),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack) (fPts ⁻¹' A))
    (fV : dmFiniteTypeProperStacks.points ν.source.X →
      dmFiniteTypeProperStacks.points W.W.toStack)
    (hfV : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology ν.source.X)
      (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) fV)
    (hfVEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) ν.source.X) (x : T),
      fV (dmFiniteTypeProperStacks.pointOfScheme ν.source.X T t x) =
        dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
          (Pseudofunctor.StrongTrans.vcomp t ν.nu.left) x)
    (hPullV : ∀ A : Set (dmFiniteTypeProperStacks.points W.W.toStack),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology ν.source.X) (fV ⁻¹' A))
    (fW : dmFiniteTypeProperStacks.points N.source.X →
      dmFiniteTypeProperStacks.points Z.W.toStack)
    (hfW : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology N.source.X)
      (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack) fW)
    (hfWEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) N.source.X) (x : T),
      fW (dmFiniteTypeProperStacks.pointOfScheme N.source.X T t x) =
        dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack T
          (Pseudofunctor.StrongTrans.vcomp t N.nu.left) x)
    (hPullW : ∀ A : Set (dmFiniteTypeProperStacks.points Z.W.toStack),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology N.source.X) (fW ⁻¹' A))
    (qPts : dmFiniteTypeProperStacks.points N.source.X →
      dmFiniteTypeProperStacks.points ν.source.X)
    (hqPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology N.source.X)
      (dmFiniteTypeProperStacks.pointsTopology ν.source.X) qPts)
    (hqPtsEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) N.source.X) (x : T),
      qPts (dmFiniteTypeProperStacks.pointOfScheme N.source.X T t x) =
        dmFiniteTypeProperStacks.pointOfScheme ν.source.X T
          (Pseudofunctor.StrongTrans.vcomp t q) x)
    (hPullQ : ∀ A : Set (dmFiniteTypeProperStacks.points ν.source.X),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology ν.source.X) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology ν.source.X) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology N.source.X) (qPts ⁻¹' A))
    (hsquare : fV ∘ qPts = fPts ∘ fW)
    (sZ : rationalSection Z.W.toStack
      (rationalSectionPullbackTarget φZ.left hZDM hWDM F))
    (hsZpull : sZ = rationalSectionPullback φZ.left hZDM hWDM F
      fPts hfPts hfPtsEq hPullDense s)
    (hsN : rationalSectionPullback N.nu.left N.sourceWhole.isDeligneMumford hZDM
        (rationalSectionPullbackTarget φZ.left hZDM hWDM F)
        fW hfW hfWEq hPullW sZ ≠
      zeroRationalSection N.source.X _)
    (hsqν : rationalSectionPullback q N.sourceWhole.isDeligneMumford
        ν.sourceWhole.isDeligneMumford
        (rationalSectionPullbackTarget ν.nu.left ν.sourceWhole.isDeligneMumford hWDM F)
        qPts hqPts hqPtsEq hPullQ
        (rationalSectionPullback ν.nu.left ν.sourceWhole.isDeligneMumford hWDM F
          fV hfV hfVEq hPullV s) ≠
      zeroRationalSection N.source.X _)
    (E : IntegralClosedSubstack N.source) :
    @sectionOrder _ _ _ _ X Z N _
        (isInvertible_rationalSectionPullbackTarget N.nu.left
          N.sourceWhole.isDeligneMumford hZDM _
          (isInvertible_rationalSectionPullbackTarget φZ.left hZDM hWDM F hF))
        (rationalSectionPullback N.nu.left N.sourceWhole.isDeligneMumford hZDM
          (rationalSectionPullbackTarget φZ.left hZDM hWDM F)
          fW hfW hfWEq hPullW sZ) hsN E =
      @sectionOrder _ _ _ _ X Z N _
        (isInvertible_rationalSectionPullbackTarget q N.sourceWhole.isDeligneMumford
          ν.sourceWhole.isDeligneMumford _
          (isInvertible_rationalSectionPullbackTarget ν.nu.left
            ν.sourceWhole.isDeligneMumford hWDM F hF))
        (rationalSectionPullback q N.sourceWhole.isDeligneMumford
          ν.sourceWhole.isDeligneMumford
          (rationalSectionPullbackTarget ν.nu.left ν.sourceWhole.isDeligneMumford hWDM F)
          qPts hqPts hqPtsEq hPullQ
          (rationalSectionPullback ν.nu.left ν.sourceWhole.isDeligneMumford hWDM F
            fV hfV hfVEq hPullV s)) hsqν E := by
  subst hsZpull
  haveI := hF
  have hcomp := coeffQSquareCompareGen hWDM hZDM N.sourceWhole.isDeligneMumford
    ν.sourceWhole.isDeligneMumford φZ.left N.nu.left ν.nu.left q e F
    fPts hfPts hfPtsEq hPullDense fV hfV hfVEq hPullV fW hfW hfWEq hPullW
    qPts hqPts hqPtsEq hPullQ hsquare s
  haveI : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf N.source.X.toSchPseudofunctor)
      (rationalSectionPullbackTarget N.nu.left N.sourceWhole.isDeligneMumford hZDM
        (rationalSectionPullbackTarget φZ.left hZDM hWDM F)) :=
    isInvertible_rationalSectionPullbackTarget N.nu.left
      N.sourceWhole.isDeligneMumford hZDM _
      (isInvertible_rationalSectionPullbackTarget φZ.left hZDM hWDM F hF)
  haveI : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf N.source.X.toSchPseudofunctor)
      (rationalSectionPullbackTarget q N.sourceWhole.isDeligneMumford
        ν.sourceWhole.isDeligneMumford
        (rationalSectionPullbackTarget ν.nu.left ν.sourceWhole.isDeligneMumford hWDM F)) :=
    isInvertible_rationalSectionPullbackTarget q N.sourceWhole.isDeligneMumford
      ν.sourceWhole.isDeligneMumford _
      (isInvertible_rationalSectionPullbackTarget ν.nu.left
        ν.sourceWhole.isDeligneMumford hWDM F hF)
  refine (sectionOrder_rationalSectionMapIso X Z N
    (rationalSectionPullbackTarget N.nu.left N.sourceWhole.isDeligneMumford hZDM
      (rationalSectionPullbackTarget φZ.left hZDM hWDM F))
    (rationalSectionPullbackTarget q N.sourceWhole.isDeligneMumford
      ν.sourceWhole.isDeligneMumford
      (rationalSectionPullbackTarget ν.nu.left ν.sourceWhole.isDeligneMumford hWDM F))
    (rationalSectionPullbackSquareIso hWDM hZDM N.sourceWhole.isDeligneMumford
      ν.sourceWhole.isDeligneMumford φZ.left N.nu.left ν.nu.left q e F) _ hsN E).symm.trans ?_
  congr 1
  exact hcomp.symm

end HodgeAtoms.Stack
