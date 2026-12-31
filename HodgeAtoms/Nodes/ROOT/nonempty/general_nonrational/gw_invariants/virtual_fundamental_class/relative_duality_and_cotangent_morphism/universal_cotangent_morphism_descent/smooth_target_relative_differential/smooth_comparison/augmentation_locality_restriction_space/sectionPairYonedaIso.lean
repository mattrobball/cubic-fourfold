module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_restriction_space.spaceEtaleToposBridge
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleRepresentableBaseChange
public import StacksFrontier.CategoryTheory.Sites.Modules.FlatMorphisms.RingedSites

import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.sectionwise_value.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_morphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open HodgeAtoms TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

private def canonicalSectionPair
    {B X S : Scheme.{u}} (q : X ⟶ S) (rX : X ⟶ B) (rS : S ⟶ B) (hr : q ≫ rS = rX)
    (Bsite : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (hSB : Bsite.Contains B) (hSX : Bsite.Contains X) (hSS : Bsite.Contains S)
    (W : Stacks.AlgebraicGeometry.Space.SmallEtale Bsite B hSB
      (Stacks.AlgebraicGeometry.schemeSpace
        (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSS rS)).obj) :
    let Xobj := Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSX rX
    let Sobj := Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSS rS
    let qOver : Xobj ⟶ Sobj := Over.homMk (ObjectProperty.homMk q) (congrArg ObjectProperty.homMk hr)
    let qSpace := Stacks.AlgebraicGeometry.schemeSpaceMap qOver
    let hq : yoneda.relativelyRepresentable qSpace.hom :=
      Stacks.AlgebraicGeometry.Space.relativelyRepresentable_yoneda_map Bsite B hSB qOver
    let qBase := Stacks.AlgebraicGeometry.Space.smallBaseChange Bsite B hSB qSpace hq
    ((sectionPairFunctor (HodgeAtoms.schemeStackMap q)
        (schemeStack_isDeligneMumford S) (schemeStack_isDeligneMumford X)).obj
      ((spaceEtaleToStackFunctor rS Bsite hSB hSS).obj W)).obj.obj
      (op ((spaceEtaleToStackFunctor rX Bsite hSB hSX).obj (qBase.obj W))) := by
  intro Xobj Sobj qOver qSpace hq qBase
  let sndW : Stacks.AlgebraicGeometry.Space.chartScheme (qBase.obj W) ⟶
      Stacks.AlgebraicGeometry.Space.chartScheme W :=
    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme Bsite B hSB).map (hq.snd W.obj.hom)
  let fstW : Stacks.AlgebraicGeometry.Space.chartScheme (qBase.obj W) ⟶ X :=
    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme Bsite B hSB).map (yonedaEquiv (hq.fst W.obj.hom))
  let wHom : Stacks.AlgebraicGeometry.Space.chartScheme W ⟶ S :=
    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme Bsite B hSB).map (yonedaEquiv W.obj.hom)
  have hpb : IsPullback fstW sndW q wHom :=
    (Stacks.AlgebraicGeometry.Space.isPullback_representedChart Bsite B hSB qOver hq W).map
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme Bsite B hSB)
  have hsub : ∀ (T : Scheme.{u}ᵒᵖ) (M N : (schemeStack S).toSchPseudofunctor.obj ⟨T⟩),
      Subsingleton (M ⟶ N) :=
    fun _ M N => inferInstanceAs
      (Subsingleton ((show ULift (Discrete _) from M).down ⟶
        (show ULift (Discrete _) from N).down))
  exact ⟨AlgSpace.ofScheme.map sndW,
    Pseudofunctor.StrongTrans.isoMk
      (fun T => Cat.Hom.isoMk (NatIso.ofComponents
        (fun x : ULift.{u + 1} (Discrete (T.as.unop ⟶
            Stacks.AlgebraicGeometry.Space.chartScheme (qBase.obj W))) =>
          eqToIso (congrArg ULift.up (congrArg Discrete.mk (by
            change (x.down.as ≫ sndW) ≫ wHom = (x.down.as ≫ fstW) ≫ q
            rw [Category.assoc, Category.assoc, hpb.w]))))
        (fun _ => (hsub _ _ _).elim _ _)))
      (fun _ => by apply Cat.Hom₂.ext; ext _; exact (hsub _ _ _).elim _ _)⟩

private def liftSectionPair
    {B X S : Scheme.{u}} (q : X ⟶ S) (rX : X ⟶ B) (rS : S ⟶ B) (hr : q ≫ rS = rX)
    (Bsite : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (hSB : Bsite.Contains B) (hSX : Bsite.Contains X) (hSS : Bsite.Contains S)
    (W : Stacks.AlgebraicGeometry.Space.SmallEtale Bsite B hSB
      (Stacks.AlgebraicGeometry.schemeSpace
        (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSS rS)).obj)
    (Z : AlgebraicSpaceEtaleObject (schemeStack X).toSchPseudofunctor)
    (p : ((sectionPairFunctor (HodgeAtoms.schemeStackMap q)
        (schemeStack_isDeligneMumford S) (schemeStack_isDeligneMumford X)).obj
      ((spaceEtaleToStackFunctor rS Bsite hSB hSS).obj W)).obj.obj (op Z)) :
    let Xobj := Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSX rX
    let Sobj := Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSS rS
    let qOver : Xobj ⟶ Sobj := Over.homMk (ObjectProperty.homMk q) (congrArg ObjectProperty.homMk hr)
    let qSpace := Stacks.AlgebraicGeometry.schemeSpaceMap qOver
    let hq : yoneda.relativelyRepresentable qSpace.hom :=
      Stacks.AlgebraicGeometry.Space.relativelyRepresentable_yoneda_map Bsite B hSB qOver
    let qBase := Stacks.AlgebraicGeometry.Space.smallBaseChange Bsite B hSB qSpace hq
    Z ⟶ (spaceEtaleToStackFunctor rX Bsite hSB hSX).obj (qBase.obj W) := by
  intro Xobj Sobj qOver qSpace hq qBase
  let sndW : Stacks.AlgebraicGeometry.Space.chartScheme (qBase.obj W) ⟶
      Stacks.AlgebraicGeometry.Space.chartScheme W :=
    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme Bsite B hSB).map (hq.snd W.obj.hom)
  let fstW : Stacks.AlgebraicGeometry.Space.chartScheme (qBase.obj W) ⟶ X :=
    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme Bsite B hSB).map (yonedaEquiv (hq.fst W.obj.hom))
  let wHom : Stacks.AlgebraicGeometry.Space.chartScheme W ⟶ S :=
    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme Bsite B hSB).map (yonedaEquiv W.obj.hom)
  have hpbY : IsPullback (yoneda.map fstW) (yoneda.map sndW) (yoneda.map q) (yoneda.map wHom) :=
    ((Stacks.AlgebraicGeometry.Space.isPullback_representedChart Bsite B hSB qOver hq W).map
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme Bsite B hSB)).map yoneda
  let zToX : Z.V.obj ⟶ yoneda.obj X :=
    { app := fun T => TypeCat.ofHom fun x =>
        pt (yoneda.obj X) (T := T.unop)
          ((Z.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)))
      naturality := fun {T T'} f => by
        ext x
        exact hom_eq (yoneda.obj X) (T := T'.unop)
          ((Z.v.naturality f.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x))) }
  have hcomm : zToX ≫ yoneda.map q = p.1.hom ≫ yoneda.map wHom := by
    ext T x
    exact (hom_eq (yoneda.obj S) (T := T.unop)
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp p.2 ⟨T⟩)).app
        (ULift.up (Discrete.mk x))).hom).symm
  let φpb : Z.V ⟶ ((spaceEtaleToStackFunctor rX Bsite hSB hSX).obj (qBase.obj W)).V :=
    ObjectProperty.homMk (hpbY.lift zToX p.1.hom hcomm)
  have hsub : ∀ (T : Scheme.{u}ᵒᵖ) (M N : (schemeStack X).toSchPseudofunctor.obj ⟨T⟩),
      Subsingleton (M ⟶ N) :=
    fun _ M N => inferInstanceAs
      (Subsingleton ((show ULift (Discrete _) from M).down ⟶
        (show ULift (Discrete _) from N).down))
  exact EtaleSiteHom.ofComponents φpb
    (fun T x => eqToIso (congrArg ULift.up (congrArg Discrete.mk (by
      have hfst : φpb.hom ≫ yoneda.map fstW = zToX := hpbY.lift_fst _ _ _
      exact (congrArg (fun m : Z.V.obj ⟶ yoneda.obj X => m.app T x) hfst).symm))))
    (fun _ _ => (hsub _ _ _).elim _ _)

private theorem liftSectionPair_pull
    {B X S : Scheme.{u}} (q : X ⟶ S) (rX : X ⟶ B) (rS : S ⟶ B) (hr : q ≫ rS = rX)
    (Bsite : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (hSB : Bsite.Contains B) (hSX : Bsite.Contains X) (hSS : Bsite.Contains S)
    (W : Stacks.AlgebraicGeometry.Space.SmallEtale Bsite B hSB
      (Stacks.AlgebraicGeometry.schemeSpace
        (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSS rS)).obj)
    (Z : AlgebraicSpaceEtaleObject (schemeStack X).toSchPseudofunctor)
    (p : ((sectionPairFunctor (HodgeAtoms.schemeStackMap q)
        (schemeStack_isDeligneMumford S) (schemeStack_isDeligneMumford X)).obj
      ((spaceEtaleToStackFunctor rS Bsite hSB hSS).obj W)).obj.obj (op Z)) :
    ((sectionPairFunctor (HodgeAtoms.schemeStackMap q)
        (schemeStack_isDeligneMumford S) (schemeStack_isDeligneMumford X)).obj
      ((spaceEtaleToStackFunctor rS Bsite hSB hSS).obj W)).obj.map
      (liftSectionPair q rX rS hr Bsite hSB hSX hSS W Z p).op
      (canonicalSectionPair q rX rS hr Bsite hSB hSX hSS W) = p := by
  let Xobj := Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSX rX
  let Sobj := Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSS rS
  let qOver : Xobj ⟶ Sobj := Over.homMk (ObjectProperty.homMk q) (congrArg ObjectProperty.homMk hr)
  let qSpace := Stacks.AlgebraicGeometry.schemeSpaceMap qOver
  let hq : yoneda.relativelyRepresentable qSpace.hom :=
    Stacks.AlgebraicGeometry.Space.relativelyRepresentable_yoneda_map Bsite B hSB qOver
  have hsub : ∀ (T : Scheme.{u}ᵒᵖ) (M N : (schemeStack S).toSchPseudofunctor.obj ⟨T⟩),
      Subsingleton (M ⟶ N) :=
    fun _ M N => inferInstanceAs
      (Subsingleton ((show ULift (Discrete _) from M).down ⟶
        (show ULift (Discrete _) from N).down))
  have hsigma : ∀ {α : Type _} {P : α → Type _} {x y : Sigma P},
      x.1 = y.1 → (∀ a, Subsingleton (P a)) → x = y := by
    intro α P ⟨a1, b1⟩ ⟨a2, b2⟩ h1 h2
    dsimp at h1; subst h1; congr 1; exact (h2 a1).elim b1 b2
  refine hsigma ?_ (fun _ => ⟨fun i j => by
    apply Iso.ext
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro T; apply Cat.Hom₂.ext; ext x; exact (hsub _ _ _).elim _ _⟩)
  apply ObjectProperty.hom_ext
  exact (((Stacks.AlgebraicGeometry.Space.isPullback_representedChart Bsite B hSB qOver hq W).map
    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme Bsite B hSB)).map yoneda).lift_snd _ _ _

private theorem liftSectionPair_canonical
    {B X S : Scheme.{u}} (q : X ⟶ S) (rX : X ⟶ B) (rS : S ⟶ B) (hr : q ≫ rS = rX)
    (Bsite : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (hSB : Bsite.Contains B) (hSX : Bsite.Contains X) (hSS : Bsite.Contains S)
    (W : Stacks.AlgebraicGeometry.Space.SmallEtale Bsite B hSB
      (Stacks.AlgebraicGeometry.schemeSpace
        (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSS rS)).obj) :
    let Xobj := Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSX rX
    let Sobj := Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSS rS
    let qOver : Xobj ⟶ Sobj := Over.homMk (ObjectProperty.homMk q) (congrArg ObjectProperty.homMk hr)
    let qSpace := Stacks.AlgebraicGeometry.schemeSpaceMap qOver
    let hq : yoneda.relativelyRepresentable qSpace.hom :=
      Stacks.AlgebraicGeometry.Space.relativelyRepresentable_yoneda_map Bsite B hSB qOver
    let qBase := Stacks.AlgebraicGeometry.Space.smallBaseChange Bsite B hSB qSpace hq
    liftSectionPair q rX rS hr Bsite hSB hSX hSS W
      ((spaceEtaleToStackFunctor rX Bsite hSB hSX).obj (qBase.obj W))
      (canonicalSectionPair q rX rS hr Bsite hSB hSX hSS W) =
    𝟙 ((spaceEtaleToStackFunctor rX Bsite hSB hSX).obj (qBase.obj W)) := by
  intro Xobj Sobj qOver qSpace hq qBase
  have hsub : ∀ (T : Scheme.{u}ᵒᵖ) (M N : (schemeStack X).toSchPseudofunctor.obj ⟨T⟩),
      Subsingleton (M ⟶ N) :=
    fun _ M N => inferInstanceAs
      (Subsingleton ((show ULift (Discrete _) from M).down ⟶
        (show ULift (Discrete _) from N).down))
  have hetale_ext : ∀ {U V : AlgebraicSpaceEtaleObject (schemeStack X).toSchPseudofunctor}
      {f g : EtaleSiteHom U V}, f.φ = g.φ → f = g := fun {U V} {f g} hφ => by
    cases f with | mk φ1 iso1 =>
    cases g with | mk φ2 iso2 =>
    dsimp at hφ; subst hφ; congr 1
    apply Iso.ext; apply Pseudofunctor.StrongTrans.homCategory.ext
    intro T; apply Cat.Hom₂.ext; ext x; exact (hsub _ _ _).elim _ _
  have hpbY := ((Stacks.AlgebraicGeometry.Space.isPullback_representedChart Bsite B hSB qOver hq W).map
    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme Bsite B hSB)).map yoneda
  apply hetale_ext
  apply ObjectProperty.hom_ext
  refine hpbY.hom_ext ?_ ?_
  · refine (hpbY.lift_fst _ _ _).trans ?_
    ext T x
    rfl
  · exact (hpbY.lift_snd _ _ _).trans (Category.id_comp _).symm

private theorem liftSectionPair_nat
    {B X S : Scheme.{u}} (q : X ⟶ S) (rX : X ⟶ B) (rS : S ⟶ B) (hr : q ≫ rS = rX)
    (Bsite : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (hSB : Bsite.Contains B) (hSX : Bsite.Contains X) (hSS : Bsite.Contains S)
    (W : Stacks.AlgebraicGeometry.Space.SmallEtale Bsite B hSB
      (Stacks.AlgebraicGeometry.schemeSpace
        (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSS rS)).obj)
    {Z' Z : AlgebraicSpaceEtaleObject (schemeStack X).toSchPseudofunctor} (f : Z' ⟶ Z)
    (p : ((sectionPairFunctor (HodgeAtoms.schemeStackMap q)
        (schemeStack_isDeligneMumford S) (schemeStack_isDeligneMumford X)).obj
      ((spaceEtaleToStackFunctor rS Bsite hSB hSS).obj W)).obj.obj (op Z)) :
    liftSectionPair q rX rS hr Bsite hSB hSX hSS W Z'
      (((sectionPairFunctor (HodgeAtoms.schemeStackMap q)
          (schemeStack_isDeligneMumford S) (schemeStack_isDeligneMumford X)).obj
        ((spaceEtaleToStackFunctor rS Bsite hSB hSS).obj W)).obj.map f.op p) =
      f ≫ liftSectionPair q rX rS hr Bsite hSB hSX hSS W Z p := by
  let Xobj := Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSX rX
  let Sobj := Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSS rS
  let qOver : Xobj ⟶ Sobj := Over.homMk (ObjectProperty.homMk q) (congrArg ObjectProperty.homMk hr)
  let qSpace := Stacks.AlgebraicGeometry.schemeSpaceMap qOver
  let hq : yoneda.relativelyRepresentable qSpace.hom :=
    Stacks.AlgebraicGeometry.Space.relativelyRepresentable_yoneda_map Bsite B hSB qOver
  have hsub : ∀ (T : Scheme.{u}ᵒᵖ) (M N : (schemeStack X).toSchPseudofunctor.obj ⟨T⟩),
      Subsingleton (M ⟶ N) :=
    fun _ M N => inferInstanceAs
      (Subsingleton ((show ULift (Discrete _) from M).down ⟶
        (show ULift (Discrete _) from N).down))
  have hetale_ext : ∀ {U V : AlgebraicSpaceEtaleObject (schemeStack X).toSchPseudofunctor}
      {g1 g2 : EtaleSiteHom U V}, g1.φ = g2.φ → g1 = g2 := fun {U V} {g1 g2} hφ => by
    cases g1 with | mk φ1 iso1 =>
    cases g2 with | mk φ2 iso2 =>
    dsimp at hφ; subst hφ; congr 1
    apply Iso.ext; apply Pseudofunctor.StrongTrans.homCategory.ext
    intro T; apply Cat.Hom₂.ext; ext x; exact (hsub _ _ _).elim _ _
  have hpbY := ((Stacks.AlgebraicGeometry.Space.isPullback_representedChart Bsite B hSB qOver hq W).map
    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme Bsite B hSB)).map yoneda
  let fstW := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme Bsite B hSB).map (yonedaEquiv (hq.fst W.obj.hom))
  let sndW := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme Bsite B hSB).map (hq.snd W.obj.hom)
  let lp := liftSectionPair q rX rS hr Bsite hSB hSX hSS W Z p
  let zToX : (Z0 : AlgebraicSpaceEtaleObject (schemeStack X).toSchPseudofunctor) →
      Z0.V.obj ⟶ yoneda.obj X := fun Z0 =>
    { app := fun T => TypeCat.ofHom fun x =>
        pt (yoneda.obj X) (T := T.unop)
          ((Z0.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)))
      naturality := fun {T T'} g => by
        ext x
        exact hom_eq (yoneda.obj X) (T := T'.unop)
          ((Z0.v.naturality g.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x))) }
  apply hetale_ext
  apply ObjectProperty.hom_ext
  refine hpbY.hom_ext ?_ ?_
  · have h1 : (liftSectionPair q rX rS hr Bsite hSB hSX hSS W Z'
        (((sectionPairFunctor (HodgeAtoms.schemeStackMap q)
            (schemeStack_isDeligneMumford S) (schemeStack_isDeligneMumford X)).obj
          ((spaceEtaleToStackFunctor rS Bsite hSB hSS).obj W)).obj.map f.op p)).φ.hom ≫
          yoneda.map fstW = zToX Z' :=
      hpbY.lift_fst _ _ _
    have h2 : (f ≫ lp).φ.hom ≫ yoneda.map fstW = f.φ.hom ≫ (lp.φ.hom ≫ yoneda.map fstW) :=
      Category.assoc f.φ.hom lp.φ.hom (yoneda.map fstW)
    have h3 : lp.φ.hom ≫ yoneda.map fstW = zToX Z := hpbY.lift_fst _ _ _
    have h4 : zToX Z' = f.φ.hom ≫ zToX Z := by
      ext T x
      exact hom_eq (yoneda.obj X) (T := T.unop) (f.α T x).hom
    exact h1.trans (h4.trans (h2.trans (congrArg (f.φ.hom ≫ ·) h3)).symm)
  · have h1 : (liftSectionPair q rX rS hr Bsite hSB hSX hSS W Z'
        (((sectionPairFunctor (HodgeAtoms.schemeStackMap q)
            (schemeStack_isDeligneMumford S) (schemeStack_isDeligneMumford X)).obj
          ((spaceEtaleToStackFunctor rS Bsite hSB hSS).obj W)).obj.map f.op p)).φ.hom ≫
          yoneda.map sndW = f.φ.hom ≫ p.1.hom :=
      hpbY.lift_snd _ _ _
    have h2 : (f ≫ lp).φ.hom ≫ yoneda.map sndW = f.φ.hom ≫ (lp.φ.hom ≫ yoneda.map sndW) :=
      Category.assoc f.φ.hom lp.φ.hom (yoneda.map sndW)
    have h3 : lp.φ.hom ≫ yoneda.map sndW = p.1.hom := hpbY.lift_snd _ _ _
    exact h1.trans (h2.trans (congrArg (f.φ.hom ≫ ·) h3)).symm

private theorem canonicalSectionPair_nat
    {B X S : Scheme.{u}} (q : X ⟶ S) (rX : X ⟶ B) (rS : S ⟶ B) (hr : q ≫ rS = rX)
    (Bsite : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (hSB : Bsite.Contains B) (hSX : Bsite.Contains X) (hSS : Bsite.Contains S)
    {W₁ W₂ : Stacks.AlgebraicGeometry.Space.SmallEtale Bsite B hSB
      (Stacks.AlgebraicGeometry.schemeSpace
        (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSS rS)).obj}
    (k : W₁ ⟶ W₂) :
    let Xobj := Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSX rX
    let Sobj := Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSS rS
    let qOver : Xobj ⟶ Sobj := Over.homMk (ObjectProperty.homMk q) (congrArg ObjectProperty.homMk hr)
    let qSpace := Stacks.AlgebraicGeometry.schemeSpaceMap qOver
    let hq : yoneda.relativelyRepresentable qSpace.hom :=
      Stacks.AlgebraicGeometry.Space.relativelyRepresentable_yoneda_map Bsite B hSB qOver
    let qBase := Stacks.AlgebraicGeometry.Space.smallBaseChange Bsite B hSB qSpace hq
    let ιX := spaceEtaleToStackFunctor rX Bsite hSB hSX
    let ιS := spaceEtaleToStackFunctor rS Bsite hSB hSS
    let sp := sectionPairFunctor (HodgeAtoms.schemeStackMap q)
      (schemeStack_isDeligneMumford S) (schemeStack_isDeligneMumford X)
    (sp.map (ιS.map k)).hom.app (op (ιX.obj (qBase.obj W₁)))
      (canonicalSectionPair q rX rS hr Bsite hSB hSX hSS W₁) =
    (sp.obj (ιS.obj W₂)).obj.map (ιX.map (qBase.map k)).op
      (canonicalSectionPair q rX rS hr Bsite hSB hSX hSS W₂) := by
  intro Xobj Sobj qOver qSpace hq qBase ιX ιS sp
  have hsub : ∀ (T : Scheme.{u}ᵒᵖ) (M N : (schemeStack S).toSchPseudofunctor.obj ⟨T⟩),
      Subsingleton (M ⟶ N) :=
    fun _ M N => inferInstanceAs
      (Subsingleton ((show ULift (Discrete _) from M).down ⟶
        (show ULift (Discrete _) from N).down))
  have hsigma : ∀ {α : Type _} {P : α → Type _} {x y : Sigma P},
      x.1 = y.1 → (∀ a, Subsingleton (P a)) → x = y := by
    intro α P ⟨a1, b1⟩ ⟨a2, b2⟩ h1 h2
    dsimp at h1; subst h1; congr 1; exact (h2 a1).elim b1 b2
  refine hsigma ?_ (fun _ => ⟨fun i j => by
    apply Iso.ext
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro T; apply Cat.Hom₂.ext; ext x; exact (hsub _ _ _).elim _ _⟩)
  apply ObjectProperty.hom_ext
  let toSch := Stacks.AlgebraicGeometry.BigFppfOver.toScheme Bsite B hSB
  change yoneda.map (toSch.map (hq.snd W₁.obj.hom)) ≫ yoneda.map (toSch.map k.hom.left) =
    yoneda.map (toSch.map (qBase.map k).hom.left) ≫ yoneda.map (toSch.map (hq.snd W₂.obj.hom))
  rw [← yoneda.map_comp, ← yoneda.map_comp]
  congr 1
  exact (toSch.map_comp (hq.snd W₁.obj.hom) k.hom.left).symm.trans
    ((congrArg toSch.map
      (Stacks.AlgebraicGeometry.Space.smallBaseChange_map_snd Bsite B hSB qSpace hq k).symm).trans
      (toSch.map_comp (qBase.map k).hom.left (hq.snd W₂.obj.hom)))

private def sectionPairChartInvFun
    {B X S : Scheme.{u}} (q : X ⟶ S) (rX : X ⟶ B) (rS : S ⟶ B) (hr : q ≫ rS = rX)
    (Bsite : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (hSB : Bsite.Contains B) (hSX : Bsite.Contains X) (hSS : Bsite.Contains S)
    (F : Sheaf (etaleTopology (schemeStack X).toSchPseudofunctor) (Type (u + 1)))
    (W : Stacks.AlgebraicGeometry.Space.SmallEtale Bsite B hSB
      (Stacks.AlgebraicGeometry.schemeSpace
        (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSS rS)).obj) :
    let Xobj := Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSX rX
    let Sobj := Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSS rS
    let qOver : Xobj ⟶ Sobj := Over.homMk (ObjectProperty.homMk q) (congrArg ObjectProperty.homMk hr)
    let qSpace := Stacks.AlgebraicGeometry.schemeSpaceMap qOver
    let hq : yoneda.relativelyRepresentable qSpace.hom :=
      Stacks.AlgebraicGeometry.Space.relativelyRepresentable_yoneda_map Bsite B hSB qOver
    let qBase := Stacks.AlgebraicGeometry.Space.smallBaseChange Bsite B hSB qSpace hq
    F.obj.obj (op ((spaceEtaleToStackFunctor rX Bsite hSB hSX).obj (qBase.obj W))) →
    ((sectionPairFunctor (HodgeAtoms.schemeStackMap q)
      (schemeStack_isDeligneMumford S) (schemeStack_isDeligneMumford X)).obj
        ((spaceEtaleToStackFunctor rS Bsite hSB hSS).obj W) ⟶ F) :=
  fun s =>
    ⟨{ app := fun Z => TypeCat.ofHom fun p =>
        F.obj.map (liftSectionPair q rX rS hr Bsite hSB hSX hSS W Z.unop p).op s
       naturality := fun {Z Z'} f => by
         ext p
         have h1 := liftSectionPair_nat q rX rS hr Bsite hSB hSX hSS W f.unop p
         exact (congrArg (fun g => F.obj.map g.op s) h1).trans
           (ConcreteCategory.congr_hom (F.obj.map_comp
             (liftSectionPair q rX rS hr Bsite hSB hSX hSS W Z.unop p).op f) s) }⟩

private theorem sectionPairChartEquiv_left_inv
    {B X S : Scheme.{u}} (q : X ⟶ S) (rX : X ⟶ B) (rS : S ⟶ B) (hr : q ≫ rS = rX)
    (Bsite : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (hSB : Bsite.Contains B) (hSX : Bsite.Contains X) (hSS : Bsite.Contains S)
    (F : Sheaf (etaleTopology (schemeStack X).toSchPseudofunctor) (Type (u + 1)))
    (W : Stacks.AlgebraicGeometry.Space.SmallEtale Bsite B hSB
      (Stacks.AlgebraicGeometry.schemeSpace
        (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSS rS)).obj)
    (m : (sectionPairFunctor (HodgeAtoms.schemeStackMap q)
      (schemeStack_isDeligneMumford S) (schemeStack_isDeligneMumford X)).obj
        ((spaceEtaleToStackFunctor rS Bsite hSB hSS).obj W) ⟶ F) :
    sectionPairChartInvFun q rX rS hr Bsite hSB hSX hSS F W
      (m.hom.app _ (canonicalSectionPair q rX rS hr Bsite hSB hSX hSS W)) = m := by
  apply Sheaf.hom_ext
  ext Z p
  dsimp only [sectionPairChartInvFun]
  have hnat := ConcreteCategory.congr_hom
    (m.hom.naturality (liftSectionPair q rX rS hr Bsite hSB hSX hSS W Z.unop p).op)
    (canonicalSectionPair q rX rS hr Bsite hSB hSX hSS W)
  exact hnat.symm.trans (congrArg (m.hom.app Z)
    (liftSectionPair_pull q rX rS hr Bsite hSB hSX hSS W Z.unop p))

private theorem sectionPairChartEquiv_right_inv
    {B X S : Scheme.{u}} (q : X ⟶ S) (rX : X ⟶ B) (rS : S ⟶ B) (hr : q ≫ rS = rX)
    (Bsite : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (hSB : Bsite.Contains B) (hSX : Bsite.Contains X) (hSS : Bsite.Contains S)
    (F : Sheaf (etaleTopology (schemeStack X).toSchPseudofunctor) (Type (u + 1)))
    (W : Stacks.AlgebraicGeometry.Space.SmallEtale Bsite B hSB
      (Stacks.AlgebraicGeometry.schemeSpace
        (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSS rS)).obj) :
    let Xobj := Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSX rX
    let Sobj := Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSS rS
    let qOver : Xobj ⟶ Sobj := Over.homMk (ObjectProperty.homMk q) (congrArg ObjectProperty.homMk hr)
    let qSpace := Stacks.AlgebraicGeometry.schemeSpaceMap qOver
    let hq : yoneda.relativelyRepresentable qSpace.hom :=
      Stacks.AlgebraicGeometry.Space.relativelyRepresentable_yoneda_map Bsite B hSB qOver
    let qBase := Stacks.AlgebraicGeometry.Space.smallBaseChange Bsite B hSB qSpace hq
    ∀ s : F.obj.obj (op ((spaceEtaleToStackFunctor rX Bsite hSB hSX).obj (qBase.obj W))),
    (sectionPairChartInvFun q rX rS hr Bsite hSB hSX hSS F W s).hom.app _
      (canonicalSectionPair q rX rS hr Bsite hSB hSX hSS W) = s := by
  intro Xobj Sobj qOver qSpace hq qBase s
  dsimp only [sectionPairChartInvFun]
  have h1 := liftSectionPair_canonical q rX rS hr Bsite hSB hSX hSS W
  exact (congrArg (fun g => F.obj.map g.op s) h1).trans
    (ConcreteCategory.congr_hom (F.obj.map_id _) s)

private def sectionPairChartEquiv
    {B X S : Scheme.{u}} (q : X ⟶ S) (rX : X ⟶ B) (rS : S ⟶ B) (hr : q ≫ rS = rX)
    (Bsite : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (hSB : Bsite.Contains B) (hSX : Bsite.Contains X) (hSS : Bsite.Contains S)
    (F : Sheaf (etaleTopology (schemeStack X).toSchPseudofunctor) (Type (u + 1)))
    (W : Stacks.AlgebraicGeometry.Space.SmallEtale Bsite B hSB
      (Stacks.AlgebraicGeometry.schemeSpace
        (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSS rS)).obj) :
    let Xobj := Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSX rX
    let Sobj := Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSS rS
    let qOver : Xobj ⟶ Sobj := Over.homMk (ObjectProperty.homMk q) (congrArg ObjectProperty.homMk hr)
    let qSpace := Stacks.AlgebraicGeometry.schemeSpaceMap qOver
    let hq : yoneda.relativelyRepresentable qSpace.hom :=
      Stacks.AlgebraicGeometry.Space.relativelyRepresentable_yoneda_map Bsite B hSB qOver
    let qBase := Stacks.AlgebraicGeometry.Space.smallBaseChange Bsite B hSB qSpace hq
    let ιX := spaceEtaleToStackFunctor rX Bsite hSB hSX
    let ιS := spaceEtaleToStackFunctor rS Bsite hSB hSS
    let sp := sectionPairFunctor (HodgeAtoms.schemeStackMap q)
      (schemeStack_isDeligneMumford S) (schemeStack_isDeligneMumford X)
    (sp.obj (ιS.obj W) ⟶ F) ≃ F.obj.obj (op (ιX.obj (qBase.obj W))) :=
  { toFun := fun m => m.hom.app _ (canonicalSectionPair q rX rS hr Bsite hSB hSX hSS W)
    invFun := sectionPairChartInvFun q rX rS hr Bsite hSB hSX hSS F W
    left_inv := sectionPairChartEquiv_left_inv q rX rS hr Bsite hSB hSX hSS F W
    right_inv := sectionPairChartEquiv_right_inv q rX rS hr Bsite hSB hSX hSS F W }

private theorem sectionPairChartEquiv_naturality
    {B X S : Scheme.{u}} (q : X ⟶ S) (rX : X ⟶ B) (rS : S ⟶ B) (hr : q ≫ rS = rX)
    (Bsite : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (hSB : Bsite.Contains B) (hSX : Bsite.Contains X) (hSS : Bsite.Contains S)
    (F : Sheaf (etaleTopology (schemeStack X).toSchPseudofunctor) (Type (u + 1)))
    {W₁ W₂ : Stacks.AlgebraicGeometry.Space.SmallEtale Bsite B hSB
      (Stacks.AlgebraicGeometry.schemeSpace
        (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSS rS)).obj}
    (k : W₂ ⟶ W₁)
    (m : (sectionPairFunctor (HodgeAtoms.schemeStackMap q)
      (schemeStack_isDeligneMumford S) (schemeStack_isDeligneMumford X)).obj
        ((spaceEtaleToStackFunctor rS Bsite hSB hSS).obj W₁) ⟶ F) :
    let Xobj := Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSX rX
    let Sobj := Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSS rS
    let qOver : Xobj ⟶ Sobj := Over.homMk (ObjectProperty.homMk q) (congrArg ObjectProperty.homMk hr)
    let qSpace := Stacks.AlgebraicGeometry.schemeSpaceMap qOver
    let hq : yoneda.relativelyRepresentable qSpace.hom :=
      Stacks.AlgebraicGeometry.Space.relativelyRepresentable_yoneda_map Bsite B hSB qOver
    let qBase := Stacks.AlgebraicGeometry.Space.smallBaseChange Bsite B hSB qSpace hq
    let ιX := spaceEtaleToStackFunctor rX Bsite hSB hSX
    let ιS := spaceEtaleToStackFunctor rS Bsite hSB hSS
    let sp := sectionPairFunctor (HodgeAtoms.schemeStackMap q)
      (schemeStack_isDeligneMumford S) (schemeStack_isDeligneMumford X)
    (sp.map (ιS.map k) ≫ m).hom.app (op (ιX.obj (qBase.obj W₂)))
      (canonicalSectionPair q rX rS hr Bsite hSB hSX hSS W₂) =
      F.obj.map (ιX.map (qBase.map k)).op
        (m.hom.app (op (ιX.obj (qBase.obj W₁)))
          (canonicalSectionPair q rX rS hr Bsite hSB hSX hSS W₁)) := by
  intro Xobj Sobj qOver qSpace hq qBase ιX ιS sp
  have huW : (sp.map (ιS.map k)).hom.app (op (ιX.obj (qBase.obj W₂)))
      (canonicalSectionPair q rX rS hr Bsite hSB hSX hSS W₂) =
    (sp.obj (ιS.obj W₁)).obj.map (ιX.map (qBase.map k)).op
      (canonicalSectionPair q rX rS hr Bsite hSB hSX hSS W₁) :=
    canonicalSectionPair_nat q rX rS hr Bsite hSB hSX hSS k
  change (m.hom.app (op (ιX.obj (qBase.obj W₂))))
      (((sp.map (ιS.map k)).hom.app (op (ιX.obj (qBase.obj W₂))))
        (canonicalSectionPair q rX rS hr Bsite hSB hSX hSS W₂)) =
    (F.obj.map (ιX.map (qBase.map k)).op)
      ((m.hom.app (op (ιX.obj (qBase.obj W₁))))
        (canonicalSectionPair q rX rS hr Bsite hSB hSX hSS W₁))
  rw [huW]
  exact ConcreteCategory.congr_hom (m.hom.naturality (ιX.map (qBase.map k)).op)
    (canonicalSectionPair q rX rS hr Bsite hSB hSX hSS W₁)

private def sectionPairYonedaIsoApp
    {B X S : Scheme.{u}} (q : X ⟶ S) (rX : X ⟶ B) (rS : S ⟶ B) (hr : q ≫ rS = rX)
    (Bsite : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (hSB : Bsite.Contains B) (hSX : Bsite.Contains X) (hSS : Bsite.Contains S)
    (F : Sheaf (etaleTopology (schemeStack X).toSchPseudofunctor) (Type (u + 1))) :
    let Xobj := Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSX rX
    let Sobj := Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSS rS
    let qOver : Xobj ⟶ Sobj := Over.homMk (ObjectProperty.homMk q) (congrArg ObjectProperty.homMk hr)
    let qSpace := Stacks.AlgebraicGeometry.schemeSpaceMap qOver
    let hq : yoneda.relativelyRepresentable qSpace.hom :=
      Stacks.AlgebraicGeometry.Space.relativelyRepresentable_yoneda_map Bsite B hSB qOver
    letI := Stacks.AlgebraicGeometry.Space.isContinuous_smallBaseChange Bsite B hSB qSpace hq
    let qBase := Stacks.AlgebraicGeometry.Space.smallBaseChange Bsite B hSB qSpace hq
    let qEt := inducedEtaleGeometricMorphism
      (HodgeAtoms.schemeStackMap q : StackInGroupoids.Hom (schemeStack X) (schemeStack S))
      (schemeStack_isDeligneMumford S) (schemeStack_isDeligneMumford X)
    let uX := spaceEtaleToStackToposHom rX Bsite hSB hSX
    let uS := spaceEtaleToStackToposHom rS Bsite hSB hSS
    let KX := Stacks.AlgebraicGeometry.Space.SmallEtale.topology Bsite B hSB
      (Stacks.AlgebraicGeometry.schemeSpace Xobj).obj
    let KS := Stacks.AlgebraicGeometry.Space.SmallEtale.topology Bsite B hSB
      (Stacks.AlgebraicGeometry.schemeSpace Sobj).obj
    (qEt.R ⋙ uS.pushforward).obj F ≅
      (uX.pushforward ⋙ qBase.sheafPushforwardContinuous (Type (u + 1)) KS KX).obj F := by
  intro Xobj Sobj qOver qSpace hq qBase qEt uX uS KX KS
  letI := Stacks.AlgebraicGeometry.Space.isContinuous_smallBaseChange Bsite B hSB qSpace hq
  refine ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun W => (sectionPairChartEquiv q rX rS hr Bsite hSB hSX hSS F W.unop).toIso)
    (fun {W₁ W₂} k => by
      ext m
      exact sectionPairChartEquiv_naturality q rX rS hr Bsite hSB hSX hSS F k.unop m))

/-- For a scheme morphism `q : X ⟶ S` over `B`, the direct image along
`inducedEtaleGeometricMorphism (schemeStackMap q)` followed by restriction to `SmallEtale` of
`schemeSpace S_obj` is naturally isomorphic to restriction to `SmallEtale` of `schemeSpace X_obj`
followed by chart base change along `schemeSpaceMap q_over`. -/
def sectionPairYonedaIso
    {B X S : Scheme.{u}} (q : X ⟶ S) (rX : X ⟶ B) (rS : S ⟶ B) (hr : q ≫ rS = rX)
    (Bsite : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (hSB : Bsite.Contains B) (hSX : Bsite.Contains X) (hSS : Bsite.Contains S) :
    let Xobj := Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSX rX
    let Sobj := Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSS rS
    let qOver : Xobj ⟶ Sobj := Over.homMk (ObjectProperty.homMk q) (congrArg ObjectProperty.homMk hr)
    let qSpace := Stacks.AlgebraicGeometry.schemeSpaceMap qOver
    let hq : yoneda.relativelyRepresentable qSpace.hom :=
      Stacks.AlgebraicGeometry.Space.relativelyRepresentable_yoneda_map Bsite B hSB qOver
    letI := Stacks.AlgebraicGeometry.Space.isContinuous_smallBaseChange Bsite B hSB qSpace hq
    let qBase := Stacks.AlgebraicGeometry.Space.smallBaseChange Bsite B hSB qSpace hq
    let qEt := inducedEtaleGeometricMorphism
      (HodgeAtoms.schemeStackMap q : StackInGroupoids.Hom (schemeStack X) (schemeStack S))
      (schemeStack_isDeligneMumford S) (schemeStack_isDeligneMumford X)
    let uX := spaceEtaleToStackToposHom rX Bsite hSB hSX
    let uS := spaceEtaleToStackToposHom rS Bsite hSB hSS
    let KX := Stacks.AlgebraicGeometry.Space.SmallEtale.topology Bsite B hSB
      (Stacks.AlgebraicGeometry.schemeSpace Xobj).obj
    let KS := Stacks.AlgebraicGeometry.Space.SmallEtale.topology Bsite B hSB
      (Stacks.AlgebraicGeometry.schemeSpace Sobj).obj
    qEt.R ⋙ uS.pushforward ≅
      uX.pushforward ⋙ qBase.sheafPushforwardContinuous (Type (u + 1)) KS KX :=
  NatIso.ofComponents (fun F => sectionPairYonedaIsoApp q rX rS hr Bsite hSB hSX hSS F)
    (fun {F₁ F₂} c => by
      apply Sheaf.hom_ext
      ext W m
      have hR := inducedEtaleGeometricMorphism_R_map_app (HodgeAtoms.schemeStackMap q)
        (schemeStack_isDeligneMumford S) (schemeStack_isDeligneMumford X) c
        ((spaceEtaleToStackFunctor rS Bsite hSB hSS).obj W.unop) m
      dsimp only [sectionPairYonedaIsoApp, sectionPairChartEquiv]
      change (((inducedEtaleGeometricMorphism (HodgeAtoms.schemeStackMap q)
        (schemeStack_isDeligneMumford S) (schemeStack_isDeligneMumford X)).R.map c).hom.app
          (op ((spaceEtaleToStackFunctor rS Bsite hSB hSS).obj W.unop)) m).hom.app _ _ = _
      rw [hR]
      rfl)

/-- Evaluating `sectionPairYonedaIso` on a section-pair morphism `m` evaluates `m` at the
canonical cartesian section pair over `ιX (qBase.obj W)` whose algebraic-space map is
`AlgSpace.ofScheme.map (toScheme.map (hq.snd W.obj.hom))`. -/
theorem sectionPairYonedaIso_hom_app_fst
    {B X S : Scheme.{u}} (q : X ⟶ S) (rX : X ⟶ B) (rS : S ⟶ B) (hr : q ≫ rS = rX)
    (Bsite : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (hSB : Bsite.Contains B) (hSX : Bsite.Contains X) (hSS : Bsite.Contains S)
    (W : Stacks.AlgebraicGeometry.Space.SmallEtale Bsite B hSB
      (Stacks.AlgebraicGeometry.schemeSpace
        (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSS rS)).obj)
    (sGlob : globalFunctions ((spaceEtaleToStackFunctor rS Bsite hSB hSS).obj W).V.obj) :
    let Xobj := Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSX rX
    let Sobj := Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSS rS
    let qOver : Xobj ⟶ Sobj := Over.homMk (ObjectProperty.homMk q) (congrArg ObjectProperty.homMk hr)
    let qSpace := Stacks.AlgebraicGeometry.schemeSpaceMap qOver
    let hq : yoneda.relativelyRepresentable qSpace.hom :=
      Stacks.AlgebraicGeometry.Space.relativelyRepresentable_yoneda_map Bsite B hSB qOver
    let qBase := Stacks.AlgebraicGeometry.Space.smallBaseChange Bsite B hSB qSpace hq
    let JX := etaleTopology (schemeStack X).toSchPseudofunctor
    let OXProjSet := (sheafCompose JX (forget CommRingCat.{u + 1})).obj
      (structureSheafCommRing (schemeStack X).toSchPseudofunctor)
    let sndW : Stacks.AlgebraicGeometry.Space.chartScheme (qBase.obj W) ⟶
        Stacks.AlgebraicGeometry.Space.chartScheme W :=
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme Bsite B hSB).map (hq.snd W.obj.hom)
    letI : HasWeakSheafify JX CommRingCat.{u + 1} :=
      @CategoryTheory.instHasWeakSheafifyOfHasSheafify _ _ JX CommRingCat.{u + 1} _
        (Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_commRingCat.{u + 1, u + 1, u + 1} JX)
    (((sectionPairYonedaIso q rX rS hr Bsite hSB hSX hSS).hom.app OXProjSet).hom.app (op W))
      (sectionwiseValue (HodgeAtoms.schemeStackMap q)
        (schemeStack_isDeligneMumford S) (schemeStack_isDeligneMumford X)
        ((spaceEtaleToStackFunctor rS Bsite hSB hSS).obj W) sGlob) =
    ((CategoryTheory.toSheafify JX
        (structurePresheaf (schemeStack X).toSchPseudofunctor)).app
      (op ((spaceEtaleToStackFunctor rX Bsite hSB hSX).obj (qBase.obj W)))).hom
      (globalFunctionsMap (AlgSpace.ofScheme.map sndW).hom sGlob) := by
  intro Xobj Sobj qOver qSpace hq qBase JX OXProjSet sndW
  have h1 : (((sectionPairYonedaIso q rX rS hr Bsite hSB hSX hSS).hom.app OXProjSet).hom.app (op W))
      (sectionwiseValue (HodgeAtoms.schemeStackMap q)
        (schemeStack_isDeligneMumford S) (schemeStack_isDeligneMumford X)
        ((spaceEtaleToStackFunctor rS Bsite hSB hSS).obj W) sGlob) =
      (sectionwiseValue (HodgeAtoms.schemeStackMap q)
        (schemeStack_isDeligneMumford S) (schemeStack_isDeligneMumford X)
        ((spaceEtaleToStackFunctor rS Bsite hSB hSS).obj W) sGlob).hom.app
        (op ((spaceEtaleToStackFunctor rX Bsite hSB hSX).obj (qBase.obj W)))
        (canonicalSectionPair q rX rS hr Bsite hSB hSX hSS W) := by
    dsimp only [sectionPairYonedaIso, sectionPairYonedaIsoApp, sectionPairChartEquiv]
    rfl
  refine h1.trans ?_
  have h2 := sectionwiseValue_hom_app_apply (HodgeAtoms.schemeStackMap q)
    (schemeStack_isDeligneMumford S) (schemeStack_isDeligneMumford X)
    ((spaceEtaleToStackFunctor rS Bsite hSB hSS).obj W) sGlob
    (op ((spaceEtaleToStackFunctor rX Bsite hSB hSX).obj (qBase.obj W)))
    (canonicalSectionPair q rX rS hr Bsite hSB hSX hSS W)
  exact h2

end HodgeAtoms.Stack
