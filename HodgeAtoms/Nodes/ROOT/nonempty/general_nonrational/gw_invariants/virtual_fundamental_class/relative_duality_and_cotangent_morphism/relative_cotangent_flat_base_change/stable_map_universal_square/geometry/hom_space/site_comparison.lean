module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import StacksFrontier.AlgebraicGeometry.Spaces.RelativeMorphism
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback.is_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_full
import Mathlib.CategoryTheory.Subfunctor.Image
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

public section

open CategoryTheory Limits Opposite AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open Stacks.AlgebraicGeometry (BigFppfSite BigFppfOver)

namespace HodgeAtoms.Stack

universe u

variable (B : BigFppfSite.{u}) (T : Scheme.{u}) (hT : B.Contains T)

set_option quotPrecheck false in
set_option hygiene false in
/-- The presheaf `V ↦ Hom_T(V ×_T Z, X)` on the category over `T`. -/
local notation "RelHom(" d ", " x ")" =>
  (Over.post (X := T) yoneda ⋙ Over.pullback d ⋙ Over.map d).op ⋙ yoneda.obj (Over.mk x)

set_option quotPrecheck false in
set_option hygiene false in
/-- The restriction to the big site of a presheaf over `T`. -/
local notation "Res(" d ")" => (StacksBridge.spaceRestriction B T hT _ d).toFunctor

set_option quotPrecheck false in
set_option hygiene false in
/-- The inclusion of the restriction into all sections. -/
local notation "ι(" d ")" => (StacksBridge.spaceRestriction B T hT _ d).ι

set_option quotPrecheck false in
set_option hygiene false in
/-- Restriction of presheaves along the functor from the big site to schemes. -/
local notation "R" => (Functor.whiskeringLeft _ _ (Type u)).obj (BigFppfOver.toScheme B T hT).op

variable {B T hT} {Z X : SchemePresheaf.{u}} (d : Z ⟶ yoneda.obj T) (x : X ⟶ yoneda.obj T)

/-- The base change over the big site maps to the restriction of the base change over all
schemes. -/
private noncomputable def siteBaseChange {Q : (BigFppfOver B T hT)ᵒᵖ ⥤ Type u}
    (W : BigFppfOver B T hT) (b : yoneda.obj W ⟶ Q) (z : Res(d) ⟶ Q) :
    pullback b z ⟶ (R).obj (pullback (yoneda.map (B.inclusion.map W.hom)) d) :=
  ((IsPullback.of_hasPullback (yoneda.map (B.inclusion.map W.hom)) d).map R).lift
    (pullback.fst b z ≫ yonedaMap (BigFppfOver.toScheme B T hT) W) (pullback.snd b z ≫ ι(d)) (by
      ext V p
      exact (congrArg B.inclusion.map (Over.w ((pullback.fst b z).app V p))).trans
        ((StacksBridge.mem_spaceRestriction_iff B T hT Z d V _).1
          ((pullback.snd b z).app V p).2).symm)

private theorem siteBaseChange_fst {Q : (BigFppfOver B T hT)ᵒᵖ ⥤ Type u}
    (W : BigFppfOver B T hT) (b : yoneda.obj W ⟶ Q) (z : Res(d) ⟶ Q) :
    siteBaseChange d W b z ≫ (R).map (pullback.fst _ _) =
      pullback.fst b z ≫ yonedaMap (BigFppfOver.toScheme B T hT) W :=
  IsPullback.lift_fst _ _ _ _

private theorem siteBaseChange_snd {Q : (BigFppfOver B T hT)ᵒᵖ ⥤ Type u}
    (W : BigFppfOver B T hT) (b : yoneda.obj W ⟶ Q) (z : Res(d) ⟶ Q) :
    siteBaseChange d W b z ≫ (R).map (pullback.snd _ _) = pullback.snd b z ≫ ι(d) :=
  IsPullback.lift_snd _ _ _ _

/-- The comparison of base changes is natural in the scheme of the big site. -/
private theorem siteBaseChange_map {Q : (BigFppfOver B T hT)ᵒᵖ ⥤ Type u}
    {W₁ W₂ : BigFppfOver B T hT} (g : W₂ ⟶ W₁) (b₁ : yoneda.obj W₁ ⟶ Q) (b₂ : yoneda.obj W₂ ⟶ Q)
    (z : Res(d) ⟶ Q) (m : pullback b₂ z ⟶ pullback b₁ z)
    (hm₁ : m ≫ pullback.fst b₁ z = pullback.fst b₂ z ≫ yoneda.map g)
    (hm₂ : m ≫ pullback.snd b₁ z = pullback.snd b₂ z)
    (h : pullback (yoneda.map (B.inclusion.map W₂.hom)) d ⟶
      pullback (yoneda.map (B.inclusion.map W₁.hom)) d)
    (h₁ : h ≫ pullback.fst _ _ = pullback.fst _ _ ≫
      yoneda.map ((BigFppfOver.toScheme B T hT).map g))
    (h₂ : h ≫ pullback.snd _ _ = pullback.snd _ _) :
    m ≫ siteBaseChange d W₁ b₁ z = siteBaseChange d W₂ b₂ z ≫ (R).map h := by
  apply ((IsPullback.of_hasPullback (yoneda.map (B.inclusion.map W₁.hom)) d).map R).hom_ext
  · have e1 : (m ≫ siteBaseChange d W₁ b₁ z) ≫ (R).map (pullback.fst _ _) =
        pullback.fst b₂ z ≫ yoneda.map g ≫ yonedaMap (BigFppfOver.toScheme B T hT) W₁ :=
      (Category.assoc _ _ _).trans ((congrArg (m ≫ ·) (siteBaseChange_fst d W₁ b₁ z)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hm₁).trans (Category.assoc _ _ _))))
    have e2 : (siteBaseChange d W₂ b₂ z ≫ (R).map h) ≫ (R).map (pullback.fst _ _) =
        pullback.fst b₂ z ≫ yonedaMap (BigFppfOver.toScheme B T hT) W₂ ≫
          (R).map (yoneda.map ((BigFppfOver.toScheme B T hT).map g)) :=
      (Category.assoc _ _ _).trans ((congrArg (siteBaseChange d W₂ b₂ z ≫ ·)
        (((R).map_comp _ _).symm.trans ((congrArg (R).map h₁).trans ((R).map_comp _ _)))).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          (siteBaseChange_fst d W₂ b₂ z)).trans (Category.assoc _ _ _))))
    refine e1.trans (Eq.trans (congrArg (pullback.fst b₂ z ≫ ·) ?_) e2.symm)
    ext V v
    exact (BigFppfOver.toScheme B T hT).map_comp v g
  · have e1 : (m ≫ siteBaseChange d W₁ b₁ z) ≫ (R).map (pullback.snd _ _) =
        pullback.snd b₂ z ≫ ι(d) :=
      (Category.assoc _ _ _).trans ((congrArg (m ≫ ·) (siteBaseChange_snd d W₁ b₁ z)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hm₂)))
    have e2 : (siteBaseChange d W₂ b₂ z ≫ (R).map h) ≫ (R).map (pullback.snd _ _) =
        pullback.snd b₂ z ≫ ι(d) :=
      (Category.assoc _ _ _).trans ((congrArg (siteBaseChange d W₂ b₂ z ≫ ·)
        (((R).map_comp _ _).symm.trans (congrArg (R).map h₂))).trans
          (siteBaseChange_snd d W₂ b₂ z))
    exact e1.trans e2.symm

/-- A section of the restricted base change gives a map of the big site to `W`. -/
private noncomputable def restrictionToSite (W : BigFppfOver B T hT) :
    Res(pullback.snd (yoneda.map (B.inclusion.map W.hom)) d ≫ d) ⟶ yoneda.obj W where
  app V := ↾fun p => Over.homMk (ObjectProperty.homMk
    ((pullback.fst (yoneda.map (B.inclusion.map W.hom)) d).app _ p.1)) (by
      apply B.inclusion.map_injective
      have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.condition (f := yoneda.map (B.inclusion.map W.hom)) (g := d)) _) p.1
      exact h1.trans ((StacksBridge.mem_spaceRestriction_iff B T hT _ _ V _).1 p.2))
  naturality V V' f := by
    ext p
    apply Over.OverMorphism.ext
    apply B.inclusion.map_injective
    exact NatTrans.naturality_apply (pullback.fst (yoneda.map (B.inclusion.map W.hom)) d)
      ((BigFppfOver.toScheme B T hT).map f.unop).op p.1

private theorem restrictionToSite_comp (W : BigFppfOver B T hT) :
    restrictionToSite d W ≫ yonedaMap (BigFppfOver.toScheme B T hT) W =
      ι(pullback.snd (yoneda.map (B.inclusion.map W.hom)) d ≫ d) ≫ (R).map (pullback.fst _ _) := by
  ext V p
  rfl

/-- The restriction of the base change over all schemes maps to the base change over the big
site. -/
private noncomputable def restrictionToBaseChange {Q : (BigFppfOver B T hT)ᵒᵖ ⥤ Type u}
    (hQ : IsTerminal Q) (W : BigFppfOver B T hT) (b : yoneda.obj W ⟶ Q) (z : Res(d) ⟶ Q) :
    Res(pullback.snd (yoneda.map (B.inclusion.map W.hom)) d ≫ d) ⟶ pullback b z :=
  pullback.lift (restrictionToSite d W)
    (Subfunctor.lift (ι(pullback.snd (yoneda.map (B.inclusion.map W.hom)) d ≫ d) ≫
      (R).map (pullback.snd _ _)) (by
        rintro V _ ⟨p, rfl⟩
        have hp := (StacksBridge.mem_spaceRestriction_iff B T hT _
          (pullback.snd (yoneda.map (B.inclusion.map W.hom)) d ≫ d) V p.1).1 p.2
        exact (StacksBridge.mem_spaceRestriction_iff B T hT Z d V _).2 hp)) (hQ.hom_ext _ _)

private theorem restrictionToBaseChange_fst {Q : (BigFppfOver B T hT)ᵒᵖ ⥤ Type u}
    (hQ : IsTerminal Q) (W : BigFppfOver B T hT) (b : yoneda.obj W ⟶ Q) (z : Res(d) ⟶ Q) :
    restrictionToBaseChange d hQ W b z ≫ pullback.fst b z = restrictionToSite d W := by
  unfold restrictionToBaseChange
  exact pullback.lift_fst _ _ _

private theorem restrictionToBaseChange_snd {Q : (BigFppfOver B T hT)ᵒᵖ ⥤ Type u}
    (hQ : IsTerminal Q) (W : BigFppfOver B T hT) (b : yoneda.obj W ⟶ Q) (z : Res(d) ⟶ Q) :
    (restrictionToBaseChange d hQ W b z ≫ pullback.snd b z) ≫ ι(d) =
      ι(pullback.snd (yoneda.map (B.inclusion.map W.hom)) d ≫ d) ≫ (R).map (pullback.snd _ _) := by
  unfold restrictionToBaseChange
  rw [pullback.lift_snd]
  exact Subfunctor.lift_ι _ _

private theorem restrictionToBaseChange_comp {Q : (BigFppfOver B T hT)ᵒᵖ ⥤ Type u}
    (hQ : IsTerminal Q) (W : BigFppfOver B T hT) (b : yoneda.obj W ⟶ Q) (z : Res(d) ⟶ Q) :
    restrictionToBaseChange d hQ W b z ≫ siteBaseChange d W b z =
      ι(pullback.snd (yoneda.map (B.inclusion.map W.hom)) d ≫ d) := by
  apply ((IsPullback.of_hasPullback (yoneda.map (B.inclusion.map W.hom)) d).map R).hom_ext
  · exact (Category.assoc _ _ _).trans ((congrArg (restrictionToBaseChange d hQ W b z ≫ ·)
      (siteBaseChange_fst d W b z)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ yonedaMap (BigFppfOver.toScheme B T hT) W)
          (restrictionToBaseChange_fst d hQ W b z)).trans (restrictionToSite_comp d W))))
  · exact (Category.assoc _ _ _).trans ((congrArg (restrictionToBaseChange d hQ W b z ≫ ·)
      (siteBaseChange_snd d W b z)).trans ((Category.assoc _ _ _).symm.trans
        (restrictionToBaseChange_snd d hQ W b z)))

/-- The comparison of base changes lands in the restriction. -/
private theorem siteBaseChange_mem {Q : (BigFppfOver B T hT)ᵒᵖ ⥤ Type u}
    (W : BigFppfOver B T hT) (b : yoneda.obj W ⟶ Q) (z : Res(d) ⟶ Q) (V : (BigFppfOver B T hT)ᵒᵖ)
    (p : (pullback b z).obj V) : (siteBaseChange d W b z).app V p ∈
      (StacksBridge.spaceRestriction B T hT _
        (pullback.snd (yoneda.map (B.inclusion.map W.hom)) d ≫ d)).obj V := by
  rw [StacksBridge.mem_spaceRestriction_iff]
  have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (siteBaseChange_snd d W b z) V) p
  exact (congrArg (d.app _) h1).trans ((StacksBridge.mem_spaceRestriction_iff B T hT Z d V _).1
    ((pullback.snd b z).app V p).2)

/-- The two comparisons of base changes are inverse to each other. -/
private theorem restrictionToBaseChange_siteBaseChange {Q : (BigFppfOver B T hT)ᵒᵖ ⥤ Type u}
    (hQ : IsTerminal Q) (W : BigFppfOver B T hT) (b : yoneda.obj W ⟶ Q) (z : Res(d) ⟶ Q)
    (V : (BigFppfOver B T hT)ᵒᵖ) (p : (pullback b z).obj V) :
    (restrictionToBaseChange d hQ W b z).app V
      ⟨(siteBaseChange d W b z).app V p, siteBaseChange_mem d W b z V p⟩ = p := by
  have hpb := (IsPullback.of_hasPullback b z).map ((evaluation _ (Type u)).obj V)
  refine Types.ext_of_isPullback hpb ?_ ?_
  · have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.lift_fst (restrictionToSite d W) _ (hQ.hom_ext _ _) :
        restrictionToBaseChange d hQ W b z ≫ pullback.fst b z = _) V)
      ⟨(siteBaseChange d W b z).app V p, siteBaseChange_mem d W b z V p⟩
    refine h1.trans ?_
    apply Over.OverMorphism.ext
    apply B.inclusion.map_injective
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (siteBaseChange_fst d W b z) V) p
  · have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.lift_snd (restrictionToSite d W) _ (hQ.hom_ext _ _) :
        restrictionToBaseChange d hQ W b z ≫ pullback.snd b z = _) V)
      ⟨(siteBaseChange d W b z).app V p, siteBaseChange_mem d W b z V p⟩
    refine h1.trans ?_
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (siteBaseChange_snd d W b z) V) p

/-- The base change of an étale presentation whose scheme lies in the big site again has its
scheme in the big site. -/
private theorem exists_presentation_baseChange (π : EtalePresentation Z) (hπ : B.Contains π.U)
    (W : BigFppfOver B T hT) :
    ∃ πW : EtalePresentation (pullback (yoneda.map (B.inclusion.map W.hom)) d),
      B.Contains πW.U := by
  let f := B.inclusion.map W.hom
  let r : π.U ⟶ T := yoneda.preimage (π.a ≫ d)
  have hr : yoneda.map r = π.a ≫ d := yoneda.map_preimage _
  let c : yoneda.obj (pullback f r) ⟶ pullback (yoneda.map f) d :=
    pullback.lift (yoneda.map (pullback.fst f r)) (yoneda.map (pullback.snd f r) ≫ π.a) (by
      rw [Category.assoc, ← hr, ← yoneda.map_comp, ← yoneda.map_comp, pullback.condition])
  have sq : IsPullback c (yoneda.map (pullback.snd f r)) (pullback.snd (yoneda.map f) d) π.a := by
    have hout : IsPullback (c ≫ pullback.fst (yoneda.map f) d) (yoneda.map (pullback.snd f r))
        (yoneda.map f) (π.a ≫ d) := by
      rw [pullback.lift_fst, ← hr]
      exact (IsPullback.of_hasPullback f r).map yoneda
    exact (IsPullback.paste_horiz_iff (IsPullback.of_hasPullback (yoneda.map f) d)
      (pullback.lift_snd _ _ _)).mp hout
  have hEt : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange _
  have hSurj : (MorphismProperty.presheaf @Surjective.{u}).IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange _
  exact ⟨⟨pullback f r, c,
    ⟨(MorphismProperty.presheaf @Etale.{u}).of_isPullback sq.flip π.isEtaleAtlas.etale,
      (MorphismProperty.presheaf @Surjective.{u}).of_isPullback sq.flip
        π.isEtaleAtlas.surjective⟩⟩,
    Stacks.AlgebraicGeometry.Scheme.size_pullback_lt f r W.left.property hπ⟩

variable {Q : (BigFppfOver B T hT)ᵒᵖ ⥤ Type u} (hQ : IsTerminal Q) (z : Res(d) ⟶ Q)
  (y : Res(x) ⟶ Q)

/-- The base change followed by a morphism `W ×_T Z ⟶ X` over `T` lands in the restriction of
`X`. -/
private theorem siteBaseChange_comp_range_le (W : BigFppfOver B T hT) (b : yoneda.obj W ⟶ Q)
    (φ : (RelHom(d, x)).obj (op (Over.mk (B.inclusion.map W.hom)))) :
    Subfunctor.range (siteBaseChange d W b z ≫ (R).map φ.left) ≤
      StacksBridge.spaceRestriction B T hT X x := by
  rintro V _ ⟨p, rfl⟩
  have h : φ.left ≫ x = pullback.snd (yoneda.map (B.inclusion.map W.hom)) d ≫ d := Over.w φ
  exact (StacksBridge.mem_spaceRestriction_iff B T hT X x V _).2
    ((ConcreteCategory.congr_hom (NatTrans.congr_app h _) _).trans
      ((StacksBridge.mem_spaceRestriction_iff B T hT _ _ V _).1
        (siteBaseChange_mem d W b z V p)))

/-- The relative morphism over the big site given by a morphism `W ×_T Z ⟶ X` over `T`. -/
private noncomputable def relHomToRelativeMorphism (W : BigFppfOver B T hT)
    (φ : (RelHom(d, x)).obj (op (Over.mk (B.inclusion.map W.hom)))) :
    Stacks.AlgebraicGeometry.Space.RelativeMorphism B T hT Res(d) Res(x) Q z y (yoneda.obj W) where
  base := hQ.from _
  morphism := Subfunctor.lift (siteBaseChange d W (hQ.from _) z ≫ (R).map φ.left)
    (siteBaseChange_comp_range_le d x z W (hQ.from _) φ)
  commutes := hQ.hom_ext _ _

private theorem relHomToRelativeMorphism_comp (W : BigFppfOver B T hT)
    (φ : (RelHom(d, x)).obj (op (Over.mk (B.inclusion.map W.hom)))) :
    (relHomToRelativeMorphism d x hQ z y W φ).morphism ≫ ι(x) =
      siteBaseChange d W (hQ.from _) z ≫ (R).map φ.left := by
  unfold relHomToRelativeMorphism
  exact Subfunctor.lift_ι _ (siteBaseChange_comp_range_le d x z W (hQ.from _) φ)

include hQ in
/-- A relative morphism is determined by its composite with the inclusion of the restriction. -/
private theorem relativeMorphism_eq (W : BigFppfOver B T hT)
    (φ : pullback (yoneda.map (B.inclusion.map W.hom)) d ⟶ X)
    (r r' : Stacks.AlgebraicGeometry.Space.RelativeMorphism B T hT Res(d) Res(x) Q z y
      (yoneda.obj W))
    (h : r.morphism ≫ ι(x) = siteBaseChange d W r.base z ≫ (R).map φ)
    (h' : r'.morphism ≫ ι(x) = siteBaseChange d W r'.base z ≫ (R).map φ) : r = r' := by
  obtain ⟨b, m, hm⟩ := r
  obtain ⟨b', m', hm'⟩ := r'
  obtain rfl : b = b' := hQ.hom_ext _ _
  obtain rfl : m = m' := (cancel_mono ι(x)).1 (h.trans h'.symm)
  rfl

/-- Equal relative morphisms have equal composites with the inclusion of the restriction. -/
private theorem relativeMorphism_comp_eq (W : BigFppfOver B T hT)
    (φ φ' : pullback (yoneda.map (B.inclusion.map W.hom)) d ⟶ X)
    {r r' : Stacks.AlgebraicGeometry.Space.RelativeMorphism B T hT Res(d) Res(x) Q z y
      (yoneda.obj W)} (h : r = r')
    (hr : r.morphism ≫ ι(x) = siteBaseChange d W r.base z ≫ (R).map φ)
    (hr' : r'.morphism ≫ ι(x) = siteBaseChange d W r'.base z ≫ (R).map φ') :
    siteBaseChange d W r.base z ≫ (R).map φ = siteBaseChange d W r.base z ≫ (R).map φ' := by
  subst h
  exact hr.symm.trans hr'

/-- Restricting to the big site is a bijection from the morphisms `W ×_T Z ⟶ X` over `T` to the
relative morphisms. -/
private theorem relHomToRelativeMorphism_bijective (hZ : Presheaf.IsSheaf Scheme.fppfTopology Z)
    (hX : Presheaf.IsSheaf Scheme.fppfTopology X) (π : EtalePresentation Z)
    (hπ : B.Contains π.U) (W : BigFppfOver B T hT) :
    Function.Bijective (relHomToRelativeMorphism d x hQ z y W) := by
  obtain ⟨πW, hπW⟩ := exists_presentation_baseChange d π hπ W
  have hP : Presheaf.IsSheaf Scheme.fppfTopology
      (pullback (yoneda.map (B.inclusion.map W.hom)) d) :=
    isSheaf_pullback Scheme.fppfTopology _ _ (Scheme.fppfTopology.yoneda.obj _).property hZ
      (Scheme.fppfTopology.yoneda.obj _).property
  constructor
  · intro φ φ' h
    have h1 : siteBaseChange d W (hQ.from _) z ≫ (R).map φ.left =
        siteBaseChange d W (hQ.from _) z ≫ (R).map φ'.left :=
      relativeMorphism_comp_eq d x z y W φ.left φ'.left h
        (relHomToRelativeMorphism_comp d x hQ z y W φ)
        (relHomToRelativeMorphism_comp d x hQ z y W φ')
    have h2 : ι(pullback.snd (yoneda.map (B.inclusion.map W.hom)) d ≫ d) ≫ (R).map φ.left =
        ι(pullback.snd (yoneda.map (B.inclusion.map W.hom)) d ≫ d) ≫ (R).map φ'.left := by
      have h3 := restrictionToBaseChange_comp d hQ W (hQ.from _) z
      exact (congrArg (· ≫ (R).map φ.left) h3).symm.trans ((Category.assoc _ _ _).trans
        ((congrArg (restrictionToBaseChange d hQ W (hQ.from _) z ≫ ·) h1).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (R).map φ'.left) h3))))
    have hw : φ.left ≫ x = pullback.snd (yoneda.map (B.inclusion.map W.hom)) d ≫ d := Over.w φ
    have hw' : φ'.left ≫ x = pullback.snd (yoneda.map (B.inclusion.map W.hom)) d ≫ d := Over.w φ'
    obtain ⟨f, -, huniq⟩ := StacksBridge.existsUnique_hom_of_spaceRestriction B T hT hP hX
      (pullback.snd (yoneda.map (B.inclusion.map W.hom)) d ≫ d) x πW hπW
      (Subfunctor.lift (ι(pullback.snd (yoneda.map (B.inclusion.map W.hom)) d ≫ d) ≫
        (R).map φ.left) (by
          rintro V _ ⟨p, rfl⟩
          exact (StacksBridge.mem_spaceRestriction_iff B T hT X x V _).2
            ((ConcreteCategory.congr_hom (NatTrans.congr_app hw _) _).trans
              ((StacksBridge.mem_spaceRestriction_iff B T hT _ _ V _).1 p.2))))
    apply Over.OverMorphism.ext
    exact (huniq φ.left ⟨hw, fun V p => rfl⟩).trans (huniq φ'.left ⟨hw', fun V p => by
      have h3 := ConcreteCategory.congr_hom (NatTrans.congr_app h2 V) p
      exact h3⟩).symm
  · intro r
    obtain ⟨f, ⟨hf, hfr⟩, -⟩ := StacksBridge.existsUnique_hom_of_spaceRestriction B T hT hP hX
      (pullback.snd (yoneda.map (B.inclusion.map W.hom)) d ≫ d) x πW hπW
      (restrictionToBaseChange d hQ W r.base z ≫ r.morphism)
    refine ⟨Over.homMk f hf, relativeMorphism_eq d x hQ z y W f _ r
      (relHomToRelativeMorphism_comp d x hQ z y W _) ?_⟩
    ext V p
    have h1 := hfr V ⟨(siteBaseChange d W r.base z).app V p, siteBaseChange_mem d W r.base z V p⟩
    refine Eq.trans ?_ h1
    exact congrArg (fun q => (r.morphism.app V q).1)
      (restrictionToBaseChange_siteBaseChange d hQ W r.base z V p).symm

include hQ in
/-- On a big site containing `T` and a presentation of `Z`, the morphisms `W ×_T Z ⟶ X` over `T`
correspond to the relative morphisms from the restriction of `Z` to that of `X`, compatibly with
restriction in `W`. -/
theorem exists_relHom_equiv_relativeMorphism (hZ : Presheaf.IsSheaf Scheme.fppfTopology Z)
    (hX : Presheaf.IsSheaf Scheme.fppfTopology X) (π : EtalePresentation Z)
    (hπ : B.Contains π.U) :
    ∃ e : ∀ W : BigFppfOver B T hT, (RelHom(d, x)).obj (op (Over.mk (B.inclusion.map W.hom))) ≃
        Stacks.AlgebraicGeometry.Space.RelativeMorphism B T hT Res(d) Res(x) Q z y (yoneda.obj W),
      ∀ {W₁ W₂ : BigFppfOver B T hT} (g : W₂ ⟶ W₁)
        (φ : (RelHom(d, x)).obj (op (Over.mk (B.inclusion.map W₁.hom)))),
        e W₂ ((RelHom(d, x)).map (Over.homMk ((BigFppfOver.toScheme B T hT).map g)
          (congrArg B.inclusion.map (Over.w g)) :
            Over.mk (B.inclusion.map W₂.hom) ⟶ Over.mk (B.inclusion.map W₁.hom)).op φ) =
          Stacks.AlgebraicGeometry.Space.RelativeMorphism.restrict (yoneda.map g) (e W₁ φ) := by
  refine ⟨fun W => Equiv.ofBijective _
    (relHomToRelativeMorphism_bijective d x hQ z y hZ hX π hπ W), ?_⟩
  intro W₁ W₂ g φ
  let h : pullback (yoneda.map (B.inclusion.map W₂.hom)) d ⟶
      pullback (yoneda.map (B.inclusion.map W₁.hom)) d :=
    pullback.lift (pullback.fst _ _ ≫ yoneda.map ((BigFppfOver.toScheme B T hT).map g))
      (pullback.snd _ _) (by
        rw [Category.assoc, ← yoneda.map_comp, ← pullback.condition]
        exact congrArg (fun k => pullback.fst _ _ ≫ yoneda.map k)
          (congrArg B.inclusion.map (Over.w g)))
  refine relativeMorphism_eq d x hQ z y W₂ (h ≫ φ.left) _ _
    (relHomToRelativeMorphism_comp d x hQ z y W₂ _) ?_
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (relHomToRelativeMorphism_comp d x hQ z y W₁ φ)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (R).map φ.left) (siteBaseChange_map d g (hQ.from _)
        (yoneda.map g ≫ hQ.from _) z _ (pullback.lift_fst _ _ _)
        ((pullback.lift_snd _ _ _).trans (Category.comp_id _)) h
        (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _))).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((R).map_comp _ _).symm)))))

end HodgeAtoms.Stack
