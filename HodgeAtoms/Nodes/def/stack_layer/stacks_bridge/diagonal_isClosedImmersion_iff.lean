module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativeProperty
public import StacksFrontier.AlgebraicGeometry.Spaces.UniversallyClosed
import StacksFrontier.AlgebraicGeometry.Spaces.ProperSmallerBase
public import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartSmallerBase
import StacksFrontier.AlgebraicGeometry.Spaces.ClosedImmersionSmallerBase
import StacksFrontier.AlgebraicGeometry.Descent.ClosedImmersionEtaleDescent
import StacksFrontier.AlgebraicGeometry.Descent.ClosedImmersionEffectiveDescent
import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Descent

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- Step of `isSeparatedHom_iff_isSeparated_spaceRestriction`: the diagonal of `q` is a
closed immersion of presheaves on all schemes exactly when the diagonal of the structural
morphism of the restriction of `F` to the big fppf site of `U.left.obj` is a closed
immersion of algebraic spaces there. Both sides reduce to the atlas-pair chart
`π.U ×_{U.left.obj} π.U`. -/
theorem diagonal_isClosedImmersion_iff (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (F : SchemePresheaf.{u})
    (hF : Spaces.IsAlgebraicSpace F) (q : F ⟶ yoneda.obj U.left.obj)
    (π : EtalePresentation F) (hπ : B.Contains π.U)
    (hG : Stacks.AlgebraicGeometry.IsAlgebraicSpace B U.left.obj U.left.property
      (spaceRestriction B U.left.obj U.left.property F q).toFunctor) :
    MorphismProperty.presheaf @IsClosedImmersion (pullback.diagonal q) ↔
      Stacks.AlgebraicGeometry.Space.IsClosedImmersion B U.left.obj U.left.property
        (pullback.diagonal (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
          (spaceRestriction B U.left.obj U.left.property F q).toFunctor)) := by
  haveI : MorphismProperty.RespectsIso (@IsClosedImmersion.{u} : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  -- A pullback square of presheaves of sets which is a pullback at every object is a pullback.
  have pb_of_app : ∀ {C : Type (u + 1)} [Category.{u} C] {P X2 X3 X4 : Cᵒᵖ ⥤ Type u}
      {t : P ⟶ X2} {l : P ⟶ X3} {r : X2 ⟶ X4} {b : X3 ⟶ X4} (_w : t ≫ r = l ≫ b)
      (h : ∀ T, IsPullback (t.app T) (l.app T) (r.app T) (b.app T)), IsPullback t l r b := by
    intro C _ P X2 X3 X4 t l r b w h
    refine IsPullback.of_isLimit' ⟨w⟩ ?_
    apply evaluationJointlyReflectsLimits
    intro T
    refine IsLimit.equivOfNatIsoOfIso ?_ _ _ ?_ (h T).isLimit
    · exact cospanIsoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    · refine Cone.ext (Iso.refl _) ?_
      rintro (_ | _ | _)
      all_goals cat_disch
  -- The pullback of the absolute diagonal along a pair of sections lying over `q` is the
  -- pullback of the relative diagonal along the corresponding point of the fibre product.
  have diag_q_of_diag : ∀ (T : Scheme.{u}) (s1 s2 : yoneda.obj T ⟶ F)
      (hs : s1 ≫ q = s2 ≫ q) (W : Scheme.{u}) (fstW : yoneda.obj W ⟶ F) (w : W ⟶ T),
      IsPullback fstW (yoneda.map w) (diag F) (prod.lift s1 s2) →
      IsPullback fstW (yoneda.map w) (pullback.diagonal q) (pullback.lift s1 s2 hs) := by
    intro T s1 s2 hs W fstW w hpb
    have hcomm : fstW ≫ pullback.diagonal q =
        yoneda.map w ≫ pullback.lift s1 s2 hs := by
      apply pullback.hom_ext
      · have h := congrArg (· ≫ prod.fst) hpb.w
        simpa using h
      · have h := congrArg (· ≫ prod.snd) hpb.w
        simpa using h
    refine pb_of_app hcomm (fun S => ?_)
    have hT := hpb.map ((evaluation _ _).obj S)
    rw [Types.isPullback_iff] at hT ⊢
    refine ⟨?_, ?_, ?_⟩
    · have h := congrArg (fun f : yoneda.obj W ⟶ pullback q q => f.app S) hcomm
      simpa using h
    · intro a1 a2 ha
      exact hT.2.1 a1 a2 ha
    · intro b1 b2 hb
      have hb1 : b1 = s1.app S b2 := by
        have h := congrArg ((pullback.fst q q).app S) hb
        simp only [← types_comp_apply, ← NatTrans.comp_app, pullback.diagonal_fst,
          pullback.lift_fst] at h
        simpa using h
      have hb2 : b1 = s2.app S b2 := by
        have h := congrArg ((pullback.snd q q).app S) hb
        simp only [← types_comp_apply, ← NatTrans.comp_app, pullback.diagonal_snd,
          pullback.lift_snd] at h
        simpa using h
      obtain ⟨a, ha1, ha2⟩ := hT.2.2 b1 b2 (by
        show (diag F).app S b1 = (prod.lift s1 s2).app S b2
        ext <;> simp [← types_comp_apply, ← NatTrans.comp_app, ← hb1, ← hb2])
      exact ⟨a, ha1, ha2⟩
  -- A pullback of the relative diagonal along a point lying over the site, computed over
  -- all schemes by a scheme in the site, restricts to a pullback on the site.
  have restrict_pb : ∀ (Tsite : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property)
      (x1 x2 : (spaceRestriction B U.left.obj U.left.property F q).toFunctor.obj (op Tsite))
      (W : Scheme.{u}) (w : W ⟶ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).obj Tsite)
      (fstW : yoneda.obj W ⟶ F),
      IsPullback fstW (yoneda.map w) (pullback.diagonal q)
          (pullback.lift (yonedaEquiv.symm x1.1 :
                yoneda.obj ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).obj Tsite) ⟶ F)
              (yonedaEquiv.symm x2.1 :
                yoneda.obj ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).obj Tsite) ⟶ F) (by
            have h1 := (mem_spaceRestriction_iff B U.left.obj U.left.property F q
              (op Tsite) x1.1).1 x1.2
            have h2 := (mem_spaceRestriction_iff B U.left.obj U.left.property F q
              (op Tsite) x2.1).1 x2.2
            apply yonedaEquiv.injective
            simp [yonedaEquiv]
            exact h1.trans h2.symm)) →
      ∃ (Wsite : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property)
        (ε : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).obj Wsite ≅ W)
        (wsite : Wsite ⟶ Tsite)
        (fstWsite : yoneda.obj Wsite ⟶
          (spaceRestriction B U.left.obj U.left.property F q).toFunctor),
        ε.hom ≫ w = (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map wsite ∧
        ∀ (gsite : yoneda.obj Tsite ⟶ pullback
            (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
              (spaceRestriction B U.left.obj U.left.property F q).toFunctor)
            (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
              (spaceRestriction B U.left.obj U.left.property F q).toFunctor)),
          gsite ≫ pullback.fst _ _ = yonedaEquiv.symm x1 →
          gsite ≫ pullback.snd _ _ = yonedaEquiv.symm x2 →
          IsPullback fstWsite (yoneda.map wsite)
            (pullback.diagonal (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
              (spaceRestriction B U.left.obj U.left.property F q).toFunctor)) gsite := by
    intro Tsite x1 x2 W w fstW hpb
    have hmono_yon : Mono (yoneda.map w) := by
      rw [← hpb.isoPullback_hom_snd]
      infer_instance
    have hmono_w : Mono w := ⟨fun {Z} {f g} h => yoneda.map_injective
      ((cancel_mono (yoneda.map w)).mp (by rw [← Functor.map_comp, ← Functor.map_comp, h]))⟩
    obtain ⟨Wsite, wsite, ε, hε⟩ := Stacks.AlgebraicGeometry.exists_mono_bigFppfOver Tsite w hmono_w
    have hfst1 : fstW = yoneda.map w ≫ yonedaEquiv.symm x1.1 := by
      have h := congrArg (· ≫ pullback.fst q q) hpb.w
      simpa using h
    have hfst2 : fstW = yoneda.map w ≫ yonedaEquiv.symm x2.1 := by
      have h := congrArg (· ≫ pullback.snd q q) hpb.w
      simpa using h
    have hmem1 := (mem_spaceRestriction_iff B U.left.obj U.left.property F q (op Tsite) x1.1).1 x1.2
    have hmem2 := (mem_spaceRestriction_iff B U.left.obj U.left.property F q (op Tsite) x2.1).1 x2.2
    have hsec1 : (yonedaEquiv.symm x1.1 : yoneda.obj
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).obj Tsite) ⟶ F) ≫ q =
      yoneda.map (B.inclusion.map Tsite.hom) := by
      apply yonedaEquiv.injective
      simp [yonedaEquiv]
      exact hmem1
    have hq1 : (ConcreteCategory.hom (q.app (op W))) (yonedaEquiv fstW) =
        w ≫ B.inclusion.map Tsite.hom := by
      have heq : yonedaEquiv fstW = F.map w.op x1.1 := by
        rw [hfst1]; simp [yonedaEquiv]
      have hnat : (ConcreteCategory.hom (q.app (op W))) (F.map w.op x1.1) =
          yonedaEquiv (yoneda.map w ≫ yonedaEquiv.symm x1.1 ≫ q) := by
        simp [yonedaEquiv]
      rw [heq, hnat, hsec1]
      simp [yonedaEquiv, ← Functor.map_comp]
    have hw1 : B.inclusion.map Wsite.hom =
        ε.hom ≫ w ≫ B.inclusion.map Tsite.hom := by
      calc B.inclusion.map Wsite.hom
          = B.inclusion.map (wsite.left ≫ Tsite.hom) :=
            congrArg B.inclusion.map (Over.w wsite).symm
        _ = (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map wsite ≫
            B.inclusion.map Tsite.hom := by
          show B.inclusion.map (wsite.left ≫ Tsite.hom) =
            B.inclusion.map wsite.left ≫ B.inclusion.map Tsite.hom
          rw [Functor.map_comp]
        _ = ε.hom ≫ w ≫ B.inclusion.map Tsite.hom := by rw [← hε, Category.assoc]
    have hsWmem : F.map ε.hom.op (yonedaEquiv fstW) ∈
        (spaceRestriction B U.left.obj U.left.property F q).obj (op Wsite) := by
      have hmorph : yonedaEquiv.symm (F.map ε.hom.op (yonedaEquiv fstW)) ≫ q =
          yoneda.map (B.inclusion.map Wsite.hom) := by
        rw [← yonedaEquiv_symm_naturality_left]
        simp only [Equiv.symm_apply_apply]
        rw [hfst1, ← Category.assoc, ← yoneda.map_comp, Category.assoc, hsec1,
          ← yoneda.map_comp, Category.assoc, ← hw1]
      rw [mem_spaceRestriction_iff]
      have h2 := congrArg yonedaEquiv hmorph
      simpa [yonedaEquiv] using h2
    set fstWsite : yoneda.obj Wsite ⟶
        (spaceRestriction B U.left.obj U.left.property F q).toFunctor :=
      yonedaEquiv.symm ⟨F.map ε.hom.op (yonedaEquiv fstW), hsWmem⟩ with hfstWsite_def
    have hfstWsite_eq : yonedaEquiv fstWsite =
        ⟨F.map ε.hom.op (yonedaEquiv fstW), hsWmem⟩ :=
      Equiv.apply_symm_apply _ _
    refine ⟨Wsite, ε, wsite, fstWsite, hε, ?_⟩
    intro gsite hg1 hg2
    have hcomm : fstWsite ≫ pullback.diagonal
          (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
            (spaceRestriction B U.left.obj U.left.property F q).toFunctor) =
        yoneda.map wsite ≫ gsite := by
      apply pullback.hom_ext
      · simp only [Category.assoc, pullback.diagonal_fst, Category.comp_id, hg1]
        apply yonedaEquiv.injective
        apply Subtype.ext
        rw [hfstWsite_eq]
        simp [hfst1, yonedaEquiv, ← types_comp_apply, ← F.map_comp, ← op_comp, hε]
      · simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id, hg2]
        apply yonedaEquiv.injective
        apply Subtype.ext
        rw [hfstWsite_eq]
        simp [hfst2, yonedaEquiv, ← types_comp_apply, ← F.map_comp, ← op_comp, hε]
    refine pb_of_app hcomm (fun Ssite => ?_)
    have hT := hpb.map ((evaluation _ _).obj
      (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).obj Ssite.unop)))
    rw [Types.isPullback_iff] at hT ⊢
    refine ⟨?_, ?_, ?_⟩
    · have h := congrArg (fun f : yoneda.obj Wsite ⟶ pullback
          (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
            (spaceRestriction B U.left.obj U.left.property F q).toFunctor)
          (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
            (spaceRestriction B U.left.obj U.left.property F q).toFunctor) => f.app Ssite) hcomm
      simpa using h
    · intro a1 a2 ha
      obtain ⟨ha1, ha2⟩ := ha
      have hk : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map a1 ≫ ε.hom =
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map a2 ≫ ε.hom := by
        apply hT.2.1
        constructor
        · have hfst_app : ∀ (k : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).obj
              Ssite.unop ⟶ W),
              fstW.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).obj
                Ssite.unop)) k = F.map k.op (fstW.app (op W) (𝟙 W)) :=
            fun k => by rw [← NatTrans.naturality_apply]; simp
          show fstW.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).obj
                Ssite.unop))
              ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map a1 ≫ ε.hom) =
            fstW.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).obj
                Ssite.unop))
              ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map a2 ≫ ε.hom)
          rw [hfst_app, hfst_app]
          have hfstWsite_app : ∀ (ai : Ssite.unop ⟶ Wsite),
              (fstWsite.app Ssite ai).1 =
                F.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map ai).op
                  (F.map ε.hom.op (yonedaEquiv fstW)) := by
            intro ai
            have h := (NatTrans.naturality_apply fstWsite ai.op (𝟙 Wsite)).symm
            have h2 : fstWsite.app (op Wsite) (𝟙 Wsite) =
                ⟨F.map ε.hom.op (yonedaEquiv fstW), hsWmem⟩ := hfstWsite_eq
            rw [h2] at h
            exact congrArg Subtype.val h
          have h1 := congrArg Subtype.val ha1
          rw [hfstWsite_app, hfstWsite_app] at h1
          simp only [← types_comp_apply, ← F.map_comp] at h1
          exact h1
        · have h2 := congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map ha2
          simp [← Functor.map_comp, hε] at h2 ⊢
          exact h2
      have hk2 : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map a1 =
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map a2 :=
        (cancel_mono ε.hom).mp hk
      exact (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map_injective hk2
    · intro a b hab
      have hab1 : a.1 = F.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map b).op x1.1 := by
        have h := congrArg Subtype.val (congrArg ((pullback.fst
          (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
            (spaceRestriction B U.left.obj U.left.property F q).toFunctor)
          (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
            (spaceRestriction B U.left.obj U.left.property F q).toFunctor)).app Ssite) hab)
        simp only [← types_comp_apply, ← NatTrans.comp_app, pullback.diagonal_fst, hg1] at h
        simpa [hfstWsite_eq, yonedaEquiv] using h
      have hab2 : a.1 = F.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map b).op x2.1 := by
        have h := congrArg Subtype.val (congrArg ((pullback.snd
          (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
            (spaceRestriction B U.left.obj U.left.property F q).toFunctor)
          (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
            (spaceRestriction B U.left.obj U.left.property F q).toFunctor)).app Ssite) hab)
        simp only [← types_comp_apply, ← NatTrans.comp_app, pullback.diagonal_snd, hg2] at h
        simpa [hfstWsite_eq, yonedaEquiv] using h
      have hmorph : (yonedaEquiv.symm a.1 :
          yoneda.obj ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).obj Ssite.unop) ⟶ F) ≫
        pullback.diagonal q =
          (yonedaEquiv.symm ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map b) :
            yoneda.obj ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).obj Ssite.unop) ⟶
              yoneda.obj ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).obj Tsite)) ≫
            pullback.lift (yonedaEquiv.symm x1.1 :
                yoneda.obj ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).obj Tsite) ⟶ F)
              (yonedaEquiv.symm x2.1 :
                yoneda.obj ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).obj Tsite) ⟶ F) (by
              have h1 := (mem_spaceRestriction_iff B U.left.obj U.left.property F q
                (op Tsite) x1.1).1 x1.2
              have h2 := (mem_spaceRestriction_iff B U.left.obj U.left.property F q
                (op Tsite) x2.1).1 x2.2
              apply yonedaEquiv.injective
              simp [yonedaEquiv]
              exact h1.trans h2.symm) := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.diagonal_fst, Category.comp_id, Category.assoc,
            pullback.lift_fst]
          apply yonedaEquiv.injective
          simp [yonedaEquiv, hab1]
        · rw [Category.assoc, pullback.diagonal_snd, Category.comp_id, Category.assoc,
            pullback.lift_snd]
          apply yonedaEquiv.injective
          simp [yonedaEquiv, hab2]
      have hdiag : (pullback.diagonal q).app _ a.1 =
          (pullback.lift (yonedaEquiv.symm x1.1 :
                yoneda.obj ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).obj Tsite) ⟶ F)
              (yonedaEquiv.symm x2.1 :
                yoneda.obj ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).obj Tsite) ⟶ F) (by
            have h1 := (mem_spaceRestriction_iff B U.left.obj U.left.property F q
              (op Tsite) x1.1).1 x1.2
            have h2 := (mem_spaceRestriction_iff B U.left.obj U.left.property F q
              (op Tsite) x2.1).1 x2.2
            apply yonedaEquiv.injective
            simp [yonedaEquiv]
            exact h1.trans h2.symm)).app _
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map b) := by
        have h2 := congrArg yonedaEquiv hmorph
        simpa [yonedaEquiv] using h2
      obtain ⟨k, hk1, hk2⟩ := hT.2.2 a.1
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map b) hdiag
      have hk2' : k ≫ w =
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map b := hk2
      refine ⟨Over.homMk (ObjectProperty.homMk (k ≫ ε.inv)) ?_, ?_, ?_⟩
      · apply B.inclusion.map_injective
        simp only [Functor.map_comp]
        show (k ≫ ε.inv) ≫ B.inclusion.map Wsite.hom =
          B.inclusion.map Ssite.unop.hom
        rw [hw1]
        simp only [← Category.assoc]
        rw [Category.assoc k ε.inv ε.hom, Iso.inv_hom_id, Category.comp_id, hk2']
        have h := congrArg B.inclusion.map (Over.w b)
        simp only [Functor.map_comp] at h
        exact h
      · apply Subtype.ext
        have hk1' : F.map k.op (yonedaEquiv fstW) = a.1 := by
          have h := NatTrans.naturality_apply fstW k.op (𝟙 W)
          simp only [yonedaEquiv_apply]
          rw [← h]
          simpa using hk1
        have hfstWsite_app : ∀ (ai : Ssite.unop ⟶ Wsite),
            (fstWsite.app Ssite ai).1 =
              F.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map ai).op
                (F.map ε.hom.op (yonedaEquiv fstW)) := by
          intro ai
          have h := (NatTrans.naturality_apply fstWsite ai.op (𝟙 Wsite)).symm
          have h2 : fstWsite.app (op Wsite) (𝟙 Wsite) =
              ⟨F.map ε.hom.op (yonedaEquiv fstW), hsWmem⟩ := hfstWsite_eq
          rw [h2] at h
          exact congrArg Subtype.val h
        rw [hfstWsite_app]
        show F.map (k ≫ ε.inv).op (F.map ε.hom.op (yonedaEquiv fstW)) = a.1
        simp only [← types_comp_apply, ← F.map_comp, ← op_comp, Category.assoc, Iso.inv_hom_id,
          Category.comp_id]
        exact hk1'
      · apply (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map_injective
        simp only [Functor.map_comp]
        show (k ≫ ε.inv) ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map wsite =
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map b
        rw [← hε, ← Category.assoc (k ≫ ε.inv) ε.hom w,
          Category.assoc k ε.inv ε.hom, Iso.inv_hom_id, Category.comp_id, hk2']
  constructor
  · intro hτ
    haveI : (MorphismProperty.inverseImage (@IsClosedImmersion.{u} : MorphismProperty Scheme.{u})
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property)).RespectsIso :=
      MorphismProperty.RespectsIso.inverseImage _ _
    refine MorphismProperty.relative.of_exists (F := yoneda) ?_
    intro Tsite gsite
    set x1 := yonedaEquiv (gsite ≫ pullback.fst
      (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
        (spaceRestriction B U.left.obj U.left.property F q).toFunctor)
      (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
        (spaceRestriction B U.left.obj U.left.property F q).toFunctor)) with hx1def
    set x2 := yonedaEquiv (gsite ≫ pullback.snd
      (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
        (spaceRestriction B U.left.obj U.left.property F q).toFunctor)
      (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
        (spaceRestriction B U.left.obj U.left.property F q).toFunctor)) with hx2def
    set tτ : yoneda.obj ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).obj Tsite) ⟶
        pullback q q :=
      pullback.lift (yonedaEquiv.symm x1.1 :
          yoneda.obj ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).obj Tsite) ⟶ F)
        (yonedaEquiv.symm x2.1 :
          yoneda.obj ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).obj Tsite) ⟶ F) (by
          have h1 := (mem_spaceRestriction_iff B U.left.obj U.left.property F q
            (op Tsite) x1.1).1 x1.2
          have h2 := (mem_spaceRestriction_iff B U.left.obj U.left.property F q
            (op Tsite) x2.1).1 x2.2
          apply yonedaEquiv.injective
          simp [yonedaEquiv]
          exact h1.trans h2.symm) with htτdef
    obtain ⟨W, w, fstW, hpbW⟩ := hτ.rep tτ
    have hwclosed : IsClosedImmersion w := hτ.property tτ fstW w hpbW
    obtain ⟨Wsite, ε, wsite, fstWsite, hεeq, hpbSite⟩ :=
      restrict_pb Tsite x1 x2 W w fstW hpbW
    refine ⟨Wsite, fstWsite, wsite, hpbSite gsite ?_ ?_, ?_⟩
    · rw [hx1def]
      exact (Equiv.symm_apply_apply yonedaEquiv _).symm
    · rw [hx2def]
      exact (Equiv.symm_apply_apply yonedaEquiv _).symm
    · have h := (MorphismProperty.cancel_left_of_respectsIso _ ε.hom w).2 hwclosed
      rwa [hεeq] at h
  · intro hsite
    refine MorphismProperty.relative.of_exists (F := yoneda) ?_
    intro T tτ
    set sec1 := tτ ≫ pullback.fst q q with hsec1def
    set sec2 := tτ ≫ pullback.snd q q with hsec2def
    have hstruct : sec1 ≫ q = sec2 ≫ q := by
      simp [hsec1def, hsec2def, pullback.condition]
    obtain ⟨E, e, fstE, hpbAbs⟩ :=
      Spaces.representableDiagonal_iff_diag.mp hF.representableDiagonal (prod.lift sec1 sec2)
    have hpbE : IsPullback fstE (yoneda.map e) (pullback.diagonal q) tτ := by
      have h := diag_q_of_diag T sec1 sec2 hstruct E fstE e hpbAbs
      have ht : tτ = pullback.lift sec1 sec2 hstruct := by
        apply pullback.hom_ext <;> simp [hsec1def, hsec2def]
      exact ht.symm ▸ h
    refine ⟨E, fstE, e, hpbE, ?_⟩
    set πmap := yonedaEquiv (π.a ≫ q) with hπmapdef
    set A := pullback πmap πmap with hAdef
    have hAcontains : B.Contains A :=
      Stacks.AlgebraicGeometry.Scheme.size_pullback_lt _ _ hπ hπ
    set Asite : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property :=
      Stacks.AlgebraicGeometry.siteObject B U.left.obj U.left.property hAcontains
        (pullback.fst πmap πmap ≫ πmap) with hAsitedef
    have hAsite_hom : B.inclusion.map Asite.hom = pullback.fst πmap πmap ≫ πmap := rfl
    set y1 : (spaceRestriction B U.left.obj U.left.property F q).toFunctor.obj (op Asite) :=
      ⟨F.map (pullback.fst πmap πmap).op (yonedaEquiv π.a), by
        rw [mem_spaceRestriction_iff, hAsite_hom]
        have h := NatTrans.naturality_apply q (pullback.fst πmap πmap).op (yonedaEquiv π.a)
        simpa [yonedaEquiv, hπmapdef] using h.symm⟩ with hy1def
    set y2 : (spaceRestriction B U.left.obj U.left.property F q).toFunctor.obj (op Asite) :=
      ⟨F.map (pullback.snd πmap πmap).op (yonedaEquiv π.a), by
        rw [mem_spaceRestriction_iff, hAsite_hom]
        have h := NatTrans.naturality_apply q (pullback.snd πmap πmap).op (yonedaEquiv π.a)
        have h' : (ConcreteCategory.hom (q.app _))
            (F.map (pullback.snd πmap πmap).op (yonedaEquiv π.a)) =
            pullback.snd πmap πmap ≫ πmap := by
          simpa [yonedaEquiv, hπmapdef] using h.symm
        exact h'.trans (pullback.condition).symm⟩ with hy2def
    have hterm : IsTerminal (yoneda.obj (Over.mk (𝟙 (B.obj U.left.property)))) :=
      (Over.mkIdTerminal (X := B.obj U.left.property)).isTerminalObj yoneda _
    set αsite : yoneda.obj Asite ⟶ pullback
        (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
          (spaceRestriction B U.left.obj U.left.property F q).toFunctor)
        (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
          (spaceRestriction B U.left.obj U.left.property F q).toFunctor) :=
      pullback.lift (yonedaEquiv.symm y1) (yonedaEquiv.symm y2) (hterm.hom_ext _ _) with hαsitedef
    set secA1 : yoneda.obj A ⟶ F := yoneda.map (pullback.fst πmap πmap) ≫ π.a with hsecA1def
    set secA2 : yoneda.obj A ⟶ F := yoneda.map (pullback.snd πmap πmap) ≫ π.a with hsecA2def
    have hsecA : secA1 ≫ q = secA2 ≫ q := by
      have hπmap_aq : π.a ≫ q = yoneda.map πmap := by
        rw [hπmapdef]
        exact (Equiv.symm_apply_apply yonedaEquiv _).symm
      rw [hsecA1def, hsecA2def, Category.assoc, Category.assoc, hπmap_aq,
        ← yoneda.map_comp, ← yoneda.map_comp, pullback.condition]
    obtain ⟨Eα, eα, fstEα, hpbAbsα⟩ :=
      Spaces.representableDiagonal_iff_diag.mp hF.representableDiagonal
        (prod.lift secA1 secA2)
    have hpbα : IsPullback fstEα (yoneda.map eα) (pullback.diagonal q)
        (pullback.lift secA1 secA2 hsecA) :=
      diag_q_of_diag A secA1 secA2 hsecA Eα fstEα eα hpbAbsα
    have hsecA1_eq : (yonedaEquiv.symm y1.1 : yoneda.obj A ⟶ F) = secA1 := by
      simp [hy1def, hsecA1def, ← yonedaEquiv_symm_naturality_left]
    have hsecA2_eq : (yonedaEquiv.symm y2.1 : yoneda.obj A ⟶ F) = secA2 := by
      simp [hy2def, hsecA2def, ← yonedaEquiv_symm_naturality_left]
    obtain ⟨Êsite, εα, wαsite, fstαsite, hεαeq, hpbαsite⟩ :=
      restrict_pb Asite y1 y2 Eα eα fstEα (by
        convert hpbα using 2
        exact rfl)
    obtain ⟨Ê, sndÊ, fstÊ, hpbÊ⟩ := hsite.rep αsite
    have hclosedÊ : IsClosedImmersion
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map sndÊ) :=
      hsite.property αsite fstÊ sndÊ hpbÊ
    have hpbαsite' : IsPullback fstαsite (yoneda.map wαsite)
        (pullback.diagonal (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
          (spaceRestriction B U.left.obj U.left.property F q).toFunctor)) αsite :=
      hpbαsite αsite (by simp [hαsitedef]) (by simp [hαsitedef])
    set ι := hpbÊ.isoPullback.trans hpbαsite'.isoPullback.symm with hιdef
    have hιsnd : ι.hom ≫ yoneda.map wαsite = yoneda.map sndÊ := by
      calc ι.hom ≫ yoneda.map wαsite
          = hpbÊ.isoPullback.hom ≫ (hpbαsite'.isoPullback.inv ≫ yoneda.map wαsite) := by
            simp [hιdef, Category.assoc]
        _ = hpbÊ.isoPullback.hom ≫ pullback.snd _ _ := by
            rw [hpbαsite'.isoPullback_inv_snd]
        _ = yoneda.map sndÊ := hpbÊ.isoPullback_hom_snd
    haveI hpre_iso : IsIso (yoneda.preimage ι.hom) :=
      ⟨yoneda.preimage ι.inv, by
        apply yoneda.map_injective
        simp [← yoneda.map_comp, yoneda.map_preimage],
       by
        apply yoneda.map_injective
        simp [← yoneda.map_comp, yoneda.map_preimage]⟩
    have hmap_eq : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map sndÊ =
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map (yoneda.preimage ι.hom) ≫
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map wαsite := by
      have h := congrArg yoneda.preimage hιsnd
      simp at h
      rw [← h]
      exact Functor.map_comp _ _ _
    have heα : IsClosedImmersion eα := by
      have h1 : IsClosedImmersion
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map wαsite) := by
        refine (MorphismProperty.cancel_left_of_respectsIso _
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map (yoneda.preimage ι.hom))
          _).mp ?_
        rw [← hmap_eq]
        exact hclosedÊ
      rw [← hεαeq] at h1
      exact (MorphismProperty.cancel_left_of_respectsIso _ εα.hom eα).mp h1
    set repπ := π.isEtaleAtlas.relativelyRepresentable with hrepπdef
    set P1 := repπ.pullback sec1 with hP1def
    set P2 := repπ.pullback sec2 with hP2def
    set p1 := repπ.snd sec1 with hp1def
    set p2 := repπ.snd sec2 with hp2def
    set pp1 := repπ.fst' sec1 with hpp1def
    set pp2 := repπ.fst' sec2 with hpp2def
    have hpb1 : IsPullback (yoneda.map pp1) (yoneda.map p1) π.a sec1 :=
      repπ.isPullback' sec1
    have hpb2 : IsPullback (yoneda.map pp2) (yoneda.map p2) π.a sec2 :=
      repπ.isPullback' sec2
    have hEt1 : Etale p1 := π.isEtaleAtlas.etale_snd sec1
    have hEt2 : Etale p2 := π.isEtaleAtlas.etale_snd sec2
    have hSurj1 : Surjective p1 := π.isEtaleAtlas.surjective_snd sec1
    have hSurj2 : Surjective p2 := π.isEtaleAtlas.surjective_snd sec2
    set T' := pullback p1 p2 with hT'def
    set pr : T' ⟶ T := pullback.fst p1 p2 ≫ p1 with hprdef
    haveI : Etale p1 := hEt1
    haveI : Etale p2 := hEt2
    haveI : Surjective p1 := hSurj1
    haveI : Surjective p2 := hSurj2
    have hpr_etale : Etale pr := inferInstance
    have hpr_surj : Surjective pr := inferInstance
    have hmap_eqv : ∀ {X Y : Scheme.{u}} (f : yoneda.obj X ⟶ yoneda.obj Y),
        yoneda.map (yonedaEquiv f) = f :=
      fun f => yonedaEquiv.injective (by rw [yonedaEquiv_yoneda_map])
    have hπmap_aq : yoneda.map πmap = π.a ≫ q := by
      rw [hπmapdef]
      exact hmap_eqv _
    have hpp1 : pp1 ≫ πmap = p1 ≫ yonedaEquiv (sec1 ≫ q) := by
      apply yoneda.map_injective
      have h1 := congrArg (· ≫ q) hpb1.w
      rw [Functor.map_comp, Functor.map_comp, hπmap_aq, hmap_eqv,
        ← Category.assoc, ← Category.assoc, h1]
    have hpp2 : pp2 ≫ πmap = p2 ≫ yonedaEquiv (sec1 ≫ q) := by
      have hpp2' : pp2 ≫ πmap = p2 ≫ yonedaEquiv (sec2 ≫ q) := by
        apply yoneda.map_injective
        have h1 := congrArg (· ≫ q) hpb2.w
        rw [Functor.map_comp, Functor.map_comp, hπmap_aq, hmap_eqv,
          ← Category.assoc, ← Category.assoc, h1]
      rw [hpp2', congrArg yonedaEquiv hstruct]
    set aT' : T' ⟶ A := pullback.lift (pullback.fst p1 p2 ≫ pp1)
      (pullback.snd p1 p2 ≫ pp2) (by
        rw [Category.assoc, Category.assoc, hpp1, hpp2, ← Category.assoc, ← Category.assoc,
          pullback.condition]) with haT'def
    set E' := pullback e pr with hE'def
    haveI : IsClosedImmersion eα := heα
    have hprT'_closed : IsClosedImmersion (pullback.snd e pr) := by
      have hsqA : IsPullback (yoneda.map (pullback.fst e pr)) (yoneda.map (pullback.snd e pr))
          (yoneda.map e) (yoneda.map pr) := (IsPullback.of_hasPullback e pr).map yoneda
      have hsq1 := hsqA.paste_horiz hpbE
      have hsqC : IsPullback (yoneda.map (pullback.fst eα aT'))
          (yoneda.map (pullback.snd eα aT')) (yoneda.map eα) (yoneda.map aT') :=
        (IsPullback.of_hasPullback eα aT').map yoneda
      have hsq2 := hsqC.paste_horiz hpbα
      have hbot : yoneda.map pr ≫ tτ =
          yoneda.map aT' ≫ pullback.lift secA1 secA2 hsecA := by
        have haT'_fst : aT' ≫ pullback.fst πmap πmap =
            pullback.fst p1 p2 ≫ pp1 := pullback.lift_fst _ _ _
        have haT'_snd : aT' ≫ pullback.snd πmap πmap =
            pullback.snd p1 p2 ≫ pp2 := pullback.lift_snd _ _ _
        have key1 : yoneda.map pr ≫ sec1 = yoneda.map aT' ≫ secA1 := by
          rw [hsecA1def,
            ← Category.assoc (yoneda.map aT') (yoneda.map (pullback.fst πmap πmap)) π.a,
            ← yoneda.map_comp, haT'_fst, Functor.map_comp yoneda (pullback.fst p1 p2) pp1,
            Category.assoc, hpb1.w, hprdef,
            Functor.map_comp yoneda (pullback.fst p1 p2) p1, Category.assoc]
        have hcond : pr = pullback.snd p1 p2 ≫ p2 := by
          rw [hprdef]
          exact pullback.condition
        have key2 : yoneda.map pr ≫ sec2 = yoneda.map aT' ≫ secA2 := by
          rw [hsecA2def,
            ← Category.assoc (yoneda.map aT') (yoneda.map (pullback.snd πmap πmap)) π.a,
            ← yoneda.map_comp, haT'_snd, Functor.map_comp yoneda (pullback.snd p1 p2) pp2,
            Category.assoc, hpb2.w,
            ← Category.assoc (yoneda.map (pullback.snd p1 p2)) (yoneda.map p2) sec2,
            ← yoneda.map_comp, ← hcond]
        apply pullback.hom_ext
        · simp only [Category.assoc, pullback.lift_fst, ← hsec1def]
          exact key1
        · simp only [Category.assoc, pullback.lift_snd, ← hsec2def]
          exact key2
      rw [hbot] at hsq1
      set ι2 := hsq2.isoPullback.trans hsq1.isoPullback.symm with hι2def
      have hι2snd : ι2.hom ≫ yoneda.map (pullback.snd e pr) =
          yoneda.map (pullback.snd eα aT') := by
        calc ι2.hom ≫ yoneda.map (pullback.snd e pr)
            = hsq2.isoPullback.hom ≫
                (hsq1.isoPullback.inv ≫ yoneda.map (pullback.snd e pr)) := by
              simp [hι2def, Category.assoc]
          _ = hsq2.isoPullback.hom ≫ pullback.snd _ _ := by
              rw [hsq1.isoPullback_inv_snd]
          _ = yoneda.map (pullback.snd eα aT') := hsq2.isoPullback_hom_snd
      haveI hpre2_iso : IsIso (yoneda.preimage ι2.inv) :=
        ⟨yoneda.preimage ι2.hom, by
          apply yoneda.map_injective
          simp [← yoneda.map_comp, yoneda.map_preimage],
         by
          apply yoneda.map_injective
          simp [← yoneda.map_comp, yoneda.map_preimage]⟩
      have hpre_eq : yoneda.preimage ι2.inv ≫ pullback.snd eα aT' = pullback.snd e pr := by
        apply yoneda.map_injective
        simp only [Functor.map_comp, yoneda.map_preimage]
        rw [← hι2snd, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      have hclosed_sndα : IsClosedImmersion (pullback.snd eα aT') := inferInstance
      have h := (MorphismProperty.cancel_left_of_respectsIso _ (yoneda.preimage ι2.inv)
        (pullback.snd eα aT')).2 hclosed_sndα
      rwa [hpre_eq] at h
    haveI : Etale pr := hpr_etale
    haveI : MorphismProperty.DescendsAlong (@IsClosedImmersion.{u})
        (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) :=
      CategoryTheory.MorphismProperty.descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation _
    have hQ : ((@Surjective.{u} ⊓ @Flat.{u} ⊓
        @LocallyOfFinitePresentation.{u} : MorphismProperty Scheme.{u}) pr) :=
      ⟨⟨hpr_surj, inferInstance⟩, inferInstance⟩
    exact MorphismProperty.DescendsAlong.of_isPullback (IsPullback.of_hasPullback e pr).flip
      hQ hprT'_closed

end HodgeAtoms.Stack.StacksBridge
