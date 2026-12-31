module
public import Mathlib.CategoryTheory.Iso
public section

namespace HodgeAtoms

open CategoryTheory

/-- Shared-suffix cancel for the `hUstar`/`hVstar` expansion in `thetaPullback_eq_common`:
`front ≪≫ (a ≪≫ c ≪≫ t) ≪≫ (b ≪≫ c ≪≫ t).symm ≪≫ back = front ≪≫ a ≪≫ b.symm ≪≫ back`. -/
theorem isoTransCancelSharedSuffix
    {C : Type*} [Category C] {W X Y Z T U V : C}
    (front : W ≅ X) (a : X ≅ Y) (c : Y ≅ Z) (t : Z ≅ T)
    (b : U ≅ Y) (back : U ≅ V) :
    front ≪≫ (a ≪≫ c ≪≫ t) ≪≫ (b ≪≫ c ≪≫ t).symm ≪≫ back =
      front ≪≫ a ≪≫ b.symm ≪≫ back := by
  ext
  simp [Iso.trans_hom, Iso.symm_hom]

/-- After `hBCU`/`hBCV`, the common suffix factors cancel. -/
theorem isoTransCancelSharedSuffixBaseChange
    {C : Type*} [Category C] {W X Y Mid Z Mid' U V : C}
    (front : W ≅ X) (prefU : X ≅ Y) (midU : Y ≅ Mid) (suf : Mid ≅ Z)
    (prefV : U ≅ Mid') (midV : Mid' ≅ Mid) (back : U ≅ V) :
    front ≪≫ (prefU ≪≫ midU ≪≫ suf) ≪≫
        (prefV ≪≫ midV ≪≫ suf).symm ≪≫ back =
      front ≪≫ prefU ≪≫ midU ≪≫ midV.symm ≪≫ prefV.symm ≪≫ back := by
  ext
  simp [Iso.trans_hom, Iso.symm_hom]

/-- Transport of a 4-fold iso composite along a functor equals the composite of transports. -/
theorem functorMapIsoTrans4
    {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {A B E G H : C}
    (i₁ : A ≅ B) (i₂ : B ≅ E) (i₃ : E ≅ G) (i₄ : G ≅ H) :
    F.mapIso (i₁ ≪≫ i₂ ≪≫ i₃ ≪≫ i₄) =
      F.mapIso i₁ ≪≫ F.mapIso i₂ ≪≫ F.mapIso i₃ ≪≫ F.mapIso i₄ := by
  simp [Functor.mapIso_trans]

/-- After canceling shared suffixes in `thetaPullback_eq_common`, the remaining
front and back wrapper identities imply the transported four-fold composite equality.
`wrapM` / `wrapN` identify the unstarred pullbacks with the starred ones
(e.g. `pullbackComp ≪≫ pullbackCongr`), so they need not be endomorphisms. -/
theorem isoThetaTransportOfParts
    {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {SrcM MidA MidB MidD SrcN : C} {P Q RM RN : D}
    (FrontZ : SrcM ≅ MidA) (AffU : MidA ≅ MidD) (AffV : MidB ≅ MidD) (BackZ : MidB ≅ SrcN)
    (Front' : RM ≅ P) (PrefU : P ≅ F.obj MidA)
    (PrefV : Q ≅ F.obj MidB) (Back' : Q ≅ RN)
    (wrapM : F.obj SrcM ≅ RM) (wrapN : F.obj SrcN ≅ RN)
    (hFront : Front' ≪≫ PrefU = wrapM.symm ≪≫ F.mapIso FrontZ)
    (hBack : PrefV.symm ≪≫ Back' = F.mapIso BackZ ≪≫ wrapN) :
    Front' ≪≫ PrefU ≪≫ F.mapIso AffU ≪≫ (F.mapIso AffV).symm ≪≫ PrefV.symm ≪≫ Back' =
      wrapM.symm ≪≫ F.mapIso FrontZ ≪≫ F.mapIso AffU ≪≫
        (F.mapIso AffV).symm ≪≫ F.mapIso BackZ ≪≫ wrapN := by
  ext
  have hf := congrArg Iso.hom hFront
  have hb := congrArg Iso.hom hBack
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom] at hf hb ⊢
  -- ≫ is right-associative; reassociate the front pair, rewrite, then the back pair.
  rw [← Category.assoc Front'.hom PrefU.hom, ← Category.assoc wrapM.inv]
  refine congrArg₂ (fun a b => a ≫ b) hf ?_
  refine congrArg₂ (fun a b => a ≫ b) rfl ?_
  refine congrArg₂ (fun a b => a ≫ b) rfl ?_
  exact hb

end HodgeAtoms
