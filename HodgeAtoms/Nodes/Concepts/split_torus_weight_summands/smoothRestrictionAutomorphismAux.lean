module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.smooth_atlas_module_restriction_public.smoothAtlasDerivedRestriction
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_cover_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api.alpha_components
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.hom_comp.api
import HodgeAtoms.Nodes.Concepts.smooth_atlas_chart_postcomposition

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

local notation "Small" X:max => AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X) @Etale
local notation "Lisse" X:max => AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X) @Smooth

/-- The pointwise isomorphism of a composite of chart morphisms is the composite of the
pointwise isomorphisms, for an arbitrary chart property. -/
theorem etaleSiteHom_comp_α_hom_gen {X : SchPseudofunctor.{u}}
    {P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop} {U V W : AlgebraicSpaceEtaleObject X P}
    (f : U ⟶ V) (g : V ⟶ W) (T : Scheme.{u}ᵒᵖ) (x : U.V.obj.obj T) :
    ((f ≫ g).α T x).hom = (f.α T x).hom ≫ (g.α T (f.φ.hom.app T x)).hom := by
  change (Cat.Hom.toNatIso
    (Pseudofunctor.StrongTrans.isoApp (f ≫ g).iso ⟨T⟩)).hom.app (ULift.up (Discrete.mk x)) = _
  rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  rfl

/-- The pointwise component of the identity chart morphism is the identity. -/
theorem etaleSiteHom_id_α_gen {X : SchPseudofunctor.{u}}
    {P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop}
    (U : AlgebraicSpaceEtaleObject X P) (T : Scheme.{u}ᵒᵖ) (x : U.V.obj.obj T) :
    (EtaleSiteHom.α (𝟙 U) T x).hom = 𝟙 _ := by
  simp [EtaleSiteHom.α]
  rfl

/-- The pointwise component of the canonical chart morphism attached to a chart arrow. -/
theorem chartMap_iso_component {X Z : StackInGroupoids.{u}}
    {p : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor} (hp : IsRepresentableWith (HoldsViaSome @Smooth) p)
    (U V : Small X) (g : U ⟶ V) (T : Scheme.{u}ᵒᵖ) (x : U.V.obj.obj T) :
    let WU : Lisse Z := ⟨U.V, U.v.vcomp p, smoothStackEtaleChartComp p hp U⟩
    let WV : Lisse Z := ⟨V.V, V.v.vcomp p, smoothStackEtaleChartComp p hp V⟩
    let m := HodgeAtoms.Stack.ofPresheafHom g.φ.hom
    let h : WU ⟶ WV := ⟨g.φ, Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) g.iso p ≪≫
        Bicategory.associator (B := SchPseudofunctor.{u}) m V.v p⟩
    (h.iso.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) =
      (p.app ⟨T⟩).toFunctor.map ((g.α T x).hom) := by
  intro WU WV m h
  dsimp only [h]
  rw [Iso.trans_hom]
  rw [show (((g.iso ▷ᵢ p).hom ≫ (α_ m V.v p).hom).as.app ⟨T⟩) =
      ((g.iso ▷ᵢ p).hom.as.app ⟨T⟩) ≫ ((α_ m V.v p).hom.as.app ⟨T⟩) from rfl]
  rw [CategoryTheory.Cat.Hom₂.comp_app]
  rw [Bicategory.whiskerRightIso_hom]
  rw [CategoryTheory.Pseudofunctor.StrongTrans.whiskerRight_as_app]
  rw [CategoryTheory.Cat.whiskerRight_app]
  rw [CategoryTheory.Pseudofunctor.StrongTrans.associator_hom_as_app]
  rw [CategoryTheory.Cat.associator_hom]
  rw [CategoryTheory.Cat.Hom.toNatTrans_id]
  rw [CategoryTheory.NatTrans.id_app]
  rw [← EtaleSiteHom.alpha_hom_app g T x]
  exact Category.comp_id _

/-- The pointwise component of the chart automorphism attached to a modification. -/
theorem chartAut_iso_component {X Z : StackInGroupoids.{u}}
    {p : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor} (hp : IsRepresentableWith (HoldsViaSome @Smooth) p)
    (τ : p ≅ p) (U : Small X) (T : Scheme.{u}ᵒᵖ) (x : U.V.obj.obj T) :
    let WU : Lisse Z := ⟨U.V, U.v.vcomp p, smoothStackEtaleChartComp p hp U⟩
    let βU : WU ⟶ WU := ⟨𝟙 U.V, Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) U.v τ ≪≫
        (show EtaleSiteHom WU WU from 𝟙 WU).iso⟩
    (βU.iso.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) =
      (τ.hom.as.app ⟨T⟩).toNatTrans.app ((U.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x))) := by
  intro WU βU
  dsimp only [βU]
  rw [Iso.trans_hom]
  rw [show (((U.v ◁ᵢ τ).hom ≫ (show EtaleSiteHom WU WU from 𝟙 WU).iso.hom).as.app ⟨T⟩) =
      ((U.v ◁ᵢ τ).hom.as.app ⟨T⟩) ≫
        ((show EtaleSiteHom WU WU from 𝟙 WU).iso.hom.as.app ⟨T⟩) from rfl]
  rw [CategoryTheory.Cat.Hom₂.comp_app]
  rw [Bicategory.whiskerLeftIso_hom]
  rw [CategoryTheory.Pseudofunctor.StrongTrans.whiskerLeft_as_app]
  rw [CategoryTheory.Cat.whiskerLeft_app]
  rw [← EtaleSiteHom.alpha_hom_app (show EtaleSiteHom WU WU from 𝟙 WU) T x]
  rw [etaleSiteHom_id_α_gen WU T x]
  exact Category.comp_id _

/-- The chart automorphism is natural for the canonical chart map. -/
theorem chartBeta_natural {X Z : StackInGroupoids.{u}}
    {p : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor} (hp : IsRepresentableWith (HoldsViaSome @Smooth) p)
    (τ : p ≅ p) (U V : Small X) (g : U ⟶ V) :
    let WU : Lisse Z := ⟨U.V, U.v.vcomp p, smoothStackEtaleChartComp p hp U⟩
    let WV : Lisse Z := ⟨V.V, V.v.vcomp p, smoothStackEtaleChartComp p hp V⟩
    let βU : WU ⟶ WU :=
      ⟨𝟙 U.V, Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) U.v τ ≪≫
        (show EtaleSiteHom WU WU from 𝟙 WU).iso⟩
    let βV : WV ⟶ WV :=
      ⟨𝟙 V.V, Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) V.v τ ≪≫
        (show EtaleSiteHom WV WV from 𝟙 WV).iso⟩
    let m := HodgeAtoms.Stack.ofPresheafHom g.φ.hom
    let h : WU ⟶ WV :=
      ⟨g.φ, Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) g.iso p ≪≫
        Bicategory.associator (B := SchPseudofunctor.{u}) m V.v p⟩
    h ≫ βV = βU ≫ h := by
  intro WU WV βU βV m h
  apply EtaleSiteHom.ext_α
  · rw [EtaleSiteHom.comp_φ, EtaleSiteHom.comp_φ]
    change g.φ ≫ 𝟙 V.V = 𝟙 U.V ≫ g.φ
    simp
  · intro T x
    apply heq_of_eq
    have hcomp1 := etaleSiteHom_comp_α_hom_gen h βV T x
    have hcomp2 := etaleSiteHom_comp_α_hom_gen βU h T x
    rw [hcomp1, hcomp2]
    change (h.α T x).hom ≫ (βV.α T (g.φ.hom.app T x)).hom =
      (βU.α T x).hom ≫ (h.α T x).hom
    rw [EtaleSiteHom.alpha_hom_app, EtaleSiteHom.alpha_hom_app, EtaleSiteHom.alpha_hom_app]
    rw [chartMap_iso_component hp U V g T x, chartAut_iso_component hp τ V T (g.φ.hom.app T x),
      chartAut_iso_component hp τ U T x]
    exact (τ.hom.as.app ⟨T⟩).toNatTrans.naturality (g.α T x).hom

/-- The chart automorphism family is natural for any chart functor with the expected objects and
arrows. -/
theorem chartAlpha_natural {X Z : StackInGroupoids.{u}}
    {p : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor} (hp : IsRepresentableWith (HoldsViaSome @Smooth) p)
    (τ : p ≅ p) (c : Small X ⥤ Lisse Z)
    (hobj : ∀ U : Small X, c.obj U = (⟨U.V, U.v.vcomp p, smoothStackEtaleChartComp p hp U⟩ : Lisse Z))
    (hmap : ∀ (U V : Small X) (g : U ⟶ V),
      HEq (c.map g) (show (⟨U.V, U.v.vcomp p, smoothStackEtaleChartComp p hp U⟩ : Lisse Z) ⟶
          (⟨V.V, V.v.vcomp p, smoothStackEtaleChartComp p hp V⟩ : Lisse Z) from
          let m := HodgeAtoms.Stack.ofPresheafHom g.φ.hom
          ⟨g.φ, Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) g.iso p ≪≫
            Bicategory.associator (B := SchPseudofunctor.{u}) m V.v p⟩))
    (U V : Small X) (g : U ⟶ V) :
    let WU : Lisse Z := ⟨U.V, U.v.vcomp p, smoothStackEtaleChartComp p hp U⟩
    let WV : Lisse Z := ⟨V.V, V.v.vcomp p, smoothStackEtaleChartComp p hp V⟩
    let βU : WU ⟶ WU :=
      ⟨𝟙 U.V, Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) U.v τ ≪≫
        (show EtaleSiteHom WU WU from 𝟙 WU).iso⟩
    let βV : WV ⟶ WV :=
      ⟨𝟙 V.V, Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) V.v τ ≪≫
        (show EtaleSiteHom WV WV from 𝟙 WV).iso⟩
    let αU : c.obj U ⟶ c.obj U := eqToHom (hobj U) ≫ βU ≫ eqToHom (hobj U).symm
    let αV : c.obj V ⟶ c.obj V := eqToHom (hobj V) ≫ βV ≫ eqToHom (hobj V).symm
    c.map g ≫ αV = αU ≫ c.map g := by
  intro WU WV βU βV αU αV
  let h : WU ⟶ WV :=
    ⟨g.φ, Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) g.iso p ≪≫
      Bicategory.associator (B := SchPseudofunctor.{u})
        (HodgeAtoms.Stack.ofPresheafHom g.φ.hom) V.v p⟩
  have hg : c.map g = eqToHom (hobj U) ≫ h ≫ eqToHom (hobj V).symm :=
    (CategoryTheory.conj_eqToHom_iff_heq _ _ (hobj U) (hobj V)).mpr (hmap U V g)
  have hnat : h ≫ βV = βU ≫ h := chartBeta_natural hp τ U V g
  have hV : eqToHom (hobj V).symm ≫ eqToHom (hobj V) = 𝟙 WV :=
    (eqToHom_trans (hobj V).symm (hobj V)).trans (eqToHom_refl _ _)
  have hU : eqToHom (hobj U).symm ≫ eqToHom (hobj U) = 𝟙 WU :=
    (eqToHom_trans (hobj U).symm (hobj U)).trans (eqToHom_refl _ _)
  rw [hg]
  dsimp only [αU, αV]
  simp only [Category.assoc]
  rw [← Category.assoc (eqToHom (hobj V).symm) (eqToHom (hobj V)) (βV ≫ eqToHom (hobj V).symm)]
  rw [hV, Category.id_comp]
  rw [← Category.assoc (eqToHom (hobj U).symm) (eqToHom (hobj U)) (h ≫ eqToHom (hobj V).symm)]
  rw [hU, Category.id_comp]
  rw [← Category.assoc βU h (eqToHom (hobj V).symm)]
  rw [← hnat]
  rw [Category.assoc h βV (eqToHom (hobj V).symm)]

end HodgeAtoms.Stack
