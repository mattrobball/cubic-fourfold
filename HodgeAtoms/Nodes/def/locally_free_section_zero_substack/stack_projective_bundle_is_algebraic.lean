module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base
public import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundleProj
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundleStack
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_map_public.totalStackPresheafLift
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_map
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

-- A DM etale atlas is jointly surjective on field-valued points.
private theorem stackProjectiveBundle_atlas_jointly_surjective
    {S : AlgebraicGeometry.Scheme.{u}} {Y : StackOver S}
    (hY : IsDeligneMumford Y.X)
    {V : AlgebraicGeometry.Scheme.{u}}
    (v : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom (schemeStack V) Y.X)
    (hv_surj : IsRepresentableWith (HoldsViaSome @Surjective) v) :
    ∀ (T : AlgebraicGeometry.Scheme.{u})
      (t : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom (schemeStack T) Y.X)
      (x : T),
      ∃ (R : SpaceRep v t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x := by
  intro T t x
  obtain ⟨R, π, hπ⟩ := hv_surj.2.2 T t
  let f := yoneda.preimage (π.a ≫ R.toBase)
  obtain ⟨y, hy⟩ := hπ.surj x
  refine ⟨R, Points.map π.a (schemePoint π.U y), ?_⟩
  rw [← pointsMap_comp]
  have hEq : (π.a ≫ R.toBase) = yoneda.map f := (yoneda.map_preimage _).symm
  rw [hEq]
  have hPoint : Points.map (yoneda.map f) (schemePoint π.U y) =
      schemePoint T (f y) := by
    simp only [schemePoint, Points.map_mk]
    apply Points.sound
    refine ⟨Spec (π.U.residueField y),
      ⟨π.U.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      𝟙 _, Spec.map (f.residueFieldMap y), ?_⟩
    simp
  have hy' : f y = x := hy
  rw [hPoint, hy']

-- Auxiliary helpers for the 2-fibre product equivalence over a scheme chart.
private def fibreIdV (V : AlgebraicGeometry.Scheme.{u}) :
    (schemeStack V).toSchPseudofunctor.obj ⟨op V⟩ :=
  ULift.up (Discrete.mk (𝟙 V))

private def fibreToTop {V : AlgebraicGeometry.Scheme.{u}}
    (z : (schemeStack V).toSchPseudofunctor.CoGrothendieck) :
    z ⟶ ⟨V, fibreIdV V⟩ where
  base := z.fiber.down.as
  fiber := Discrete.eqToHom (Category.comp_id z.fiber.down.as).symm

private lemma fibreToTop_unique {V : AlgebraicGeometry.Scheme.{u}}
    {z : (schemeStack V).toSchPseudofunctor.CoGrothendieck}
    (f : z ⟶ ⟨V, fibreIdV V⟩) :
    f = fibreToTop z := by
  have hb : f.base = z.fiber.down.as := by
    have h := Discrete.eq_of_hom f.fiber
    change z.fiber.down.as = f.base ≫ 𝟙 V at h
    rw [Category.comp_id] at h
    exact h.symm
  exact Pseudofunctor.CoGrothendieck.Hom.ext f (fibreToTop z) hb Discrete.hom_eq

set_option backward.isDefEq.respectTransparency false in
private lemma fibre_map_comp {V Pv : AlgebraicGeometry.Scheme.{u}}
    {Y : StackInGroupoids.{u}}
    (b : (schemeStack Pv).toSchPseudofunctor ⟶ (schemeStack V).toSchPseudofunctor)
    (v : (schemeStack V).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    {y' y : (schemeStack Pv).toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y) :
    (Pseudofunctor.CoGrothendieck.map (b ≫ v)).map f ≫
        (Pseudofunctor.CoGrothendieck.map v).map (fibreToTop ((Pseudofunctor.CoGrothendieck.map b).obj y)) =
      (Pseudofunctor.CoGrothendieck.map v).map (fibreToTop ((Pseudofunctor.CoGrothendieck.map b).obj y')) := by
  have hmap : (Pseudofunctor.CoGrothendieck.map (b ≫ v)).map f =
      (Pseudofunctor.CoGrothendieck.map v).map ((Pseudofunctor.CoGrothendieck.map b).map f) := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    erw [eqToHom_refl, Category.comp_id]
    dsimp only [Pseudofunctor.CoGrothendieck.map]
    rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app b v f.base.op.toLoc y.fiber,
      ← Category.assoc]
    congr 1
    exact ((v.app ⟨op y'.base⟩).toFunctor.map_comp _ _).symm
  rw [hmap]
  exact ((Pseudofunctor.CoGrothendieck.map v).map_comp
    ((Pseudofunctor.CoGrothendieck.map b).map f)
    (fibreToTop ((Pseudofunctor.CoGrothendieck.map b).obj y))).symm.trans
    (congrArg (Pseudofunctor.CoGrothendieck.map v).map (fibreToTop_unique _))

set_option backward.isDefEq.respectTransparency false in
private lemma fibre_v_ι_eq {V : AlgebraicGeometry.Scheme.{u}} {Y : StackInGroupoids.{u}}
    (v : (schemeStack V).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (T : Scheme.{u}) {h₁ h₂ : (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩}
    (φ : h₁ ⟶ h₂) :
    (Pseudofunctor.CoGrothendieck.ι Y.toSchPseudofunctor T).map ((v.app ⟨op T⟩).toFunctor.map φ) =
      (Pseudofunctor.CoGrothendieck.map v).map
        ((Pseudofunctor.CoGrothendieck.ι (schemeStack V).toSchPseudofunctor T).map φ) := by
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
  rw [eqToHom_refl, Category.comp_id]
  change (v.app ⟨op T⟩).toFunctor.map φ ≫ _ =
    (v.app ⟨op T⟩).toFunctor.map (φ ≫ _) ≫ (v.naturality (𝟙 ⟨op T⟩)).hom.toNatTrans.app h₂
  have hId : ((schemeStack V).toSchPseudofunctor.mapId ⟨op T⟩).inv.toNatTrans.app h₂ ≫
      ((schemeStack V).toSchPseudofunctor.mapId ⟨op T⟩).hom.toNatTrans.app h₂ = 𝟙 _ :=
    congrArg (fun q => q.toNatTrans.app h₂) ((schemeStack V).toSchPseudofunctor.mapId ⟨op T⟩).inv_hom_id
  rw [Pseudofunctor.StrongTrans.naturality_id_hom_app,
    ← (v.app ⟨op T⟩).toFunctor.map_comp_assoc, Category.assoc, hId]
  erw [Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private noncomputable def fibrePullbackSec
    {S : AlgebraicGeometry.Scheme.{u}} {Y : StackOver S}
    (hY : IsDeligneMumford Y.X)
    (F : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    {r : ℕ} (hF : EtaleModuleHasRank F r)
    {V : AlgebraicGeometry.Scheme.{u}}
    (v : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom (schemeStack V) Y.X)
    (y : (schemeStack ((projectiveBundleTestFun hY F hF).obj
      ((Pseudofunctor.CoGrothendieck.map v).obj ⟨V, fibreIdV V⟩))).toSchPseudofunctor.CoGrothendieck) :
    (stackProjectiveBundleSections hY F hF).obj
      (op ((Pseudofunctor.CoGrothendieck.map
        ((schemeStackMap ((projectiveBundleTestπ hY F hF).app
          ((Pseudofunctor.CoGrothendieck.map v).obj ⟨V, fibreIdV V⟩)) :
            (schemeStack _).toSchPseudofunctor ⟶ (schemeStack V).toSchPseudofunctor) ≫ v)).obj y)) :=
  let b : (schemeStack _).toSchPseudofunctor ⟶ (schemeStack V).toSchPseudofunctor :=
    schemeStackMap ((projectiveBundleTestπ hY F hF).app
      ((Pseudofunctor.CoGrothendieck.map v).obj ⟨V, fibreIdV V⟩))
  let my := (Pseudofunctor.CoGrothendieck.map v).map (fibreToTop ((Pseudofunctor.CoGrothendieck.map b).obj y))
  ⟨(projectiveBundleTestMap_isPullback hY F hF my).lift y.fiber.down.as (𝟙 y.base)
    (Category.id_comp _).symm,
   (projectiveBundleTestMap_isPullback hY F hF my).lift_snd _ _ _⟩

set_option backward.isDefEq.respectTransparency false in
private lemma fibrePullbackSec_natural
    {S : AlgebraicGeometry.Scheme.{u}} {Y : StackOver S}
    (hY : IsDeligneMumford Y.X)
    (F : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    {r : ℕ} (hF : EtaleModuleHasRank F r)
    {V : AlgebraicGeometry.Scheme.{u}}
    (v : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom (schemeStack V) Y.X)
    {y' y : (schemeStack ((projectiveBundleTestFun hY F hF).obj
      ((Pseudofunctor.CoGrothendieck.map v).obj ⟨V, fibreIdV V⟩))).toSchPseudofunctor.CoGrothendieck}
    (f : y' ⟶ y) :
    fibrePullbackSec hY F hF v y' =
      (stackProjectiveBundleSections hY F hF).map
        ((Pseudofunctor.CoGrothendieck.map
          ((schemeStackMap ((projectiveBundleTestπ hY F hF).app
            ((Pseudofunctor.CoGrothendieck.map v).obj ⟨V, fibreIdV V⟩)) :
              (schemeStack _).toSchPseudofunctor ⟶ (schemeStack V).toSchPseudofunctor) ≫ v)).map f).op
        (fibrePullbackSec hY F hF v y) := by
  let P := projectiveBundleTestFun hY F hF
  let Sec := stackProjectiveBundleSections hY F hF
  let xV := (Pseudofunctor.CoGrothendieck.map v).obj ⟨V, fibreIdV V⟩
  let b : (schemeStack (P.obj xV)).toSchPseudofunctor ⟶ (schemeStack V).toSchPseudofunctor :=
    schemeStackMap ((projectiveBundleTestπ hY F hF).app xV)
  let p := b ≫ (v : (schemeStack V).toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor)
  let m := fun z => (Pseudofunctor.CoGrothendieck.map v).map (fibreToTop ((Pseudofunctor.CoGrothendieck.map b).obj z))
  apply Subtype.ext
  apply (projectiveBundleTestMap_isPullback hY F hF (m y')).hom_ext
  · have h1 : (fibrePullbackSec hY F hF v y').1 ≫ P.map (m y') = y'.fiber.down.as :=
      (projectiveBundleTestMap_isPullback hY F hF (m y')).lift_fst _ _ _
    have h2 : (Sec.map ((Pseudofunctor.CoGrothendieck.map p).map f).op (fibrePullbackSec hY F hF v y)).1 ≫
        P.map ((Pseudofunctor.CoGrothendieck.map p).map f) = f.base ≫ (fibrePullbackSec hY F hF v y).1 :=
      (projectiveBundleTestMap_isPullback hY F hF ((Pseudofunctor.CoGrothendieck.map p).map f)).lift_fst _ _ _
    have h3 : (fibrePullbackSec hY F hF v y).1 ≫ P.map (m y) = y.fiber.down.as :=
      (projectiveBundleTestMap_isPullback hY F hF (m y)).lift_fst _ _ _
    have hf : y'.fiber.down.as = f.base ≫ y.fiber.down.as :=
      Discrete.eq_of_hom f.fiber
    change (fibrePullbackSec hY F hF v y').1 ≫ P.map (m y') =
      (Sec.map ((Pseudofunctor.CoGrothendieck.map p).map f).op (fibrePullbackSec hY F hF v y)).1 ≫ P.map (m y')
    have hm : (Pseudofunctor.CoGrothendieck.map p).map f ≫ m y = m y' :=
      fibre_map_comp b v f
    rw [h1, ← hm, P.map_comp, ← Category.assoc, h2, Category.assoc, h3, hf]
  · exact (fibrePullbackSec hY F hF v y').2.trans
      (Sec.map ((Pseudofunctor.CoGrothendieck.map p).map f).op (fibrePullbackSec hY F hF v y)).2.symm

set_option backward.isDefEq.respectTransparency false in
private noncomputable def fibrePullbackLiftIso
    {S : AlgebraicGeometry.Scheme.{u}} {Y : StackOver S}
    (hY : IsDeligneMumford Y.X)
    (F : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    {r : ℕ} (hF : EtaleModuleHasRank F r)
    {V : AlgebraicGeometry.Scheme.{u}}
    (v : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom (schemeStack V) Y.X) :
    let xV := (Pseudofunctor.CoGrothendieck.map v).obj ⟨V, fibreIdV V⟩
    let b : (schemeStack ((projectiveBundleTestFun hY F hF).obj xV)).toSchPseudofunctor ⟶
        (schemeStack V).toSchPseudofunctor :=
      schemeStackMap ((projectiveBundleTestπ hY F hF).app xV)
    let p : (schemeStack ((projectiveBundleTestFun hY F hF).obj xV)).toSchPseudofunctor ⟶
        Y.X.toSchPseudofunctor := b ≫ v
    totalStackPresheafLift p (stackProjectiveBundleSections hY F hF)
        (fibrePullbackSec hY F hF v) (fibrePullbackSec_natural hY F hF v) ≫
        (stackProjectiveBundleProj Y hY F hF).left ≅ p :=
  eqToIso (totalStackPresheafLift_proj _ (stackProjectiveBundleSections hY F hF)
    (fibrePullbackSec hY F hF v) (fibrePullbackSec_natural hY F hF v))

-- The 2-fibre product over a scheme chart is an algebraic stack.
set_option backward.isDefEq.respectTransparency false in
private theorem stackProjectiveBundle_fibre_isAlgebraicStack
    {S : AlgebraicGeometry.Scheme.{u}} {Y : StackOver S}
    (hY : IsDeligneMumford Y.X)
    (F : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    {r : ℕ} (hF : EtaleModuleHasRank F r)
    {V : AlgebraicGeometry.Scheme.{u}}
    (v : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom (schemeStack V) Y.X) :
    IsAlgebraicStack
      (StackInGroupoids.twoFiberProduct
        (stackProjectiveBundleProj Y hY F hF).left v) := by
  let xV : Y.X.toSchPseudofunctor.CoGrothendieck :=
    (Pseudofunctor.CoGrothendieck.map v).obj ⟨V, fibreIdV V⟩
  let P := projectiveBundleTestFun hY F hF
  let π := projectiveBundleTestπ hY F hF
  let Pv : Scheme.{u} := P.obj xV
  let πv : Pv ⟶ V := π.app xV
  let Sec := stackProjectiveBundleSections hY F hF
  let b : (schemeStack Pv).toSchPseudofunctor ⟶ (schemeStack V).toSchPseudofunctor :=
    schemeStackMap πv
  let p : (schemeStack Pv).toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := b ≫ v
  let m : ∀ (y : (schemeStack Pv).toSchPseudofunctor.CoGrothendieck),
      (Pseudofunctor.CoGrothendieck.map p).obj y ⟶ xV :=
    fun y => (Pseudofunctor.CoGrothendieck.map v).map (fibreToTop ((Pseudofunctor.CoGrothendieck.map b).obj y))
  let s := fibrePullbackSec hY F hF v
  let a : (schemeStack Pv).toSchPseudofunctor ⟶
      totalStack (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Sec) :=
    totalStackPresheafLift p Sec s (fibrePullbackSec_natural hY F hF v)
  let e : a ≫ (stackProjectiveBundleProj Y hY F hF).left ≅ p :=
    fibrePullbackLiftIso hY F hF v
  let ψ : (schemeStack Pv).toSchPseudofunctor ⟶
      (StackInGroupoids.twoFiberProduct (stackProjectiveBundleProj Y hY F hF).left v).toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
      (stackProjectiveBundleProj Y hY F hF).left v a b e
  have hψ_equiv : ∀ (X : CategoryTheory.LocallyDiscrete Scheme.{u}ᵒᵖ),
      (ψ.app X).toFunctor.IsEquivalence := by
    rintro ⟨⟨T⟩⟩
    let X : CategoryTheory.LocallyDiscrete Scheme.{u}ᵒᵖ := ⟨op T⟩
    have eqToHom_st_app :
        ∀ {F₁ G₁ : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u, u + 1}}
          {η θ : F₁ ⟶ G₁} (h : η = θ) (t : F₁.obj X),
          ((eqToHom h).as.app X).toNatTrans.app t =
            eqToHom (congrArg (fun τ : F₁ ⟶ G₁ => (τ.app X).toFunctor.obj t) h) := by
      rintro F₁ G₁ η _ rfl t
      rfl
    have he_app : ∀ (t : (schemeStack Pv).toSchPseudofunctor.obj X),
        ((ψ.app X).toFunctor.obj t).iso.hom = 𝟙 ((p.app X).toFunctor.obj t) := by
      intro t
      dsimp only [ψ, TauCeti.Stack.twoFiberProduct.lift, Functor.toCatHom,
        TauCeti.Stack.twoFiberProduct.liftApp, TauCeti.Stack.twoFiberProduct.liftIso,
        e, fibrePullbackLiftIso, eqToIso]
      rw [eqToHom_st_app]
      exact eqToHom_refl ((p.app X).toFunctor.obj t) _
    have hfaithful : (ψ.app X).toFunctor.Faithful :=
      { map_injective := fun _ => Discrete.hom_eq }
    have hfull : (ψ.app X).toFunctor.Full :=
      { map_surjective := by
          intro t₁ t₂ φ
          have hφ_base : φ.fst.base = (v.app X).toFunctor.map φ.snd := by
            have hw := φ.w
            rw [he_app t₂, he_app t₁] at hw
            change φ.fst.base ≫ 𝟙 _ = 𝟙 _ ≫ (v.app X).toFunctor.map φ.snd at hw
            rwa [Category.comp_id, Category.id_comp] at hw
          have hm_eq :
              (Pseudofunctor.CoGrothendieck.ι Y.X.toSchPseudofunctor T).map φ.fst.base ≫
                m ⟨T, t₂⟩ = m ⟨T, t₁⟩ := by
            rw [hφ_base, fibre_v_ι_eq v T φ.snd]
            exact ((Pseudofunctor.CoGrothendieck.map v).map_comp
              ((Pseudofunctor.CoGrothendieck.ι (schemeStack V).toSchPseudofunctor T).map φ.snd)
              (fibreToTop ((Pseudofunctor.CoGrothendieck.map b).obj ⟨T, t₂⟩))).symm.trans
              (congrArg (Pseudofunctor.CoGrothendieck.map v).map (fibreToTop_unique _))
          have ht_eq : t₁ = t₂ := by
            have hfib : s ⟨T, t₁⟩ = Sec.map
                ((Pseudofunctor.CoGrothendieck.ι Y.X.toSchPseudofunctor T).map φ.fst.base).op
                (s ⟨T, t₂⟩) := Discrete.eq_of_hom φ.fst.fiber
            have hval := congrArg (fun sec => sec.1 ≫ P.map (m ⟨T, t₁⟩)) hfib
            dsimp only at hval
            have hL : (s ⟨T, t₁⟩).1 ≫ P.map (m ⟨T, t₁⟩) = t₁.down.as :=
              (projectiveBundleTestMap_isPullback hY F hF (m ⟨T, t₁⟩)).lift_fst _ _ _
            have hR1 : (Sec.map
                ((Pseudofunctor.CoGrothendieck.ι Y.X.toSchPseudofunctor T).map φ.fst.base).op
                (s ⟨T, t₂⟩)).1 ≫
                P.map ((Pseudofunctor.CoGrothendieck.ι Y.X.toSchPseudofunctor T).map φ.fst.base) =
                𝟙 T ≫ (s ⟨T, t₂⟩).1 :=
              (projectiveBundleTestMap_isPullback hY F hF _).lift_fst _ _ _
            have hR2 : (s ⟨T, t₂⟩).1 ≫ P.map (m ⟨T, t₂⟩) = t₂.down.as :=
              (projectiveBundleTestMap_isPullback hY F hF (m ⟨T, t₂⟩)).lift_fst _ _ _
            rw [hL, ← hm_eq, P.map_comp, ← Category.assoc, hR1, Category.id_comp, hR2] at hval
            exact ULift.ext (Discrete.ext hval)
          subst ht_eq
          refine ⟨𝟙 t₁, ?_⟩
          apply Limits.CategoricalPullback.hom_ext
          · apply Pseudofunctor.CoGrothendieck.Hom.ext _ _ _ Discrete.hom_eq
            have hsnd_id : φ.snd = 𝟙 _ := Discrete.hom_eq
            rw [hφ_base, hsnd_id, (v.app X).toFunctor.map_id, (ψ.app X).toFunctor.map_id]
            rfl
          · exact Discrete.hom_eq }
    have hess : (ψ.app X).toFunctor.EssSurj :=
      { mem_essImage := by
          intro z
          let base := z.fst.base
          let sec : Sec.obj (Opposite.op ⟨T, base⟩) := z.fst.fiber.down.as
          let h : (schemeStack V).toSchPseudofunctor.obj X := z.snd
          let mz : (⟨T, base⟩ : Y.X.toSchPseudofunctor.CoGrothendieck) ⟶ xV :=
            (Pseudofunctor.CoGrothendieck.ι Y.X.toSchPseudofunctor T).map z.iso.hom ≫
              (Pseudofunctor.CoGrothendieck.map v).map (fibreToTop ⟨T, h⟩)
          have hmz_base : mz.base = h.down.as := Category.id_comp h.down.as
          let t : T ⟶ Pv := sec.1 ≫ P.map mz
          have htπ : t ≫ πv = h.down.as := by
            have hnat := π.naturality mz
            dsimp only [π, P, Pv, πv] at hnat ⊢
            rw [Category.assoc, hnat]
            have hsec := sec.2
            change sec.1 ≫ (π.app ⟨T, base⟩ ≫ mz.base) = h.down.as
            rw [← Category.assoc, hsec, Category.id_comp, hmz_base]
          let tObj : (schemeStack Pv).toSchPseudofunctor.obj X := ULift.up (Discrete.mk t)
          have hbObj : (b.app X).toFunctor.obj tObj = h :=
            ULift.ext (Discrete.ext htπ)
          let sndIso : (b.app X).toFunctor.obj tObj ≅ h := eqToIso hbObj
          let baseIso : (p.app X).toFunctor.obj tObj ≅ base :=
            (v.app X).toFunctor.mapIso sndIso ≪≫ z.iso.symm
          have hm_rel :
              (Pseudofunctor.CoGrothendieck.ι Y.X.toSchPseudofunctor T).map baseIso.hom ≫ mz =
                m ⟨T, tObj⟩ := by
            dsimp only [mz, baseIso, m]
            rw [← Category.assoc, ← Functor.map_comp, Iso.trans_hom, Category.assoc,
              Iso.symm_hom, Iso.inv_hom_id, Category.comp_id]
            change (Pseudofunctor.CoGrothendieck.ι Y.X.toSchPseudofunctor T).map
                ((v.app ⟨op T⟩).toFunctor.map sndIso.hom) ≫ _ = _
            rw [fibre_v_ι_eq v T sndIso.hom]
            exact ((Pseudofunctor.CoGrothendieck.map v).map_comp
              ((Pseudofunctor.CoGrothendieck.ι (schemeStack V).toSchPseudofunctor T).map sndIso.hom)
              (fibreToTop ⟨T, h⟩)).symm.trans
              (congrArg (Pseudofunctor.CoGrothendieck.map v).map (fibreToTop_unique _))
          have hsec_eq : s ⟨T, tObj⟩ =
              Sec.map ((Pseudofunctor.CoGrothendieck.ι Y.X.toSchPseudofunctor T).map baseIso.hom).op sec := by
            apply Subtype.ext
            apply (projectiveBundleTestMap_isPullback hY F hF (m ⟨T, tObj⟩)).hom_ext
            · have hL : (s ⟨T, tObj⟩).1 ≫ P.map (m ⟨T, tObj⟩) = t :=
                (projectiveBundleTestMap_isPullback hY F hF (m ⟨T, tObj⟩)).lift_fst _ _ _
              have hR1 : (Sec.map ((Pseudofunctor.CoGrothendieck.ι Y.X.toSchPseudofunctor T).map baseIso.hom).op sec).1 ≫
                  P.map ((Pseudofunctor.CoGrothendieck.ι Y.X.toSchPseudofunctor T).map baseIso.hom) =
                  𝟙 T ≫ sec.1 :=
                (projectiveBundleTestMap_isPullback hY F hF _).lift_fst _ _ _
              have hPcomp := P.map_comp
                ((Pseudofunctor.CoGrothendieck.ι Y.X.toSchPseudofunctor T).map baseIso.hom) mz
              change (s ⟨T, tObj⟩).1 ≫ P.map (m ⟨T, tObj⟩) =
                (Sec.map ((Pseudofunctor.CoGrothendieck.ι Y.X.toSchPseudofunctor T).map baseIso.hom).op sec).1 ≫
                  P.map (m ⟨T, tObj⟩)
              rw [hL, ← hm_rel, hPcomp, ← Category.assoc, hR1, Category.id_comp]
            · exact (s ⟨T, tObj⟩).2.trans (Sec.map _ sec).2.symm
          have hsec_inv : sec =
              Sec.map ((Pseudofunctor.CoGrothendieck.ι Y.X.toSchPseudofunctor T).map baseIso.inv).op (s ⟨T, tObj⟩) := by
            rw [hsec_eq]
            change sec = (Sec.map _ ≫ Sec.map _) sec
            rw [← Functor.map_comp, ← op_comp, ← Functor.map_comp, Iso.inv_hom_id]
            erw [(Pseudofunctor.CoGrothendieck.ι Y.X.toSchPseudofunctor T).map_id, op_id, Sec.map_id]
            rfl
          let fstIso : (a.app X).toFunctor.obj tObj ≅ z.fst :=
            { hom := ⟨baseIso.hom, Discrete.eqToHom hsec_eq⟩
              inv := ⟨baseIso.inv, Discrete.eqToHom hsec_inv⟩
              hom_inv_id := Pseudofunctor.CoGrothendieck.Hom.ext _ _ baseIso.hom_inv_id Discrete.hom_eq
              inv_hom_id := Pseudofunctor.CoGrothendieck.Hom.ext _ _ baseIso.inv_hom_id Discrete.hom_eq }
          refine ⟨tObj, ⟨Limits.CategoricalPullback.mkIso fstIso sndIso ?_⟩⟩
          rw [he_app tObj]
          change baseIso.hom ≫ z.iso.hom = 𝟙 _ ≫ (v.app X).toFunctor.map sndIso.hom
          simp [baseIso] }
    exact { faithful := hfaithful, full := hfull, essSurj := hess }
  have hAlgPv : IsAlgebraicStack (schemeStack Pv) :=
    algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj Pv)
  exact (isArtinStack_equivalence_invariant ψ.equivalenceOfIsEquivalence).mp hAlgPv

private theorem stackProjectiveBundle_isAlgebraicStack_diagonal
    {S : AlgebraicGeometry.Scheme.{u}} {Y : StackOver S}
    (hY : IsDeligneMumford Y.X)
    (F : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    {r : ℕ} (hF : EtaleModuleHasRank F r) :
    ∀ (U : AlgebraicGeometry.Scheme.{u})
      (a : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom (schemeStack U)
      (stackProjectiveBundleStack Y hY F hF).X),
      IsRepresentableWith (fun _ _ _ => True) a := by
  intro U a
  obtain ⟨V, v, hv_etale, hv_surj⟩ := hY.exists_etale_atlas
  exact representable_of_etale_local hY.isAlgebraicStack
    (fun _ : PUnit.{u + 1} => V) (fun _ => v)
    (fun _ => hv_etale)
    (fun T t x => by
      obtain ⟨R, y, hy⟩ :=
        stackProjectiveBundle_atlas_jointly_surjective hY v hv_surj T t x
      exact ⟨PUnit.unit, R, y, hy⟩)
    (stackProjectiveBundleProj Y hY F hF).left
    (fun _ => stackProjectiveBundle_fibre_isAlgebraicStack hY F hF v) U a

private theorem stackProjectiveBundle_isAlgebraicStack_smoothAtlas
    {S : AlgebraicGeometry.Scheme.{u}} {Y : StackOver S}
    (hY : IsDeligneMumford Y.X)
    (F : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    {r : ℕ} (hF : EtaleModuleHasRank F r) :
    Nonempty (SmoothAtlas (stackProjectiveBundleStack Y hY F hF).X.toSchPseudofunctor) := by
  obtain ⟨V, v, hv_etale, hv_surj⟩ := hY.exists_etale_atlas
  exact nonempty_smoothAtlas_of_etale_local hY.isAlgebraicStack
    (fun _ : PUnit.{u + 1} => V) (fun _ => v)
    (fun _ => hv_etale)
    (fun T t x => by
      obtain ⟨R, y, hy⟩ :=
        stackProjectiveBundle_atlas_jointly_surjective hY v hv_surj T t x
      exact ⟨PUnit.unit, R, y, hy⟩)
    (stackProjectiveBundleProj Y hY F hF).left
    (fun _ => stackProjectiveBundle_fibre_isAlgebraicStack hY F hF v)

@[blueprint "def.locally_free_section_zero_substack.stack_projective_bundle_is_algebraic"]
theorem stackProjectiveBundle_isAlgebraicStack
    {S : AlgebraicGeometry.Scheme.{u}} {Y : StackOver S}
    (hY : IsDeligneMumford Y.X)
    (F : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    {r : ℕ} (hF : EtaleModuleHasRank F r) :
    IsAlgebraicStack (stackProjectiveBundleStack Y hY F hF).X := by
  exact
    { diagonal := stackProjectiveBundle_isAlgebraicStack_diagonal hY F hF
      nonempty_smoothAtlas := stackProjectiveBundle_isAlgebraicStack_smoothAtlas hY F hF }

end HodgeAtoms.Stack
