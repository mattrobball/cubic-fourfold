module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_etale_object_data
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.CategoryTheory.InducedCategory
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackCone
import Mathlib.CategoryTheory.MorphismProperty.Limits
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_private.helpers_0
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1_2
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import TauCeti.CategoryTheory.Sites.Descent.Discrete

/-!
# Fibre products in the étale site of scheme objects of an algebraic space

New-layer restatement (over all schemes of a universe `u`, no base) of the old node
`…etale_site_cohomology.fibre_products` (stated there for algebraic spaces over `Spec ℂ` at
universe 0; nothing in it uses the complex numbers).
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- For an algebraic space `X`, fibre products exist in its small étale site of scheme objects
(with stored charts): for étale `U → W` and `V → W` over `X` with `U, V, W` schemes, `U ×_W V`
is again a scheme étale over `X`, and it is the fibre product there. -/
@[blueprint "def.stack_layer.users.obstruction_theory.fibre_products"]
theorem schemeObjectSite_hasPullbacks (X : AlgSpace.{u}) :
    HasPullbacks (InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)) := by
  refine @hasPullbacks_of_hasLimit_cospan _ _ ?_
  intro A B W f g
  have hFF := fullyFaithfulInducedFunctor
    (fun Q : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => Q.object)
  have hsub : ∀ (C : Scheme.{u}ᵒᵖ)
      (M N : (ofAlgSpace X).toSchPseudofunctor.obj ⟨C⟩), Subsingleton (M ⟶ N) :=
    fun _ M N => inferInstanceAs
      (Subsingleton ((show ULift (Discrete _) from M).down ⟶
        (show ULift (Discrete _) from N).down))
  have hom_ext : ∀ {U V : AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor}
      {a b : EtaleSiteHom U V}, a.φ = b.φ → a = b := by
    intro U V a b hab
    exact EtaleSiteHom.ext_α hab (fun C x => by
      cases a
      cases b
      dsimp at hab
      subst hab
      exact heq_of_eq ((hsub C _ _).elim _ _))
  have isoEtale {Y Z : AlgSpace.{u}} (i : Y ≅ Z) : IsEtaleSpaceHom i.hom := by
    refine isEtaleSpaceHom_of_isPullback i.hom (fun T t => ?_)
    refine ⟨yoneda.obj T, IsAlgebraicSpace.yoneda_obj T, t ≫ i.inv.hom,
      yoneda.map (𝟙 T), ?_, ?_⟩
    · exact IsPullback.of_vert_isIso ⟨by simp [Category.assoc]⟩
    · exact (holdsViaSome_etale_iff_scheme_etale_component (𝟙 T)).2
        (inferInstance : Etale (𝟙 T))
  have hDM : IsDeligneMumford (ofAlgSpace X) := algebraicSpace_isDeligneMumford X
  have hfφ : IsEtaleSpaceHom f.hom.φ := etaleSiteHom_isEtale (ofAlgSpace X) hDM f.hom
  have hgφ : IsEtaleSpaceHom g.hom.φ := etaleSiteHom_isEtale (ofAlgSpace X) hDM g.hom
  let fSp : AlgSpace.ofScheme.obj A.U ⟶ AlgSpace.ofScheme.obj W.U :=
    A.chart.inv ≫ f.hom.φ ≫ W.chart.hom
  let gSp : AlgSpace.ofScheme.obj B.U ⟶ AlgSpace.ofScheme.obj W.U :=
    B.chart.inv ≫ g.hom.φ ≫ W.chart.hom
  let fSch : A.U ⟶ W.U := AlgSpace.ofScheme.preimage fSp
  let gSch : B.U ⟶ W.U := AlgSpace.ofScheme.preimage gSp
  have hfmap : AlgSpace.ofScheme.map fSch = fSp := AlgSpace.ofScheme.map_preimage fSp
  have hgmap : AlgSpace.ofScheme.map gSch = gSp := AlgSpace.ofScheme.map_preimage gSp
  have hfEt : Etale fSch :=
    (schemeYoneda_morphism_isEtale_iff W.U A.U fSch).2 (by
      rw [hfmap]
      exact isEtaleSpaceHom_comp (A.chart.inv ≫ f.hom.φ) W.chart.hom
        (isEtaleSpaceHom_comp A.chart.inv f.hom.φ (isoEtale A.chart.symm) hfφ)
        (isoEtale W.chart))
  have hgEt : Etale gSch :=
    (schemeYoneda_morphism_isEtale_iff W.U B.U gSch).2 (by
      rw [hgmap]
      exact isEtaleSpaceHom_comp (B.chart.inv ≫ g.hom.φ) W.chart.hom
        (isEtaleSpaceHom_comp B.chart.inv g.hom.φ (isoEtale B.chart.symm) hgφ)
        (isoEtale W.chart))
  have hfstEt : Etale (pullback.fst fSch gSch) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback fSch gSch).flip hgEt
  have hsndEt : Etale (pullback.snd fSch gSch) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback fSch gSch) hfEt
  let Psch : Scheme.{u} := pullback fSch gSch
  let φA : AlgSpace.ofScheme.obj Psch ⟶ A.object.V :=
    AlgSpace.ofScheme.map (pullback.fst fSch gSch) ≫ A.chart.inv
  let φB : AlgSpace.ofScheme.obj Psch ⟶ B.object.V :=
    AlgSpace.ofScheme.map (pullback.snd fSch gSch) ≫ B.chart.inv
  have hφA : IsEtaleSpaceHom φA :=
    isEtaleSpaceHom_comp _ _ ((schemeYoneda_morphism_isEtale_iff A.U Psch _).1 hfstEt)
      (isoEtale A.chart.symm)
  have hφB : IsEtaleSpaceHom φB :=
    isEtaleSpaceHom_comp _ _ ((schemeYoneda_morphism_isEtale_iff B.U Psch _).1 hsndEt)
      (isoEtale B.chart.symm)
  let vP : (ofAlgSpace (AlgSpace.ofScheme.obj Psch)).toSchPseudofunctor.StrongTrans
      (ofAlgSpace X).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom φA.hom ≫ A.object.v
  have hvP : IsRepresentableWith (HoldsViaSome @Etale) vP :=
    compositionRepresentableEtale _ _ ((isEtaleSpaceHom_iff φA).1 hφA) A.object.isEtale
  let Pobj : AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor :=
    { V := AlgSpace.ofScheme.obj Psch
      v := vP
      isEtale := hvP }
  let Pdata : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor :=
    { object := Pobj
      U := Psch
      chart := Iso.refl _ }
  have hφsq : φA ≫ f.hom.φ = φB ≫ g.hom.φ := by
    have hcomp : pullback.fst fSch gSch ≫ fSch = pullback.snd fSch gSch ≫ gSch :=
      pullback.condition
    have h1 : φA ≫ f.hom.φ ≫ W.chart.hom =
        AlgSpace.ofScheme.map (pullback.fst fSch gSch ≫ fSch) := by
      rw [show φA = AlgSpace.ofScheme.map (pullback.fst fSch gSch) ≫ A.chart.inv from rfl,
        Category.assoc]
      rw [show A.chart.inv ≫ f.hom.φ ≫ W.chart.hom = fSp from rfl]
      rw [← hfmap]
      exact (AlgSpace.ofScheme.map_comp _ _).symm
    have h2 : φB ≫ g.hom.φ ≫ W.chart.hom =
        AlgSpace.ofScheme.map (pullback.snd fSch gSch ≫ gSch) := by
      rw [show φB = AlgSpace.ofScheme.map (pullback.snd fSch gSch) ≫ B.chart.inv from rfl,
        Category.assoc]
      rw [show B.chart.inv ≫ g.hom.φ ≫ W.chart.hom = gSp from rfl]
      rw [← hgmap]
      exact (AlgSpace.ofScheme.map_comp _ _).symm
    exact (Iso.cancel_iso_hom_right_assoc φA f.hom.φ φB g.hom.φ W.chart).1
      (h1.trans ((congrArg AlgSpace.ofScheme.map hcomp).trans h2.symm))
  have hpres : φA.hom ≫ f.hom.φ.hom = φB.hom ≫ g.hom.φ.hom :=
    congrArg (fun e : AlgSpace.ofScheme.obj Psch ⟶ W.object.V => e.hom) hφsq
  let FP := (ofAlgSpace (AlgSpace.ofScheme.obj Psch)).toSchPseudofunctor
  let FA := (ofAlgSpace A.object.V).toSchPseudofunctor
  let FB := (ofAlgSpace B.object.V).toSchPseudofunctor
  let FW := (ofAlgSpace W.object.V).toSchPseudofunctor
  let FX := (ofAlgSpace X).toSchPseudofunctor
  let eCompA : @Iso (FP ⟶ FW) _
      ((Pseudofunctor.ofPresheafMap.{u + 1} φA.hom ≫
        Pseudofunctor.ofPresheafMap.{u + 1} f.hom.φ.hom) : FP ⟶ FW)
      (Pseudofunctor.ofPresheafMap.{u + 1} (φA.hom ≫ f.hom.φ.hom)) :=
    (Pseudofunctor.ofPresheafMapComp.{u + 1} φA.hom f.hom.φ.hom).symm
  let eSq : @Iso (FP ⟶ FW) _
      (Pseudofunctor.ofPresheafMap.{u + 1} (φA.hom ≫ f.hom.φ.hom))
      (Pseudofunctor.ofPresheafMap.{u + 1} (φB.hom ≫ g.hom.φ.hom)) :=
    eqToIso (congrArg
      (fun α : (AlgSpace.ofScheme.obj Psch).obj ⟶ W.object.V.obj =>
        (Pseudofunctor.ofPresheafMap.{u + 1} α : FP ⟶ FW))
      hpres)
  let eCompB : @Iso (FP ⟶ FW) _
      (Pseudofunctor.ofPresheafMap.{u + 1} (φB.hom ≫ g.hom.φ.hom))
      ((Pseudofunctor.ofPresheafMap.{u + 1} φB.hom ≫
        Pseudofunctor.ofPresheafMap.{u + 1} g.hom.φ.hom) : FP ⟶ FW) :=
    Pseudofunctor.ofPresheafMapComp.{u + 1} φB.hom g.hom.φ.hom
  let step1 : @Iso (FP ⟶ FX) _ Pobj.v
      ((Pseudofunctor.ofPresheafMap.{u + 1} φA.hom ≫
        (Pseudofunctor.ofPresheafMap.{u + 1} f.hom.φ.hom ≫ W.object.v)) : FP ⟶ FX) :=
    @Bicategory.whiskerLeftIso SchPseudofunctor.{u} _ FP FA FX
      (Pseudofunctor.ofPresheafMap.{u + 1} φA.hom)
      A.object.v
      (Pseudofunctor.ofPresheafMap.{u + 1} f.hom.φ.hom ≫ W.object.v)
      f.hom.iso
  let step2 : @Iso (FP ⟶ FX) _
      ((Pseudofunctor.ofPresheafMap.{u + 1} φA.hom ≫
        (Pseudofunctor.ofPresheafMap.{u + 1} f.hom.φ.hom ≫ W.object.v)) : FP ⟶ FX)
      (((Pseudofunctor.ofPresheafMap.{u + 1} φA.hom ≫
          Pseudofunctor.ofPresheafMap.{u + 1} f.hom.φ.hom) ≫ W.object.v) : FP ⟶ FX) :=
    (@Bicategory.associator SchPseudofunctor.{u} _ FP FA FW FX
      (Pseudofunctor.ofPresheafMap.{u + 1} φA.hom)
      (Pseudofunctor.ofPresheafMap.{u + 1} f.hom.φ.hom) W.object.v).symm
  let step3 : @Iso (FP ⟶ FX) _
      (((Pseudofunctor.ofPresheafMap.{u + 1} φA.hom ≫
          Pseudofunctor.ofPresheafMap.{u + 1} f.hom.φ.hom) ≫ W.object.v) : FP ⟶ FX)
      ((Pseudofunctor.ofPresheafMap.{u + 1} (φA.hom ≫ f.hom.φ.hom) ≫ W.object.v) : FP ⟶ FX) :=
    @Bicategory.whiskerRightIso SchPseudofunctor.{u} _ FP FW FX
      (Pseudofunctor.ofPresheafMap.{u + 1} φA.hom ≫
        Pseudofunctor.ofPresheafMap.{u + 1} f.hom.φ.hom)
      (Pseudofunctor.ofPresheafMap.{u + 1} (φA.hom ≫ f.hom.φ.hom))
      eCompA W.object.v
  let step4 : @Iso (FP ⟶ FX) _
      ((Pseudofunctor.ofPresheafMap.{u + 1} (φA.hom ≫ f.hom.φ.hom) ≫ W.object.v) : FP ⟶ FX)
      ((Pseudofunctor.ofPresheafMap.{u + 1} (φB.hom ≫ g.hom.φ.hom) ≫ W.object.v) : FP ⟶ FX) :=
    @Bicategory.whiskerRightIso SchPseudofunctor.{u} _ FP FW FX
      (Pseudofunctor.ofPresheafMap.{u + 1} (φA.hom ≫ f.hom.φ.hom))
      (Pseudofunctor.ofPresheafMap.{u + 1} (φB.hom ≫ g.hom.φ.hom))
      eSq W.object.v
  let step5 : @Iso (FP ⟶ FX) _
      ((Pseudofunctor.ofPresheafMap.{u + 1} (φB.hom ≫ g.hom.φ.hom) ≫ W.object.v) : FP ⟶ FX)
      (((Pseudofunctor.ofPresheafMap.{u + 1} φB.hom ≫
          Pseudofunctor.ofPresheafMap.{u + 1} g.hom.φ.hom) ≫ W.object.v) : FP ⟶ FX) :=
    @Bicategory.whiskerRightIso SchPseudofunctor.{u} _ FP FW FX
      (Pseudofunctor.ofPresheafMap.{u + 1} (φB.hom ≫ g.hom.φ.hom))
      (Pseudofunctor.ofPresheafMap.{u + 1} φB.hom ≫
        Pseudofunctor.ofPresheafMap.{u + 1} g.hom.φ.hom)
      eCompB W.object.v
  let step6 : @Iso (FP ⟶ FX) _
      (((Pseudofunctor.ofPresheafMap.{u + 1} φB.hom ≫
          Pseudofunctor.ofPresheafMap.{u + 1} g.hom.φ.hom) ≫ W.object.v) : FP ⟶ FX)
      ((Pseudofunctor.ofPresheafMap.{u + 1} φB.hom ≫
        (Pseudofunctor.ofPresheafMap.{u + 1} g.hom.φ.hom ≫ W.object.v)) : FP ⟶ FX) :=
    @Bicategory.associator SchPseudofunctor.{u} _ FP FB FW FX
      (Pseudofunctor.ofPresheafMap.{u + 1} φB.hom)
      (Pseudofunctor.ofPresheafMap.{u + 1} g.hom.φ.hom) W.object.v
  let step7 : @Iso (FP ⟶ FX) _
      ((Pseudofunctor.ofPresheafMap.{u + 1} φB.hom ≫
        (Pseudofunctor.ofPresheafMap.{u + 1} g.hom.φ.hom ≫ W.object.v)) : FP ⟶ FX)
      ((Pseudofunctor.ofPresheafMap.{u + 1} φB.hom ≫ B.object.v) : FP ⟶ FX) :=
    @Bicategory.whiskerLeftIso SchPseudofunctor.{u} _ FP FB FX
      (Pseudofunctor.ofPresheafMap.{u + 1} φB.hom)
      (Pseudofunctor.ofPresheafMap.{u + 1} g.hom.φ.hom ≫ W.object.v)
      B.object.v g.hom.iso.symm
  let sndIso : @Iso (FP ⟶ FX) _ Pobj.v
      (Pseudofunctor.ofPresheafMap.{u + 1} φB.hom ≫ B.object.v) :=
    step1 ≪≫ step2 ≪≫ step3 ≪≫ step4 ≪≫ step5 ≪≫ step6 ≪≫ step7
  let Pind : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun Q : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => Q.object) :=
    Pdata
  let fstE : EtaleSiteHom Pobj A.object := ⟨φA, Iso.refl _⟩
  let sndE : EtaleSiteHom Pobj B.object := ⟨φB, sndIso⟩
  let fstHom : Pind ⟶ A := InducedCategory.homMk fstE
  let sndHom : Pind ⟶ B := InducedCategory.homMk sndE
  have hcond : fstHom ≫ f = sndHom ≫ g := by
    apply InducedCategory.hom_ext
    apply hom_ext
    exact hφsq
  let cone : PullbackCone f g := PullbackCone.mk fstHom sndHom hcond
  have hlim : IsLimit cone := by
    refine PullbackCone.isLimitAux' cone fun s => ?_
    let sA : s.pt.U ⟶ A.U :=
      AlgSpace.ofScheme.preimage (s.pt.chart.inv ≫ s.fst.hom.φ ≫ A.chart.hom)
    let sB : s.pt.U ⟶ B.U :=
      AlgSpace.ofScheme.preimage (s.pt.chart.inv ≫ s.snd.hom.φ ≫ B.chart.hom)
    have hsA : AlgSpace.ofScheme.map sA =
        s.pt.chart.inv ≫ s.fst.hom.φ ≫ A.chart.hom :=
      AlgSpace.ofScheme.map_preimage _
    have hsB : AlgSpace.ofScheme.map sB =
        s.pt.chart.inv ≫ s.snd.hom.φ ≫ B.chart.hom :=
      AlgSpace.ofScheme.map_preimage _
    have hφcone : s.fst.hom.φ ≫ f.hom.φ = s.snd.hom.φ ≫ g.hom.φ :=
      congrArg (fun e : s.pt ⟶ W => e.hom.φ) s.condition
    have hscomm : sA ≫ fSch = sB ≫ gSch := by
      apply AlgSpace.ofScheme.map_injective
      rw [Functor.map_comp, Functor.map_comp, hsA, hsB, hfmap, hgmap]
      rw [show fSp = A.chart.inv ≫ f.hom.φ ≫ W.chart.hom from rfl,
        show gSp = B.chart.inv ≫ g.hom.φ ≫ W.chart.hom from rfl]
      simp only [Category.assoc, A.chart.hom_inv_id_assoc, B.chart.hom_inv_id_assoc]
      have htail : s.pt.chart.inv ≫ (s.fst.hom.φ ≫ f.hom.φ) ≫ W.chart.hom =
          s.pt.chart.inv ≫ (s.snd.hom.φ ≫ g.hom.φ) ≫ W.chart.hom :=
        congrArg (fun e => s.pt.chart.inv ≫ e ≫ W.chart.hom) hφcone
      simpa only [Category.assoc] using htail
    let lSch : s.pt.U ⟶ Psch := pullback.lift sA sB hscomm
    let φ_lift : s.pt.object.V ⟶ Pobj.V :=
      s.pt.chart.hom ≫ AlgSpace.ofScheme.map lSch
    have hφfst : φ_lift ≫ φA = s.fst.hom.φ := by
      show (s.pt.chart.hom ≫ AlgSpace.ofScheme.map (pullback.lift sA sB hscomm)) ≫
          (AlgSpace.ofScheme.map (pullback.fst fSch gSch) ≫ A.chart.inv) = s.fst.hom.φ
      rw [Category.assoc]
      conv_lhs =>
        arg 2
        rw [← Category.assoc]
      rw [← AlgSpace.ofScheme.map_comp, pullback.lift_fst, hsA]
      simp only [Category.assoc, s.pt.chart.hom_inv_id_assoc, A.chart.hom_inv_id, Category.comp_id]
    have hφsnd : φ_lift ≫ φB = s.snd.hom.φ := by
      show (s.pt.chart.hom ≫ AlgSpace.ofScheme.map (pullback.lift sA sB hscomm)) ≫
          (AlgSpace.ofScheme.map (pullback.snd fSch gSch) ≫ B.chart.inv) = s.snd.hom.φ
      rw [Category.assoc]
      conv_lhs =>
        arg 2
        rw [← Category.assoc]
      rw [← AlgSpace.ofScheme.map_comp, pullback.lift_snd, hsB]
      simp only [Category.assoc, s.pt.chart.hom_inv_id_assoc, B.chart.hom_inv_id, Category.comp_id]
    have hpresLift : s.fst.hom.φ.hom = φ_lift.hom ≫ φA.hom :=
      congrArg (fun e : s.pt.object.V ⟶ A.object.V => e.hom) hφfst.symm
    let FS := (ofAlgSpace s.pt.object.V).toSchPseudofunctor
    let stepL1 : @Iso (FS ⟶ FX) _ s.pt.object.v
        ((Pseudofunctor.ofPresheafMap.{u + 1} s.fst.hom.φ.hom ≫ A.object.v) : FS ⟶ FX) :=
      s.fst.hom.iso
    let eLift : @Iso (FS ⟶ FA) _
        (Pseudofunctor.ofPresheafMap.{u + 1} s.fst.hom.φ.hom)
        (Pseudofunctor.ofPresheafMap.{u + 1} (φ_lift.hom ≫ φA.hom)) :=
      eqToIso (congrArg
        (fun α : s.pt.object.V.obj ⟶ A.object.V.obj =>
          (Pseudofunctor.ofPresheafMap.{u + 1} α : FS ⟶ FA))
        hpresLift)
    let stepL2 : @Iso (FS ⟶ FX) _
        ((Pseudofunctor.ofPresheafMap.{u + 1} s.fst.hom.φ.hom ≫ A.object.v) : FS ⟶ FX)
        ((Pseudofunctor.ofPresheafMap.{u + 1} (φ_lift.hom ≫ φA.hom) ≫ A.object.v) : FS ⟶ FX) :=
      @Bicategory.whiskerRightIso SchPseudofunctor.{u} _ FS FA FX
        (Pseudofunctor.ofPresheafMap.{u + 1} s.fst.hom.φ.hom)
        (Pseudofunctor.ofPresheafMap.{u + 1} (φ_lift.hom ≫ φA.hom))
        eLift A.object.v
    let stepL3 : @Iso (FS ⟶ FX) _
        ((Pseudofunctor.ofPresheafMap.{u + 1} (φ_lift.hom ≫ φA.hom) ≫ A.object.v) : FS ⟶ FX)
        (((Pseudofunctor.ofPresheafMap.{u + 1} φ_lift.hom ≫
            Pseudofunctor.ofPresheafMap.{u + 1} φA.hom) ≫ A.object.v) : FS ⟶ FX) :=
      @Bicategory.whiskerRightIso SchPseudofunctor.{u} _ FS FA FX
        (Pseudofunctor.ofPresheafMap.{u + 1} (φ_lift.hom ≫ φA.hom))
        (Pseudofunctor.ofPresheafMap.{u + 1} φ_lift.hom ≫
          Pseudofunctor.ofPresheafMap.{u + 1} φA.hom)
        (Pseudofunctor.ofPresheafMapComp.{u + 1} φ_lift.hom φA.hom) A.object.v
    let stepL4 : @Iso (FS ⟶ FX) _
        (((Pseudofunctor.ofPresheafMap.{u + 1} φ_lift.hom ≫
            Pseudofunctor.ofPresheafMap.{u + 1} φA.hom) ≫ A.object.v) : FS ⟶ FX)
        ((Pseudofunctor.ofPresheafMap.{u + 1} φ_lift.hom ≫
          (Pseudofunctor.ofPresheafMap.{u + 1} φA.hom ≫ A.object.v)) : FS ⟶ FX) :=
      @Bicategory.associator SchPseudofunctor.{u} _ FS FP FA FX
        (Pseudofunctor.ofPresheafMap.{u + 1} φ_lift.hom)
        (Pseudofunctor.ofPresheafMap.{u + 1} φA.hom) A.object.v
    let liftIso : @Iso (FS ⟶ FX) _ s.pt.object.v
        (Pseudofunctor.ofPresheafMap.{u + 1} φ_lift.hom ≫ Pobj.v) :=
      stepL1 ≪≫ stepL2 ≪≫ stepL3 ≪≫ stepL4
    let liftE : EtaleSiteHom s.pt.object Pobj := ⟨φ_lift, liftIso⟩
    let liftHom : s.pt ⟶ Pind := InducedCategory.homMk liftE
    refine ⟨liftHom, ?_, ?_, ?_⟩
    · apply InducedCategory.hom_ext
      apply hom_ext
      exact hφfst
    · apply InducedCategory.hom_ext
      apply hom_ext
      exact hφsnd
    · intro m hmf hmg
      let mSch : s.pt.U ⟶ Psch :=
        AlgSpace.ofScheme.preimage (s.pt.chart.inv ≫ m.hom.φ)
      have hmA : mSch ≫ pullback.fst fSch gSch = sA := by
        apply AlgSpace.ofScheme.map_injective
        rw [Functor.map_comp, AlgSpace.ofScheme.map_preimage, hsA]
        have hφm : m.hom.φ ≫ φA = s.fst.hom.φ :=
          congrArg EtaleSiteHom.φ (congrArg InducedCategory.Hom.hom hmf)
        rw [show φA = AlgSpace.ofScheme.map (pullback.fst fSch gSch) ≫ A.chart.inv from rfl]
          at hφm
        have hφm' : m.hom.φ ≫ AlgSpace.ofScheme.map (pullback.fst fSch gSch) =
            s.fst.hom.φ ≫ A.chart.hom := by
          have hcompφ := congrArg (fun e => e ≫ A.chart.hom) hφm
          simpa [Category.assoc, A.chart.inv_hom_id, Category.comp_id] using hcompφ
        simp [Category.assoc, hφm']
      have hmB : mSch ≫ pullback.snd fSch gSch = sB := by
        apply AlgSpace.ofScheme.map_injective
        rw [Functor.map_comp, AlgSpace.ofScheme.map_preimage, hsB]
        have hφm : m.hom.φ ≫ φB = s.snd.hom.φ :=
          congrArg EtaleSiteHom.φ (congrArg InducedCategory.Hom.hom hmg)
        rw [show φB = AlgSpace.ofScheme.map (pullback.snd fSch gSch) ≫ B.chart.inv from rfl]
          at hφm
        have hφm' : m.hom.φ ≫ AlgSpace.ofScheme.map (pullback.snd fSch gSch) =
            s.snd.hom.φ ≫ B.chart.hom := by
          have hcompφ := congrArg (fun e => e ≫ B.chart.hom) hφm
          simpa [Category.assoc, B.chart.inv_hom_id, Category.comp_id] using hcompφ
        simp [Category.assoc, hφm']
      have hmSch : mSch = lSch :=
        pullback.hom_ext
          (hmA.trans (pullback.lift_fst sA sB hscomm).symm)
          (hmB.trans (pullback.lift_snd sA sB hscomm).symm)
      have hmφ : m.hom.φ = φ_lift := by
        calc m.hom.φ
            = s.pt.chart.hom ≫ s.pt.chart.inv ≫ m.hom.φ :=
              (s.pt.chart.hom_inv_id_assoc m.hom.φ).symm
          _ = s.pt.chart.hom ≫ AlgSpace.ofScheme.map mSch := by
                rw [AlgSpace.ofScheme.map_preimage (s.pt.chart.inv ≫ m.hom.φ)]
          _ = s.pt.chart.hom ≫ AlgSpace.ofScheme.map lSch := by rw [hmSch]
          _ = φ_lift := rfl
      exact hFF.map_injective (hom_ext (show m.hom.φ = liftE.φ from hmφ))
  exact HasLimit.mk ⟨cone, hlim⟩

end HodgeAtoms.Stack
