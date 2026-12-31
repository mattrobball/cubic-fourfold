module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_ring_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.direct_image_module_over_direct_image_ring
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous

@[expose] public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe u v w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

section ComparisonSteps

open CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open Functor.LaxMonoidal

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

/- Two presheaves of modules with the same underlying abelian presheaf are equal when the
identification of their sections is compatible with scalar multiplication. -/
theorem presheafOfModules_eq_of_presheaf_eq {E : Type u} [Category.{v} E]
    {T : Eᵒᵖ ⥤ RingCat.{w}} (P Q : PresheafOfModules.{w} T) (h : P.presheaf = Q.presheaf)
    (e : ∀ U, P.obj U → Q.obj U) (he : ∀ U x, HEq (e U x) x)
    (hs : ∀ U (r : T.obj U) (x : P.obj U), e U (r • x) = r • e U x) : P = Q := by
  have aux : ∀ (X Y : Eᵒᵖ ⥤ Ab.{w}) (_ : X = Y)
      (iX : ∀ U, Module (T.obj U) (X.obj U)) (iY : ∀ U, Module (T.obj U) (Y.obj U))
      (mX : ∀ ⦃U V : Eᵒᵖ⦄ (g : U ⟶ V) (r : T.obj U) (m : X.obj U),
        X.map g ((iX U).toSMul.smul r m) = (iX V).toSMul.smul (T.map g r) (X.map g m))
      (mY : ∀ ⦃U V : Eᵒᵖ⦄ (g : U ⟶ V) (r : T.obj U) (m : Y.obj U),
        Y.map g ((iY U).toSMul.smul r m) = (iY V).toSMul.smul (T.map g r) (Y.map g m))
      (e : ∀ U, X.obj U → Y.obj U) (_ : ∀ U x, HEq (e U x) x)
      (_ : ∀ U (r : T.obj U) (x : X.obj U),
        e U ((iX U).toSMul.smul r x) = (iY U).toSMul.smul r (e U x)),
      @PresheafOfModules.ofPresheaf _ _ T X iX mX =
        @PresheafOfModules.ofPresheaf _ _ T Y iY mY := by
    rintro X _ rfl iX iY mX mY e he hs
    have he' : ∀ U x, e U x = x := fun U x => eq_of_heq (he U x)
    obtain rfl : iX = iY := funext fun U => Module.ext' _ _ fun r x => by
      have := hs U r x
      rwa [he', he'] at this
    rfl
  exact aux P.presheaf Q.presheaf h (fun U => (P.obj U).isModule) (fun U => (Q.obj U).isModule)
    (fun _ _ g r m => P.map_smul g r m) (fun _ _ g r m => Q.map_smul g r m) e he hs

/- Sectionwise scalar multiplication on `moduleDirectImageOverDirectImageRing` is the
direct image of the internal scalar action. The `let`s match that definition, so the
identity is definitional. -/
set_option linter.style.haveILetI false in
theorem moduleDirectImageOverDirectImageRing_smul_app
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S)
    (M : SheafOfModules.{w} (ringCatSheaf S)) (U : Cᵒᵖ) :
    let f := φ.geometric
    letI : @BraidedCategory (Sheaf J (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : @BraidedCategory (Sheaf K (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : PreservesLimitsOfSize.{0, 0} f.R := f.adj.rightAdjoint_preservesLimits
    letI : PreservesFiniteProducts f.R := inferInstance
    letI : f.R.Braided := Functor.Braided.ofChosenFiniteProducts f.R
    let X := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).obj M
    let SR := (sheafCompose K (forget CommRingCat.{w})).obj S
    letI : AddGrpObj X := moduleSheafAdditiveObject S M
    letI : CommRingObj SR := ((sheafCommRingEquivCommRingObj K).functor.obj S).commRingObj
    let a : SR ⊗ X ⟶ X := moduleSheafScalarAction S M
    letI : AddGrpObj (f.R.obj X) := f.R.addGrpObjObj
    letI : MonObj (f.R.obj SR) := f.R.monObjObj SR
    letI : AddGrpObj (f.R.obj SR) := f.R.addGrpObjObj
    let act : f.R.obj SR ⊗ f.R.obj X ⟶ f.R.obj X := μ f.R SR X ≫ f.R.map a
    ∀ (s : (ringCatSheaf ((ringedDirectImage f).obj S)).obj.obj U)
      (x : (moduleDirectImageOverDirectImageRing φ M).val.obj U),
      s • x = act.hom.app U (s, x) := by
  intros
  rfl

/- Scalar multiplication on the pullback module is the original action precomposed with
`modulePullbackRingMap`, as a morphism of underlying sheaves of sets. -/
theorem modulePullbackScalarAction_map
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S)
    (M : SheafOfModules.{w} (ringCatSheaf S)) :
    let A := (ringedInverseImage φ.geometric).obj R
    let N := (SheafOfModules.pushforward.{w} (modulePullbackRingMap φ)).obj M
    let XA := (SheafOfModules.toSheaf (ringCatSheaf A) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).obj N
    let u := (sheafCompose K (forget RingCat.{w})).map (modulePullbackRingMap φ)
    moduleSheafScalarAction A N = (u ⊗ₘ 𝟙 XA) ≫ moduleSheafScalarAction S M := by
  rfl

/- Direct image of that identity. `μ` is natural, so precomposing scalars by `u`
passes through `f.R`. -/
set_option linter.style.haveILetI false in
theorem moduleDirectImageScalarAction_map
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S)
    (M : SheafOfModules.{w} (ringCatSheaf S)) :
    let f := φ.geometric
    letI : @BraidedCategory (Sheaf J (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : @BraidedCategory (Sheaf K (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : PreservesLimitsOfSize.{0, 0} f.R := f.adj.rightAdjoint_preservesLimits
    letI : PreservesFiniteProducts f.R := inferInstance
    letI : f.R.Braided := Functor.Braided.ofChosenFiniteProducts f.R
    let A := (ringedInverseImage f).obj R
    let N := (SheafOfModules.pushforward.{w} (modulePullbackRingMap φ)).obj M
    let XN := (SheafOfModules.toSheaf (ringCatSheaf A) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).obj N
    let XM := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).obj M
    let SR_A := (sheafCompose K (forget CommRingCat.{w})).obj A
    let SR_S := (sheafCompose K (forget CommRingCat.{w})).obj S
    let u := (sheafCompose K (forget RingCat.{w})).map (modulePullbackRingMap φ)
    let actN : f.R.obj SR_A ⊗ f.R.obj XN ⟶ f.R.obj XN :=
      μ f.R SR_A XN ≫ f.R.map (moduleSheafScalarAction A N)
    let actM : f.R.obj SR_S ⊗ f.R.obj XM ⟶ f.R.obj XM :=
      μ f.R SR_S XM ≫ f.R.map (moduleSheafScalarAction S M)
    actN = (f.R.map u ⊗ₘ 𝟙 (f.R.obj XN)) ≫ actM := by
  intro f A N XN XM SR_A SR_S u actN actM
  have h : moduleSheafScalarAction A N = (u ⊗ₘ 𝟙 XN) ≫ moduleSheafScalarAction S M :=
    modulePullbackScalarAction_map φ M
  letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : PreservesLimitsOfSize.{0, 0} f.R := f.adj.rightAdjoint_preservesLimits
  letI : PreservesFiniteProducts f.R := inferInstance
  letI : f.R.Braided := Functor.Braided.ofChosenFiniteProducts f.R
  have hact : actN = μ f.R SR_A XN ≫ f.R.map (moduleSheafScalarAction A N) := rfl
  have h1 : actN =
      μ f.R SR_A XN ≫ f.R.map ((u ⊗ₘ 𝟙 XN) ≫ moduleSheafScalarAction S M) :=
    hact.trans (congrArg (fun t => μ f.R SR_A XN ≫ f.R.map t) h)
  have hmap := Functor.map_comp f.R (u ⊗ₘ 𝟙 XN) (moduleSheafScalarAction S M)
  have h2 : actN =
      μ f.R SR_A XN ≫ f.R.map (u ⊗ₘ 𝟙 XN) ≫ f.R.map (moduleSheafScalarAction S M) :=
    h1.trans (congrArg (fun t => μ f.R SR_A XN ≫ t) hmap)
  have hnat := Functor.LaxMonoidal.μ_natural (F := f.R) u (𝟙 XN)
  have h3 : actN =
      (f.R.map u ⊗ₘ f.R.map (𝟙 XN)) ≫
        μ f.R ((sheafCompose K (forget RingCat.{w})).obj
            (((Functor.id D).sheafPushforwardContinuous RingCat.{w} K K).obj
              (ringCatSheaf S))) XN ≫
        f.R.map (moduleSheafScalarAction S M) :=
    h2.trans (congrArg (fun t => t ≫ f.R.map (moduleSheafScalarAction S M)) hnat.symm)
  have hid : f.R.map (𝟙 XN) = 𝟙 (f.R.obj XN) := Functor.map_id f.R XN
  have hactM : actM = μ f.R SR_S XM ≫ f.R.map (moduleSheafScalarAction S M) := rfl
  exact h3.trans (by
    rw [hid, hactM]
    rfl)

/- On sections, the direct image of the structure map is `f.R` of the pulled-back ring map. -/
theorem modulePullbackDirectImage_ringApp
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S) (U : Cᵒᵖ)
    (s : (ringCatSheaf ((ringedDirectImage φ.geometric).obj
        ((ringedInverseImage φ.geometric).obj R))).obj.obj U) :
    (RingCat.Hom.hom
        (((sheafCompose J (forget₂ CommRingCat RingCat.{w})).map
            ((ringedDirectImage φ.geometric).map φ.structureMap)).hom.app U)) s =
      ((φ.geometric.R.map
          ((sheafCompose K (forget RingCat.{w})).map (modulePullbackRingMap φ))).hom.app U)
        (show (φ.geometric.R.obj
            ((sheafCompose K (forget RingCat.{w})).obj
              (ringCatSheaf ((ringedInverseImage φ.geometric).obj R)))).obj.obj U from s) := by
  rfl

/- Sectionwise, the two module structures in the pullback comparison have the same scalar
multiplication. -/
set_option linter.style.haveILetI false in
theorem moduleDirectImageOverDirectImageRing_pullback_smul
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S)
    (M : SheafOfModules.{w} (ringCatSheaf S)) (U : Cᵒᵖ)
    (r : (ringCatSheaf ((ringedDirectImage φ.geometric).obj
      ((ringedInverseImage φ.geometric).obj R))).obj.obj U)
    (m : (moduleDirectImageOverDirectImageRing
      ({ geometric := φ.geometric, structureMap := 𝟙 _ } :
        RingedToposMorphism R ((ringedInverseImage φ.geometric).obj R))
      ((SheafOfModules.pushforward.{w} (modulePullbackRingMap φ)).obj M)).val.obj U) :
    ((moduleDirectImageOverDirectImageRing
      ({ geometric := φ.geometric, structureMap := 𝟙 _ } :
        RingedToposMorphism R ((ringedInverseImage φ.geometric).obj R))
      ((SheafOfModules.pushforward.{w} (modulePullbackRingMap φ)).obj M)).val.obj U).isModule.smul
        r m =
      (((SheafOfModules.restrictScalars
          ((sheafCompose J (forget₂ CommRingCat RingCat.{w})).map
            ((ringedDirectImage φ.geometric).map φ.structureMap))).obj
        (moduleDirectImageOverDirectImageRing φ M)).val.obj U).isModule.smul r m := by
  let ψ : RingedToposMorphism R ((ringedInverseImage φ.geometric).obj R) :=
    { geometric := φ.geometric, structureMap := 𝟙 _ }
  let N := (SheafOfModules.pushforward.{w} (modulePullbackRingMap φ)).obj M
  let b := (sheafCompose J (forget₂ CommRingCat RingCat.{w})).map
    ((ringedDirectImage φ.geometric).map φ.structureMap)
  let f := φ.geometric
  letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : PreservesLimitsOfSize.{0, 0} f.R := f.adj.rightAdjoint_preservesLimits
  letI : PreservesFiniteProducts f.R := inferInstance
  letI : f.R.Braided := Functor.Braided.ofChosenFiniteProducts f.R
  let A := (ringedInverseImage f).obj R
  let XN := (SheafOfModules.toSheaf (ringCatSheaf A) ⋙
    sheafCompose K (forget AddCommGrpCat.{w})).obj N
  let XM := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
    sheafCompose K (forget AddCommGrpCat.{w})).obj M
  let SR_A := (sheafCompose K (forget CommRingCat.{w})).obj A
  let SR_S := (sheafCompose K (forget CommRingCat.{w})).obj S
  let u := (sheafCompose K (forget RingCat.{w})).map (modulePullbackRingMap φ)
  let actN : f.R.obj SR_A ⊗ f.R.obj XN ⟶ f.R.obj XN :=
    μ f.R SR_A XN ≫ f.R.map (moduleSheafScalarAction A N)
  let actM : f.R.obj SR_S ⊗ f.R.obj XM ⟶ f.R.obj XM :=
    μ f.R SR_S XM ≫ f.R.map (moduleSheafScalarAction S M)
  have hAct : actN = (f.R.map u ⊗ₘ 𝟙 (f.R.obj XN)) ≫ actM :=
    moduleDirectImageScalarAction_map φ M
  have hL : ((moduleDirectImageOverDirectImageRing ψ N).val.obj U).isModule.smul r m =
      actN.hom.app U (r, m) :=
    moduleDirectImageOverDirectImageRing_smul_app ψ N U r m
  have hpush : actN.hom.app U (r, m) =
      ((f.R.map u ⊗ₘ 𝟙 (f.R.obj XN)) ≫ actM).hom.app U (r, m) :=
    congrArg (fun t : f.R.obj SR_A ⊗ f.R.obj XN ⟶ f.R.obj XN =>
      t.hom.app U (r, m)) hAct
  have hcomp : ((f.R.map u ⊗ₘ 𝟙 (f.R.obj XN)) ≫ actM).hom.app U (r, m) =
      actM.hom.app U ((f.R.map u).hom.app U r, m) := rfl
  have hring : (f.R.map u).hom.app U r = RingCat.Hom.hom (b.hom.app U) r :=
    (modulePullbackDirectImage_ringApp φ U r).symm
  have hinner : actM.hom.app U (RingCat.Hom.hom (b.hom.app U) r, m) =
      ((moduleDirectImageOverDirectImageRing φ M).val.obj U).isModule.smul
        (RingCat.Hom.hom (b.hom.app U) r) m :=
    (moduleDirectImageOverDirectImageRing_smul_app φ M U
      (RingCat.Hom.hom (b.hom.app U) r) m).symm
  exact hL.trans (hpush.trans (hcomp.trans
    ((congrArg (fun t => actM.hom.app U (t, m)) hring).trans hinner)))

/- Direct image along the identity-structure morphism, after scalar pullback, is
restriction of scalars of the original direct image along `f_*` of the structure map. -/
theorem moduleDirectImageOverDirectImageRing_pullback
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S)
    (M : SheafOfModules.{w} (ringCatSheaf S)) :
    moduleDirectImageOverDirectImageRing
        ({ geometric := φ.geometric, structureMap := 𝟙 _ } :
          RingedToposMorphism R ((ringedInverseImage φ.geometric).obj R))
        ((SheafOfModules.pushforward.{w} (modulePullbackRingMap φ)).obj M) =
      (SheafOfModules.restrictScalars
          ((sheafCompose J (forget₂ CommRingCat RingCat.{w})).map
            ((ringedDirectImage φ.geometric).map φ.structureMap))).obj
        (moduleDirectImageOverDirectImageRing φ M) := by
  have key : ∀ A B : SheafOfModules.{w} (ringCatSheaf ((ringedDirectImage φ.geometric).obj
      ((ringedInverseImage φ.geometric).obj R))), A.val = B.val → A = B := by
    rintro ⟨_, _⟩ ⟨_, _⟩ h
    cases h
    rfl
  refine key _ _ (presheafOfModules_eq_of_presheaf_eq _ _ rfl (fun _ x => x)
    (fun _ _ => HEq.rfl) ?_)
  intro U r m
  exact moduleDirectImageOverDirectImageRing_pullback_smul φ M U r m

end ComparisonSteps


end CategoryTheory.Sheaf
