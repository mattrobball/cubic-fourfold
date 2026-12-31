module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.CoverLifting
import Mathlib.CategoryTheory.Sites.EpiMono
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Over
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Restriction.Closed
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PushforwardExact
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposModuleRestriction
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposRingImageAdjunction

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite
open Stacks.Sheaves.ToposPullback Stacks.Sheaves.ToposPushforward
open Stacks.Sheaves.RingedToposModules

universe u

namespace HodgeAtoms

section Helpers

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}

private noncomputable def restrictScalarsIdIso {D : Type u} [SmallCategory D]
    {K : GrothendieckTopology D} (S : Sheaf K RingCat.{u}) :
    SheafOfModules.restrictScalars.{u} (𝟙 S) ≅ 𝟭 (SheafOfModules.{u} S) :=
  NatIso.ofComponents
    (fun M => (SheafOfModules.fullyFaithfulForget _).preimageIso
      (PresheafOfModules.isoMk
        (fun U =>
          { hom := ModuleCat.ofHom
              (X := ((SheafOfModules.restrictScalars (𝟙 S)).obj M).val.obj U)
              (Y := M.val.obj U)
              { toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
            inv := ModuleCat.ofHom
              (X := M.val.obj U)
              (Y := ((SheafOfModules.restrictScalars (𝟙 S)).obj M).val.obj U)
              { toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
            hom_inv_id := rfl
            inv_hom_id := rfl })
        (fun _ _ _ => rfl)))
    (fun _ => rfl)

private noncomputable def restrictScalarsCompIso {D : Type u} [SmallCategory D]
    {K : GrothendieckTopology D} {R₁ R₂ R₃ : Sheaf K RingCat.{u}}
    (f : R₁ ⟶ R₂) (g : R₂ ⟶ R₃) :
    SheafOfModules.restrictScalars.{u} g ⋙ SheafOfModules.restrictScalars.{u} f ≅
      SheafOfModules.restrictScalars.{u} (f ≫ g) :=
  NatIso.ofComponents
    (fun M => (SheafOfModules.fullyFaithfulForget _).preimageIso
      (PresheafOfModules.isoMk
        (fun U =>
          { hom := ModuleCat.ofHom
              (X := ((SheafOfModules.restrictScalars f).obj
                ((SheafOfModules.restrictScalars g).obj M)).val.obj U)
              (Y := ((SheafOfModules.restrictScalars (f ≫ g)).obj M).val.obj U)
              { toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
            inv := ModuleCat.ofHom
              (X := ((SheafOfModules.restrictScalars (f ≫ g)).obj M).val.obj U)
              (Y := ((SheafOfModules.restrictScalars f).obj
                ((SheafOfModules.restrictScalars g).obj M)).val.obj U)
              { toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
            hom_inv_id := rfl
            inv_hom_id := rfl })
        (fun _ _ _ => rfl)))
    (fun _ => rfl)

private noncomputable def restrictScalarsEquiv {D : Type u} [SmallCategory D]
    {K : GrothendieckTopology D} {R₁ R₂ : Sheaf K RingCat.{u}} (e : R₁ ≅ R₂) :
    SheafOfModules.{u} R₂ ≌ SheafOfModules.{u} R₁ :=
  CategoryTheory.Equivalence.mk
    (SheafOfModules.restrictScalars.{u} e.hom)
    (SheafOfModules.restrictScalars.{u} e.inv)
    ((restrictScalarsIdIso R₂).symm ≪≫
      eqToIso (congrArg SheafOfModules.restrictScalars.{u} e.inv_hom_id.symm) ≪≫
      (restrictScalarsCompIso e.inv e.hom).symm)
    (restrictScalarsCompIso e.hom e.inv ≪≫
      eqToIso (congrArg SheafOfModules.restrictScalars.{u} e.hom_inv_id) ≪≫
      restrictScalarsIdIso R₁)

private theorem isLeftAdjoint_pushforward_of_cocontinuous_isIso
    {D₁ D₂ : Type u} [SmallCategory D₁] [SmallCategory D₂]
    {K₁ : GrothendieckTopology D₁} {K₂ : GrothendieckTopology D₂}
    (G : D₁ ⥤ D₂) [G.IsContinuous K₁ K₂] [G.IsCocontinuous K₁ K₂]
    {O : Sheaf K₂ RingCat.{u}} {O' : Sheaf K₁ RingCat.{u}}
    (φ : O' ⟶ (G.sheafPushforwardContinuous RingCat.{u} K₁ K₂).obj O) [IsIso φ] :
    (SheafOfModules.pushforward.{u} (F := G) φ).IsLeftAdjoint := by
  let f : Stacks.MorphismOfTopoi (Sheaf K₁ (Type u)) (Sheaf K₂ (Type u)) :=
    { inverseImage := G.sheafPushforwardContinuous (Type u) K₁ K₂
      pushforward := G.sheafPushforwardCocontinuous (Type u) K₁ K₂
      adj := G.sheafAdjunctionCocontinuous (Type u) K₁ K₂
      preservesFiniteLimits := inferInstance }
  let rO : inverseImageRingSheaf f O ≅ (G.sheafPushforwardContinuous RingCat.{u} K₁ K₂).obj O :=
    restrictionRingIso K₁ K₂ G O
  let eq1 := restrictScalarsEquiv rO
  let eq2 := restrictScalarsEquiv (asIso φ)
  have h1 : inverseImageModules f O ⋙ eq1.inverse ≅ restrictionModules K₁ K₂ G O :=
    Functor.isoWhiskerRight (restrictionModuleIso K₁ K₂ G O) eq1.inverse ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (restrictionModules K₁ K₂ G O) eq1.unitIso.symm ≪≫
      Functor.rightUnitor _
  have hadj1 : restrictionModules K₁ K₂ G O ⊣ eq1.functor ⋙ directImageModules f O :=
    ((inverseImageAdjDirectImageModules f O).comp eq1.symm.toAdjunction).ofNatIsoLeft h1
  have h2 : restrictionModules K₁ K₂ G O ⋙ eq2.functor ≅
      SheafOfModules.pushforward.{u} (F := G) φ :=
    eqToIso (restrictionModules_comp_restrictScalars K₁ K₂ G O φ)
  exact ((hadj1.comp eq2.toAdjunction).ofNatIsoLeft h2).isLeftAdjoint

private theorem isLeftAdjoint_overMap (S : Sheaf J RingCat.{u}) {X Y : C} (a : X ⟶ Y) :
    (SheafOfModules.overMap.{u} S a).IsLeftAdjoint :=
  isLeftAdjoint_pushforward_of_cocontinuous_isIso (K₁ := J.over X) (K₂ := J.over Y) (Over.map a) _

private noncomputable def dualContravariantFunctorGeneric
    {ℳ : Type*} [Category* ℳ] [MonoidalCategory ℳ] [MonoidalClosed ℳ] (O : ℳ) :
    ℳ ⥤ ℳᵒᵖ where
  obj M := op ((ihom M).obj O)
  map φ := ((MonoidalClosed.pre φ).app O).op
  map_id M := Quiver.Hom.unop_inj (by simp)
  map_comp φ ψ := Quiver.Hom.unop_inj (by
    change ((MonoidalClosed.pre (φ ≫ ψ)).app O) =
      (MonoidalClosed.pre ψ).app O ≫ (MonoidalClosed.pre φ).app O
    apply MonoidalClosed.uncurry_injective
    simp [MonoidalClosed.uncurry_pre_app])

private noncomputable def dualContravariantAdjunctionGeneric
    {ℳ : Type*} [Category* ℳ] [MonoidalCategory ℳ] [SymmetricCategory ℳ] [MonoidalClosed ℳ]
    (O : ℳ) :
    dualContravariantFunctorGeneric O ⊣ (dualContravariantFunctorGeneric O).leftOp :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun M N =>
        { toFun := fun α =>
            MonoidalClosed.curry ((β_ N.unop M).hom ≫ MonoidalClosed.uncurry α.unop)
          invFun := fun β =>
            (MonoidalClosed.curry ((β_ M N.unop).hom ≫ MonoidalClosed.uncurry β)).op
          left_inv := fun α => Quiver.Hom.unop_inj (by
            apply MonoidalClosed.uncurry_injective
            change MonoidalClosed.uncurry (MonoidalClosed.curry ((β_ M N.unop).hom ≫
              MonoidalClosed.uncurry (MonoidalClosed.curry
                ((β_ N.unop M).hom ≫ MonoidalClosed.uncurry α.unop)))) = _
            simp only [MonoidalClosed.uncurry_curry, ← Category.assoc,
              SymmetricCategory.symmetry, Category.id_comp]
            rfl)
          right_inv := fun β => by
            apply MonoidalClosed.uncurry_injective
            change MonoidalClosed.uncurry (MonoidalClosed.curry ((β_ N.unop M).hom ≫
              MonoidalClosed.uncurry (MonoidalClosed.curry
                ((β_ M N.unop).hom ≫ MonoidalClosed.uncurry β)))) = _
            simp only [MonoidalClosed.uncurry_curry, ← Category.assoc,
              SymmetricCategory.symmetry, Category.id_comp] }
      homEquiv_naturality_left_symm := fun {M' M N} f β => Quiver.Hom.unop_inj (by
        let β' : M ⟶ (ihom N.unop).obj O := β
        apply MonoidalClosed.uncurry_injective
        change MonoidalClosed.uncurry (MonoidalClosed.curry
            ((β_ M' N.unop).hom ≫ MonoidalClosed.uncurry (f ≫ β'))) =
          MonoidalClosed.uncurry (MonoidalClosed.curry
            ((β_ M N.unop).hom ≫ MonoidalClosed.uncurry β') ≫ (MonoidalClosed.pre f).app O)
        have hpe : M' ◁ (MonoidalClosed.pre f).app O ≫ (ihom.ev M').app O =
            f ▷ ((ihom M).obj O) ≫ (ihom.ev M).app O := by
          simp [MonoidalClosed.pre]
        rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left,
          ← Category.assoc, ← BraidedCategory.braiding_naturality_left, Category.assoc]
        conv_rhs =>
          rw [MonoidalClosed.uncurry_eq, MonoidalCategory.whiskerLeft_comp_assoc,
            hpe, MonoidalCategory.whisker_exchange_assoc,
            ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry])
      homEquiv_naturality_right := fun {M N N'} α g => by
        let α' : N.unop ⟶ (ihom M).obj O := α.unop
        apply MonoidalClosed.uncurry_injective
        change MonoidalClosed.uncurry (MonoidalClosed.curry
            ((β_ N'.unop M).hom ≫ MonoidalClosed.uncurry (g.unop ≫ α'))) =
          MonoidalClosed.uncurry (MonoidalClosed.curry
            ((β_ N.unop M).hom ≫ MonoidalClosed.uncurry α') ≫
            (MonoidalClosed.pre g.unop).app O)
        have hpe : N'.unop ◁ (MonoidalClosed.pre g.unop).app O ≫ (ihom.ev N'.unop).app O =
            g.unop ▷ ((ihom N.unop).obj O) ≫ (ihom.ev N.unop).app O := by
          simp [MonoidalClosed.pre]
        rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left,
          ← Category.assoc, ← BraidedCategory.braiding_naturality_left, Category.assoc]
        conv_rhs =>
          rw [MonoidalClosed.uncurry_eq, MonoidalCategory.whiskerLeft_comp_assoc,
            hpe, MonoidalCategory.whisker_exchange_assoc,
            ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry] }

private theorem epi_of_toSheaf_isLocallySurjective
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {S : Sheaf J RingCat.{u}} {M N : SheafOfModules.{u} S} (φ : M ⟶ N)
    (h : Presheaf.IsLocallySurjective J ((SheafOfModules.toSheaf S).map φ).hom) :
    Epi φ := by
  have : Sheaf.IsLocallySurjective ((SheafOfModules.toSheaf S).map φ) := h
  have : Epi ((SheafOfModules.toSheaf S).map φ) :=
    (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u} ((SheafOfModules.toSheaf S).map φ)).mp this
  exact Functor.epi_of_epi_map (SheafOfModules.toSheaf S) this

private theorem toSheaf_isLocallySurjective_of_epi
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {S : Sheaf J RingCat.{u}} {M N : SheafOfModules.{u} S} (φ : M ⟶ N) [Epi φ] :
    Presheaf.IsLocallySurjective J ((SheafOfModules.toSheaf S).map φ).hom := by
  have : PreservesColimit (span φ φ) (SheafOfModules.toSheaf S) := by
    let L := PresheafOfModules.sheafification (R := S) (𝟙 S.obj)
    let adj := PresheafOfModules.sheafificationAdjunction (R := S) (𝟙 S.obj)
    let Rt := SheafOfModules.forget S ⋙ PresheafOfModules.restrictScalars (𝟙 S.obj)
    let K : WalkingSpan ⥤ PresheafOfModules S.obj := span φ φ ⋙ Rt
    have : PreservesColimit K (L ⋙ SheafOfModules.toSheaf S) :=
      preservesColimit_of_natIso K
        (PresheafOfModules.sheafificationCompToSheaf (R := S) (𝟙 S.obj)).symm
    let e : span φ φ ≅ K ⋙ L :=
      (Functor.rightUnitor (span φ φ)).symm ≪≫
        Functor.isoWhiskerLeft (span φ φ) (asIso adj.counit).symm ≪≫
        (Functor.associator (span φ φ) Rt L).symm
    have : PreservesColimit (K ⋙ L) (SheafOfModules.toSheaf S) :=
      preservesColimit_of_preserves_colimit_cocone
        (isColimitOfPreserves L (colimit.isColimit K))
        (isColimitOfPreserves (L ⋙ SheafOfModules.toSheaf S) (colimit.isColimit K))
    exact preservesColimit_of_iso_diagram (SheafOfModules.toSheaf S) e.symm
  have := preserves_epi_of_preservesColimit (SheafOfModules.toSheaf S) φ
  exact (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u}
    ((SheafOfModules.toSheaf S).map φ)).mpr inferInstance

private theorem shortExact_over
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{u}]
    [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    {S : Sheaf J RingCat.{u}} {A B D : SheafOfModules.{u} S}
    {f : A ⟶ B} {g : B ⟶ D} {hfg : f ≫ g = 0}
    (hseq : (ShortComplex.mk f g hfg).ShortExact) (Z : C) :
    ((ShortComplex.mk f g hfg).map (SheafOfModules.overFunctor S Z)).ShortExact := by
  have := hseq.mono_f
  have := hseq.epi_g
  have hL : (SheafOfModules.overFunctor.{u} S Z).IsLeftAdjoint :=
    isLeftAdjoint_pushforward_of_cocontinuous_isIso (K₁ := J.over Z) (K₂ := J) (Over.forget Z)
      (𝟙 (S.over Z))
  have : PreservesColimitsOfSize.{0, 0} (SheafOfModules.overFunctor.{u} S Z) :=
    preservesColimitsOfSize_shrink.{0, u, 0, u} (SheafOfModules.overFunctor.{u} S Z)
  have : PreservesFiniteColimits (SheafOfModules.overFunctor.{u} S Z) := inferInstance
  have : PreservesLimitsOfSize.{u, u} (SheafOfModules.overFunctor.{u} S Z) := by
    change PreservesLimitsOfSize.{u, u}
      (SheafOfModules.pushforward.{u} (F := Over.forget Z) (𝟙 (S.over Z)))
    infer_instance
  have : PreservesLimitsOfSize.{0, 0} (SheafOfModules.overFunctor.{u} S Z) :=
    preservesLimitsOfSize_shrink.{0, u, 0, u} (SheafOfModules.overFunctor.{u} S Z)
  have : PreservesFiniteLimits (SheafOfModules.overFunctor.{u} S Z) := inferInstance
  have : (SheafOfModules.overFunctor.{u} S Z).PreservesMonomorphisms := inferInstance
  have : (SheafOfModules.overFunctor.{u} S Z).PreservesEpimorphisms := inferInstance
  have : Mono ((SheafOfModules.overFunctor S Z).map f) := inferInstance
  have : Epi ((SheafOfModules.overFunctor S Z).map g) := inferInstance
  exact hseq.map (SheafOfModules.overFunctor S Z)

end Helpers

/-- Dualizing a short exact sequence `0 → A → B → D → 0` of sheaves of modules over the
underlying sheaf of rings of a sheaf `R` of commutative rings on a small site `(C, J)`, with
`D` locally free of finite type, yields a short exact sequence `0 → D^∨ → B^∨ → A^∨ → 0`
of internal-Hom duals. -/
@[blueprint "short_exact_dual_of_locally_free"]
theorem shortExactDualOfLocallyFree
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{u}]
    [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    {R : Sheaf J CommRingCat.{u}}
    {A B D : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)}
    (f : A ⟶ B) (g : B ⟶ D) (hfg : f ≫ g = 0)
    (hseq : (ShortComplex.mk f g hfg).ShortExact)
    [D.IsLocallyFree] [D.IsFiniteType] :
    ∃ hzero : ((MonoidalClosed.pre g).app
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R)) :
          SheafOfModules.dual (R := R) D ⟶ SheafOfModules.dual (R := R) B) ≫
        ((MonoidalClosed.pre f).app
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R)) :
          SheafOfModules.dual (R := R) B ⟶ SheafOfModules.dual (R := R) A) = 0,
      (ShortComplex.mk
        ((MonoidalClosed.pre g).app
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R)) :
          SheafOfModules.dual (R := R) D ⟶ SheafOfModules.dual (R := R) B)
        ((MonoidalClosed.pre f).app
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R)) :
          SheafOfModules.dual (R := R) B ⟶ SheafOfModules.dual (R := R) A)
        hzero).ShortExact := by
  have : HasSheafify J AddCommGrpCat.{u} :=
    Stacks.CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat.{u} J
  have : ∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{u} := fun X =>
    Stacks.CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat.{u} (J.over X)
  let H := dualContravariantFunctorGeneric
    (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))
  have hHL : H.IsLeftAdjoint :=
    (dualContravariantAdjunctionGeneric
      (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))).isLeftAdjoint
  have : H.PreservesZeroMorphisms := ⟨fun X Y => Quiver.Hom.unop_inj (by
    change (MonoidalClosed.pre (0 : X ⟶ Y)).app _ = 0
    apply MonoidalClosed.uncurry_injective
    simp)⟩
  have hzero : ((MonoidalClosed.pre g).app
        (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))) ≫
      ((MonoidalClosed.pre f).app
        (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))) = 0 :=
    ((ShortComplex.mk f g hfg).map H).unop.zero
  refine ⟨hzero, ?_⟩
  have hmono : Mono ((MonoidalClosed.pre g).app
      (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))) := by
    have := hseq.epi_g
    have hepi : Epi (H.map g) :=
      epi_of_isColimit_cofork <| (CokernelCofork.ofπ g (kernel.condition g)).mapIsColimit
        (Abelian.epiIsCokernelOfKernel (KernelFork.ofι _ (kernel.condition g)) (kernelIsKernel g))
        H
    exact (op_epi_iff _).1 hepi
  have hexact : (ShortComplex.mk
      ((MonoidalClosed.pre g).app
        (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R)))
      ((MonoidalClosed.pre f).app
        (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R)))
      hzero).Exact := by
    have := hseq.epi_g
    exact (hseq.exact.map_of_epi_of_preservesCokernel H inferInstance inferInstance).unop
  have hepi : Epi ((MonoidalClosed.pre f).app
      (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))) := by
    apply epi_of_toSheaf_isLocallySurjective
    refine ⟨fun {U} x => ?_⟩
    obtain ⟨q, hq⟩ := SheafOfModules.IsLocallyFree.exists_isLocallyFreeData (M := D)
    obtain ⟨p, hp⟩ : ∃ p : D.LocalGeneratorsData.{u}, p.IsFiniteType :=
      SheafOfModules.IsFiniteType.exists_localGeneratorsData D
    refine J.transitive (q.coversTop U) _ ?_
    rintro V a ⟨i, ⟨hV⟩⟩
    refine J.transitive (p.coversTop V) _ ?_
    rintro W b ⟨j, ⟨hW⟩⟩
    let F₁ := SheafOfModules.overMap.{u} (TauCeti.SheafOfModules.ringCatSheaf R) (b ≫ hV)
    let F₂ := SheafOfModules.overMap.{u} (TauCeti.SheafOfModules.ringCatSheaf R) hW
    have : F₁.IsLeftAdjoint :=
      isLeftAdjoint_overMap (TauCeti.SheafOfModules.ringCatSheaf R) (b ≫ hV)
    have : F₂.IsLeftAdjoint :=
      isLeftAdjoint_overMap (TauCeti.SheafOfModules.ringCatSheaf R) hW
    have : PreservesColimitsOfSize.{u, u} F₁ := inferInstance
    have : PreservesColimitsOfSize.{u, u} F₂ := inferInstance
    let η₁ := (SheafOfModules.overMapUnitIso (R := TauCeti.SheafOfModules.ringCatSheaf R) (b ≫ hV)).symm
    let η₂ := (SheafOfModules.overMapUnitIso (R := TauCeti.SheafOfModules.ringCatSheaf R) hW).symm
    let e₁ := (SheafOfModules.overFunctorMap (TauCeti.SheafOfModules.ringCatSheaf R) (b ≫ hV)).app D
    let e₂ := (SheafOfModules.overFunctorMap (TauCeti.SheafOfModules.ringCatSheaf R) hW).app D
    let σ : (D.over W).GeneratingSections :=
      ((q.generators i).map F₁ η₁).ofEpi e₁.hom
    let τ : (D.over W).GeneratingSections :=
      ((p.generators j).map F₂ η₂).ofEpi e₂.hom
    have hσ_iso : IsIso σ.π := by
      have : IsIso (q.generators i).π := hq.isIso i
      have h1 : IsIso ((q.generators i).map F₁ η₁).π := by
        rw [SheafOfModules.GeneratingSections.map_π_eq]
        exact @IsIso.comp_isIso _ _ _ _ _ _ _ (Iso.isIso_hom _) (Functor.map_isIso F₁ _)
      dsimp [σ]
      rw [SheafOfModules.GeneratingSections.ofEpi_π]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 (Iso.isIso_hom e₁)
    have hτ_fin : τ.IsFiniteType := by
      have : (p.generators j).IsFiniteType := hp.isFiniteType j
      have : ((p.generators j).map F₂ η₂).IsFiniteType := inferInstance
      exact ⟨inferInstanceAs (Finite ((p.generators j).map F₂ η₂).I)⟩
    obtain ⟨ρ, hρ_iso, hρ_fin⟩ :=
      SheafOfModules.GeneratingSections.exists_isIso_π_isFiniteType (R := R.over W) σ τ
        (hσ := hσ_iso) (hτ := hτ_fin)
    have : IsIso ρ.π := hρ_iso
    have : Finite ρ.I := hρ_fin.finite
    let : Fintype ρ.I := Fintype.ofFinite ρ.I
    have hg_ls : Presheaf.IsLocallySurjective J
        ((SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf R)).map g).hom := by
      have := hseq.epi_g
      exact toSheaf_isLocallySurjective_of_epi g
    let S : Sieve W := Finset.univ.inf fun k : ρ.I =>
      Presheaf.imageSieve
        ((SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf R)).map g).hom
        (_root_.SheafOfModules.overSectionsEquiv D W (ρ.s k))
    have hS : S ∈ J W := by
      classical
      have hfin : ∀ t : Finset ρ.I, (t.inf fun k : ρ.I =>
          Presheaf.imageSieve
            ((SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf R)).map g).hom
            (_root_.SheafOfModules.overSectionsEquiv D W (ρ.s k))) ∈ J W := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp [J.top_mem W]
        | insert k t _ ih =>
          rw [Finset.inf_insert]
          exact J.intersection_covering
            (hg_ls.imageSieve_mem (_root_.SheafOfModules.overSectionsEquiv D W (ρ.s k))) ih
      exact hfin Finset.univ
    refine J.superset_covering ?_ hS
    intro Z c hc
    have hck : ∀ k : ρ.I, ∃ bk : B.val.obj (op Z),
        g.val.app (op Z) bk =
          D.val.map c.op (_root_.SheafOfModules.overSectionsEquiv D W (ρ.s k)) := fun k =>
      (Finset.inf_le (Finset.mem_univ k) : S ≤ _) c hc
    choose bk hbk using hck
    let Fc : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf (R.over W)) ⥤
        SheafOfModules ((TauCeti.SheafOfModules.ringCatSheaf R).over Z) :=
      SheafOfModules.overMap.{u} (TauCeti.SheafOfModules.ringCatSheaf R) c
    have : Fc.IsLeftAdjoint :=
      isLeftAdjoint_overMap (TauCeti.SheafOfModules.ringCatSheaf R) c
    have : PreservesColimitsOfSize.{u, u} Fc := inferInstance
    let ηc : SheafOfModules.unit ((TauCeti.SheafOfModules.ringCatSheaf R).over Z) ≅
        Fc.obj (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf (R.over W))) :=
      (SheafOfModules.overMapUnitIso (R := TauCeti.SheafOfModules.ringCatSheaf R) c).symm
    let ec : Fc.obj (D.over W) ≅ D.over Z :=
      (SheafOfModules.overFunctorMap (TauCeti.SheafOfModules.ringCatSheaf R) c).app D
    let ρZ : (D.over Z).GeneratingSections := (ρ.map Fc ηc).ofEpi ec.hom
    have hρZ_iso : IsIso ρZ.π := by
      have h1 : IsIso (ρ.map Fc ηc).π :=
        (SheafOfModules.GeneratingSections.map_π_eq ρ Fc ηc).symm ▸
          @IsIso.comp_isIso _ _ _ _ _ _ _ (Iso.isIso_hom _) (Functor.map_isIso Fc _)
      dsimp [ρZ]
      rw [SheafOfModules.GeneratingSections.ofEpi_π]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 (Iso.isIso_hom ec)
    let s₀ : SheafOfModules.free ρZ.I ⟶ B.over Z :=
      (B.over Z).freeHomEquiv.symm fun k =>
        (_root_.SheafOfModules.overSectionsEquiv B Z).symm (bk k)
    have hs₀_comp : s₀ ≫ g.over Z = ρZ.π := by
      apply (D.over Z).freeHomEquiv.injective
      funext k
      apply (_root_.SheafOfModules.overSectionsEquiv D Z).injective
      have h1 : (_root_.SheafOfModules.overSectionsEquiv D Z)
          ((D.over Z).freeHomEquiv (s₀ ≫ g.over Z) k) = g.val.app (op Z) (bk k) := by
        rw [SheafOfModules.freeHomEquiv_comp_apply, SheafOfModules.overSectionsEquiv_apply]
        have hs0k : (B.over Z).freeHomEquiv s₀ k =
            (_root_.SheafOfModules.overSectionsEquiv B Z).symm (bk k) :=
          congrFun ((B.over Z).freeHomEquiv.apply_symm_apply _) k
        rw [hs0k]
        change (g.val.app (op Z))
            (((_root_.SheafOfModules.overSectionsEquiv B Z).symm (bk k)).eval (op (Over.mk (𝟙 Z)))) = _
        rw [← SheafOfModules.overSectionsEquiv_apply, Equiv.apply_symm_apply]
      have h2 : (_root_.SheafOfModules.overSectionsEquiv D Z)
          ((D.over Z).freeHomEquiv ρZ.π k) =
          D.val.map c.op (_root_.SheafOfModules.overSectionsEquiv D W (ρ.s k)) := by
        rw [Equiv.apply_symm_apply, SheafOfModules.overSectionsEquiv_apply]
        have hW : _root_.SheafOfModules.overSectionsEquiv D W (ρ.s k) =
            (ρ.s k).eval (op (Over.mk (𝟙 W))) :=
          SheafOfModules.overSectionsEquiv_apply D W (ρ.s k)
        rw [hW]
        change (ec.hom.val.app (op (Over.mk (𝟙 Z))))
            ((((ρ.map Fc ηc).s k)).eval (op (Over.mk (𝟙 Z)))) = _
        have hρm : (((ρ.map Fc ηc).s k)).eval (op (Over.mk (𝟙 Z))) =
            (ρ.s k).eval (op (Over.mk c)) := by
          let DW : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf (R.over W)) := D.over W
          have hιρ : SheafOfModules.ιFree k ≫ ρ.π = DW.unitHomEquiv.symm (ρ.s k) :=
            (SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply ρ.π k).symm.trans
              (congrArg DW.unitHomEquiv.symm (congrFun (DW.freeHomEquiv.apply_symm_apply ρ.s) k))
          have hstep : SheafOfModules.ιFree k ≫ (SheafOfModules.mapFreeIso Fc ρ.I ηc).hom ≫
              Fc.map ρ.π = ηc.hom ≫ Fc.map (DW.unitHomEquiv.symm (ρ.s k)) :=
            (SheafOfModules.ιFree_mapFreeIso_hom_assoc Fc ρ.I ηc k (Fc.map ρ.π)).trans
              (congrArg (ηc.hom ≫ ·) ((Fc.map_comp _ _).symm.trans (congrArg Fc.map hιρ)))
          refine (congrArg (fun φ => ((Fc.obj DW).unitHomEquiv φ).eval (op (Over.mk (𝟙 Z))))
            hstep).trans ?_
          change ((Fc.map (DW.unitHomEquiv.symm (ρ.s k))).val.app (op (Over.mk (𝟙 Z))))
              ((ηc.hom.val.app (op (Over.mk (𝟙 Z)))) (1 : R.obj.obj (op Z))) = _
          have hη1 : (ηc.hom.val.app (op (Over.mk (𝟙 Z)))) (1 : R.obj.obj (op Z)) =
              (1 : R.obj.obj (op Z)) := rfl
          rw [hη1]
          have heval : ((Fc.map (DW.unitHomEquiv.symm (ρ.s k))).val.app (op (Over.mk (𝟙 Z))))
              (1 : R.obj.obj (op Z)) =
              (ρ.s k).eval (op (Over.mk (𝟙 Z ≫ c))) :=
            congrArg (fun s => s.eval (op (Over.mk (𝟙 Z ≫ c))))
              (DW.unitHomEquiv.apply_symm_apply (ρ.s k))
          rw [heval]
          have hprop := ((ρ.s k).property
            (Over.homMk (𝟙 Z) (by simp) : Over.mk (𝟙 Z ≫ c) ⟶ Over.mk c).op).symm
          refine hprop.trans ?_
          change (D.val.presheaf.map (𝟙 (op Z))) ((ρ.s k).eval (op (Over.mk c))) = _
          rw [CategoryTheory.Functor.map_id]
          rfl
        rw [hρm]
        exact ((ρ.s k).property (Over.homMk c : Over.mk c ⟶ Over.mk (𝟙 W)).op).symm
      rw [h1, h2, hbk k]
    let s : D.over Z ⟶ B.over Z := inv ρZ.π ≫ s₀
    have hs : s ≫ g.over Z = 𝟙 (D.over Z) := by
      simp [s, hs₀_comp]
    have hseqZ := shortExact_over hseq Z
    have hsplit : (𝟙 (B.over Z) - g.over Z ≫ s) ≫ g.over Z = 0 := by
      simp [Category.assoc, hs]
    let r : B.over Z ⟶ A.over Z :=
      hseqZ.fIsKernel.lift (KernelFork.ofι (𝟙 (B.over Z) - g.over Z ≫ s) hsplit)
    have hrf : r ≫ f.over Z = 𝟙 (B.over Z) - g.over Z ≫ s :=
      hseqZ.fIsKernel.fac (KernelFork.ofι (𝟙 (B.over Z) - g.over Z ≫ s) hsplit) .zero
    have hfr : f.over Z ≫ r = 𝟙 (A.over Z) := by
      have : Mono (f.over Z) := hseqZ.mono_f
      rw [← cancel_mono (f.over Z), Category.assoc, hrf, Category.id_comp,
        Preadditive.comp_sub, Category.comp_id, ← Category.assoc]
      have hfgZ : f.over Z ≫ g.over Z = 0 :=
        ((ShortComplex.mk f g hfg).map (SheafOfModules.overFunctor _ Z)).zero
      simp [hfgZ]
    let : MonoidalCategory (SheafOfModules.{u} ((TauCeti.SheafOfModules.ringCatSheaf R).over Z)) :=
      TauCeti.SheafOfModules.monoidalCategory (R.over Z)
    let : MonoidalClosed (SheafOfModules.{u} ((TauCeti.SheafOfModules.ringCatSheaf R).over Z)) :=
      TauCeti.SheafOfModules.monoidalClosed (R.over Z)
    let F := SheafOfModules.overFunctor (TauCeti.SheafOfModules.ringCatSheaf R) Z
    let unitZ := SheafOfModules.unit ((TauCeti.SheafOfModules.ringCatSheaf R).over Z)
    let unitR := SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R)
    let dB : (SheafOfModules.dual (R := R) B).over Z ≅ (ihom (B.over Z)).obj unitZ :=
      B.overDualIso R Z
    let dA : (SheafOfModules.dual (R := R) A).over Z ≅ (ihom (A.over Z)).obj unitZ :=
      A.overDualIso R Z
    have hnat : ((MonoidalClosed.pre f).app unitR).over Z ≫ dA.hom =
        dB.hom ≫ (MonoidalClosed.pre (f.over Z)).app unitZ := by
      have hdA : dA.hom = (A.overIhomComparison R Z).app unitR ≫
          (ihom (A.over Z)).map (_root_.SheafOfModules.overUnitIso (R := R) Z).hom :=
        SheafOfModules.overDualIso_hom R Z A
      have hdB : dB.hom = (B.overIhomComparison R Z).app unitR ≫
          (ihom (B.over Z)).map (_root_.SheafOfModules.overUnitIso (R := R) Z).hom :=
        SheafOfModules.overDualIso_hom R Z B
      rw [hdA, hdB, SheafOfModules.overIhomComparison_def, SheafOfModules.overIhomComparison_def]
      have hcomp := CategoryTheory.Functor.map_pre_app_comp_ihomComparison_app F f unitR
      have hnatU := ((MonoidalClosed.pre (F.map f)).naturality
        (_root_.SheafOfModules.overUnitIso (R := R) Z).hom).symm
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (ihom (A.over Z)).map (_root_.SheafOfModules.overUnitIso (R := R) Z).hom)
          hcomp).trans
          ((Category.assoc _ _ _).trans
            ((congrArg ((F.ihomComparison B).app unitR ≫ ·) hnatU).trans
              (Category.assoc _ _ _).symm)))
    let sec : (SheafOfModules.dual (R := R) A).over Z ⟶
        (SheafOfModules.dual (R := R) B).over Z :=
      dA.hom ≫ (MonoidalClosed.pre r).app unitZ ≫ dB.inv
    have hsec : sec ≫ ((MonoidalClosed.pre f).app unitR).over Z = 𝟙 _ := by
      rw [← cancel_mono dA.hom, Category.assoc, hnat, Category.id_comp]
      change (dA.hom ≫ (MonoidalClosed.pre r).app unitZ ≫ dB.inv) ≫
          dB.hom ≫ (MonoidalClosed.pre (f.over Z)).app unitZ = dA.hom
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
      have hpre : (MonoidalClosed.pre r).app unitZ ≫
          (MonoidalClosed.pre (f.over Z)).app unitZ =
          (MonoidalClosed.pre (f.over Z ≫ r)).app unitZ :=
        congrArg Quiver.Hom.unop ((dualContravariantFunctorGeneric unitZ).map_comp (f.over Z) r).symm
      rw [hpre, hfr, MonoidalClosed.pre_id]
      simp
    let y : (SheafOfModules.dual (R := R) B).val.obj (op Z) :=
      sec.val.app (op (Over.mk (𝟙 Z)))
        ((SheafOfModules.dual (R := R) A).val.map ((c ≫ b) ≫ a).op x)
    refine ⟨y, ?_⟩
    have := ConcreteCategory.congr_hom
      (congrArg (fun μ => μ.val.app (op (Over.mk (𝟙 Z)))) hsec)
      ((SheafOfModules.dual (R := R) A).val.map ((c ≫ b) ≫ a).op x)
    exact this
  exact { mono_f := hmono, epi_g := hepi, exact := hexact }

end HodgeAtoms
