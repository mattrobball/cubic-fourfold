module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_differential
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_etale.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_specification.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_specification.linearization.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.square_pullback_map
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_differential_nat
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "BaseAct(" G "," F ")" => trivialCoherentAction (yonedaGrp.obj G) (F).val

/-- The conormal differential of coherent fixed conormal data is equivariant for its two
linearizations. -/
theorem coherentFixedConormalDifferential_isEquivariant (r : ℕ)
    {S : Scheme.{u}} {F X : FppfSliceStack S}
    (A : CoherentGroupPresheafAction
      (yonedaGrp.obj (splitTorusOver S (ULift (Fin r)))) X.val)
    (α : (BaseAct(splitTorusOver S (ULift (Fin r)),F)).action ⟶ A.action)
    (i : StackOver.Hom (OnBase F) (OnBase X))
    (e : CoGrothendieck.map i.left ⋙ sliceExtensionTotalComparison X.val ≅
      sliceExtensionTotalComparison F.val ⋙ CoGrothendieck.map
        (show F.val ⟶ X.val from
          (BaseAct(splitTorusOver S (ULift (Fin r)),F)).restrict ▸ A.restrict ▸
            (yonedaGrp.obj (splitTorusOver S (ULift (Fin r)))).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α))
    (vertical : ∀ z, (CoGrothendieck.forget X.val).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison F.val).obj z).base) (e.hom.app z))
    (hi : Stack.IsClosedImmersion i.left)
    (hF : IsDeligneMumford (OnBase F).X) (hX : IsDeligneMumford (OnBase X).X)
    (hGF : IsDeligneMumford (groupSchemeActionProduct
      (splitTorusOver S (ULift (Fin r))).X (OnBase F)).X)
    (hGX : IsDeligneMumford (groupSchemeActionProduct
      (splitTorusOver S (ULift (Fin r))).X (OnBase X)).X)
    (hGGF : IsDeligneMumford (tripDom (G := (splitTorusOver S (ULift (Fin r))).X) (OnBase F).toBase)) :
    let D := coherentFixedConormalDifferential A α i e vertical hi hF hX hGF hGX hGGF
    IsEquivariantModuleHom r F hF D.conormalLinearization D.differentialsLinearization
      D.differential := by
  dsimp only
  let G : Grp (Over S) := splitTorusOver S (ULift (Fin r))
  generalize hD : coherentFixedConormalDifferential A α i e vertical hi hF hX hGF hGX hGGF = D
  have hspec : IsCoherentFixedConormal A α i e vertical hF hX hGF hGX hGGF D := by
    rw [← hD]
    exact coherentFixedConormalDifferential_spec A α i e vertical hi hF hX hGF hGX hGGF
  rcases D with ⟨c, d, df, cl, dl⟩
  rw [IsCoherentFixedConormal_def] at hspec
  dsimp only at hspec
  obtain ⟨_, _, hc, hd, hdiff, _, _, _, _, _, _, _, _, _, hLin⟩ := hspec
  subst hc
  subst hd
  have hdiff' : df = dmConormalDifferential hF hX (schemeStack_isDeligneMumford S)
      i.left (OnBase X).toBase := eq_of_heq hdiff
  subst hdiff'
  have hLin' := (IsCoherentFixedConormalLinearization_def A α i e vertical hF hX hGF hGX hGGF
    { conormal := dmConormalModule i.left hX hF
      differentials := (dmModulePullback i.left hX hF).obj (dmBaseDifferentials hX (OnBase X).toBase)
      differential := dmConormalDifferential hF hX (schemeStack_isDeligneMumford S)
        i.left (OnBase X).toBase
      conormalLinearization := cl
      differentialsLinearization := dl }).mp hLin
  refine Exists.elim hLin' fun hb1 hLin1 => ?_
  refine Exists.elim hLin1 fun hb2 hLin2 => ?_
  have hCLin := hLin2.1
  refine Exists.elim hLin2.2 fun p hLin3 => ?_
  refine Exists.elim hLin3 fun a hLin4 => ?_
  have hp := hLin4.1
  have ha := hLin4.2.1
  have hDLin := hLin4.2.2
  let prF := groupSchemeActionProjectionPseudofunctor G.X (OnBase F)
  let prX := groupSchemeActionProjectionPseudofunctor G.X (OnBase X)
  let j := (groupSchemeActionProductMap G.X i).left
  let act := (coherentActionMorphism A).left
  let fix : (prF ≫ i.left :
      (groupSchemeActionProduct G.X (OnBase F)).X.toSchPseudofunctor ⟶
        (OnBase X).X.toSchPseudofunctor) ≅ j ≫ act :=
    Bicategory.whiskerRightIso (trivialCoherentActionUnitCell G F) i.left ≪≫
      coherentActionMorphismCell (BaseAct(G,F)) A α i e vertical
  let before : (prF ≫ i.left :
      (groupSchemeActionProduct G.X (OnBase F)).X.toSchPseudofunctor ⟶
        (OnBase X).X.toSchPseudofunctor) ≅ j ≫ prX :=
    eqToIso (groupSchemeActionProductMap_projections G.X i).2.symm
  let Ω := dmBaseDifferentials hX (OnBase X).toBase
  let fst := actFst (G := G.X) (OnBase X).toBase
  let d0 := dmConormalDifferential hF hX (schemeStack_isDeligneMumford S)
    i.left (OnBase X).toBase
  let d1 := dmConormalDifferential hGF hGX (schemeStack_isDeligneMumford G.X.left) j fst
  let b1 := dmConormalBaseChange hF hX hGF hGX i.left prX prF j before
  let b2 := dmConormalBaseChange hF hX hGF hGX i.left act prF j fix
  let θC : (dmModulePullback prF hF hGF).obj (dmConormalModule i.left hX hF) ≅
      (dmModulePullback prF hF hGF).obj (dmConormalModule i.left hX hF) :=
    @asIso _ _ _ _ b1 hb1 ≪≫ (@asIso _ _ _ _ b2 hb2).symm
  let θΩ : (dmModulePullback prF hF hGF).obj ((dmModulePullback i.left hX hF).obj Ω) ≅
      (dmModulePullback prF hF hGF).obj ((dmModulePullback i.left hX hF).obj Ω) :=
    fixedModuleDescentIso i.left j prX act prF prF before fix
      hX hF hGX hGF Ω (p ≪≫ a.symm)
  let SqB := squarePullbackMap hF hX hGF hGX i.left prX prF j before p.hom
  let SqA := squarePullbackMap hF hX hGF hGX i.left act prF j fix a.hom
  have hB : (dmModulePullback prF hF hGF).map d0 ≫ SqB = b1 ≫ d1 := by
    dsimp only [SqB, b1, d0, d1, Ω]
    rw [squarePullbackMap_def, etalePullbackTwoIso_eq]
    have h := dmConormalBaseChange_comp_differential
      hF hX (schemeStack_isDeligneMumford S) hGF hGX (schemeStack_isDeligneMumford G.X.left)
      i.left (OnBase X).toBase prX prF j fst before p.hom hp
    dsimp only at h
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc] at h ⊢
    exact h.symm
  have hA : (dmModulePullback prF hF hGF).map d0 ≫ SqA = b2 ≫ d1 := by
    dsimp only [SqA, b2, d0, d1, Ω]
    rw [squarePullbackMap_def, etalePullbackTwoIso_eq]
    have h := dmConormalBaseChange_comp_differential
      hF hX (schemeStack_isDeligneMumford S) hGF hGX (schemeStack_isDeligneMumford G.X.left)
      i.left (OnBase X).toBase act prF j fst fix a.hom ha
    dsimp only at h
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc] at h ⊢
    exact h.symm
  have hFMD : θΩ.hom ≫ SqA = SqB := by
    have h := fixedModuleDescentIso_hom_comp_squarePullbackMap
      hF hX hGF hGX i.left j prX act prF prF before fix p a
    dsimp only [θΩ, SqA, SqB]
    exact h
  have hSqA : IsIso SqA :=
    @isIso_squarePullbackMap _ _ _ _ hF hX hGF hGX i.left act prF j fix _ _ a.hom
      (Iso.isIso_hom a)
  have hMono : Mono SqA := @IsIso.mono_of_iso _ _ _ _ SqA hSqA
  have hθC_b2 : θC.hom ≫ b2 = b1 := by
    change (b1 ≫ (@asIso _ _ _ _ b2 hb2).inv) ≫ (@asIso _ _ _ _ b2 hb2).hom = b1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hsquare : (dmModulePullback prF hF hGF).map d0 ≫ θΩ.hom =
      θC.hom ≫ (dmModulePullback prF hF hGF).map d0 := by
    apply (@cancel_mono _ _ _ _ _ SqA hMono _ _).mp
    calc
      ((dmModulePullback prF hF hGF).map d0 ≫ θΩ.hom) ≫ SqA
          = (dmModulePullback prF hF hGF).map d0 ≫ (θΩ.hom ≫ SqA) := by
              rw [Category.assoc]
      _ = (dmModulePullback prF hF hGF).map d0 ≫ SqB := by rw [hFMD]
      _ = b1 ≫ d1 := hB
      _ = (θC.hom ≫ b2) ≫ d1 := by rw [← hθC_b2]
      _ = θC.hom ≫ (b2 ≫ d1) := by rw [Category.assoc]
      _ = θC.hom ≫ ((dmModulePullback prF hF hGF).map d0 ≫ SqA) := by rw [← hA]
      _ = (θC.hom ≫ (dmModulePullback prF hF hGF).map d0) ≫ SqA := by
              rw [Category.assoc]
  refine (isEquivariantModuleHom_iff r F hF cl dl d0).mpr ?_
  have hEta : ∀ (Y : StackOver S), (⟨Y.X, Y.toBase⟩ : StackOver S) = Y := fun ⟨_, _⟩ => rfl
  have hPrHeq : ∀ (Y : StackOver S),
      HEq (groupSchemeActionProjectionPseudofunctor G.X ⟨Y.X, Y.toBase⟩)
          (groupSchemeActionProjectionPseudofunctor G.X Y) := fun ⟨_, _⟩ => HEq.rfl
  have hLift :
      ∀ (Y₁ Y₂ : StackOver S) (hY : Y₁ = Y₂)
        (hF₁ : IsDeligneMumford Y₁.X) (hF₂ : IsDeligneMumford Y₂.X)
        (hGF₁ : IsDeligneMumford (groupSchemeActionProduct G.X Y₁).X)
        (hGF₂ : IsDeligneMumford (groupSchemeActionProduct G.X Y₂).X)
        (pr₁ smul : StackInGroupoids.Hom (groupSchemeActionProduct G.X Y₁).X Y₁.X)
        (pr₂ : StackInGroupoids.Hom (groupSchemeActionProduct G.X Y₂).X Y₂.X)
        (hpr : HEq pr₁ pr₂) (hsm : HEq smul pr₂)
        {MC₁ MΩ₁ : DifferentialStackModules Y₁.X}
        {MC₂ MΩ₂ : DifferentialStackModules Y₂.X}
        (d₁ : MC₁ ⟶ MΩ₁) (d₂ : MC₂ ⟶ MΩ₂)
        (hMC : HEq MC₁ MC₂) (hMΩ : HEq MΩ₁ MΩ₂) (hd : HEq d₁ d₂)
        (linC : (dmModulePullback pr₁ hF₁ hGF₁).obj MC₁ ≅
          (dmModulePullback smul hF₁ hGF₁).obj MC₁)
        (linΩ : (dmModulePullback pr₁ hF₁ hGF₁).obj MΩ₁ ≅
          (dmModulePullback smul hF₁ hGF₁).obj MΩ₁)
        (tC : (dmModulePullback pr₂ hF₂ hGF₂).obj MC₂ ≅
          (dmModulePullback pr₂ hF₂ hGF₂).obj MC₂)
        (tΩ : (dmModulePullback pr₂ hF₂ hGF₂).obj MΩ₂ ≅
          (dmModulePullback pr₂ hF₂ hGF₂).obj MΩ₂),
        HEq linC tC → HEq linΩ tΩ →
        (dmModulePullback pr₂ hF₂ hGF₂).map d₂ ≫ tΩ.hom =
          tC.hom ≫ (dmModulePullback pr₂ hF₂ hGF₂).map d₂ →
        (dmModulePullback pr₁ hF₁ hGF₁).map d₁ ≫ linΩ.hom =
          linC.hom ≫ (dmModulePullback smul hF₁ hGF₁).map d₁ := by
    intro Y₁ Y₂ hY
    subst hY
    intro hF₁ hF₂ hGF₁ hGF₂ pr₁ smul pr₂ hpr hsm MC₁ MΩ₁ MC₂ MΩ₂ d₁ d₂ hMC hMΩ hd
      linC linΩ tC tΩ h1 h2 hsq
    cases eq_of_heq hpr
    cases eq_of_heq hsm
    cases eq_of_heq hMC
    cases eq_of_heq hMΩ
    cases eq_of_heq hd
    cases eq_of_heq h1
    cases eq_of_heq h2
    exact hsq
  exact hLift ⟨(OnBase F).X, (OnBase F).toBase⟩ (OnBase F) (hEta (OnBase F))
    hF hF (groupSchemeActionProduct_isDeligneMumford G ⟨(OnBase F).X, (OnBase F).toBase⟩ hF) hGF
    (groupSchemeActionProjectionPseudofunctor G.X ⟨(OnBase F).X, (OnBase F).toBase⟩)
    (trivialDmStackGroupAction G F).smul prF
    (hPrHeq (OnBase F)) (heq_of_eq (trivialDmStackGroupAction_smul_eq_proj G F))
    d0 d0 HEq.rfl HEq.rfl HEq.rfl cl.lin dl.lin θC θΩ hCLin hDLin hsquare

end HodgeAtoms
