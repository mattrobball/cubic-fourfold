module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_etale_zariski_module_presheaf
public import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.ulift_module_presheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_lifted_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.invertible_two_morphism
import Mathlib.Algebra.Category.ModuleCat.Presheaf.PushforwardZeroMonoidal
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false

local notation "SmallRing" X:arg => structureSheafCommRing (schemeStack X).toSchPseudofunctor
local notation "ε" X:arg => etaleZariskiRingedToposMorphism X

theorem map_eqToIso_hom_heq
    {𝒜 : Type*} [Category 𝒜]
    {C E : Type (u + 1)} [Category.{u + 1} C] [Category.{u + 1} E]
    {J : GrothendieckTopology C} {H : GrothendieckTopology E}
    {F G : 𝒜 ⥤ Sheaf J (Type (u + 1))} (p : F = G)
    (R : Sheaf J (Type (u + 1)) ⥤ Sheaf H (Type (u + 1)))
    (M : 𝒜) (U : Eᵒᵖ)
    (x : (R.obj (F.obj M)).obj.obj U) :
    HEq ((R.map ((eqToIso p).hom.app M)).hom.app U x) x := by
  subst p
  change HEq ((R.map (𝟙 (F.obj M))).hom.app U x) x
  rw [R.map_id]
  rfl

theorem map_eqToIso_inv_heq
    {𝒜 : Type*} [Category 𝒜]
    {C E : Type (u + 1)} [Category.{u + 1} C] [Category.{u + 1} E]
    {J : GrothendieckTopology C} {H : GrothendieckTopology E}
    {F G : 𝒜 ⥤ Sheaf J (Type (u + 1))} (p : F = G)
    (R : Sheaf J (Type (u + 1)) ⥤ Sheaf H (Type (u + 1)))
    (M : 𝒜) (U : Eᵒᵖ)
    (x : (R.obj (G.obj M)).obj.obj U) :
    HEq ((R.map ((eqToIso p).inv.app M)).hom.app U x) x := by
  subst p
  change HEq ((R.map (𝟙 (F.obj M))).hom.app U x) x
  rw [R.map_id]
  rfl

/-- Rewriting the right-hand side of a sectionwise `ExistsUnique` statement along pointwise
equalities preserves unique existence. -/
theorem existsUnique_of_section_eq {α : Type*} {ι : Type*} {κ : ι → Type*}
    {β : ι → Type*} {lhs : α → ∀ i, κ i → β i} {rhs₁ rhs₂ : ∀ i, κ i → β i}
    (h : ∃! e : α, ∀ i x, lhs e i x = rhs₁ i x)
    (heq : ∀ i x, rhs₂ i x = rhs₁ i x) :
    ∃! e : α, ∀ i x, lhs e i x = rhs₂ i x :=
  ⟨h.choose, fun i x => (h.choose_spec.1 i x).trans (heq i x).symm,
    fun e' he' => h.choose_spec.2 e' fun i x => (he' i x).trans (heq i x)⟩

private theorem sectionMapTransport_exists
    {C₁ C₂ C₃ C₄ : Type (u + 1)}
    [Category.{u + 1} C₁] [Category.{u + 1} C₂] [Category.{u + 1} C₃] [Category.{u + 1} C₄]
    {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
    {J₃ : GrothendieckTopology C₃} {J₄ : GrothendieckTopology C₄}
    [J₁.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify J₁ AddCommGrpCat.{u + 1}]
    [J₁.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [J₂.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify J₂ AddCommGrpCat.{u + 1}]
    [J₂.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [J₃.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify J₃ AddCommGrpCat.{u + 1}]
    [J₃.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [J₄.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify J₄ AddCommGrpCat.{u + 1}]
    [J₄.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {R₁ : Sheaf J₁ CommRingCat.{u + 1}} {R₂ : Sheaf J₂ CommRingCat.{u + 1}}
    {R₃ : Sheaf J₃ CommRingCat.{u + 1}} {R₄ : Sheaf J₄ CommRingCat.{u + 1}}
    (rZ : Sheaf.RingedToposMorphism R₁ R₂)
    (εX : Sheaf.RingedToposMorphism R₁ R₃)
    (εY : Sheaf.RingedToposMorphism R₂ R₄)
    (η : Sheaf.RingedToposMorphism R₃ R₄)
    (t : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp rZ εY)
      (Sheaf.RingedToposMorphism.comp εX η))
    {M : SheafOfModules.{u + 1} (ringCatSheaf R₃)}
    {N : SheafOfModules.{u + 1} (ringCatSheaf R₄)}
    (m : M ⟶ (Sheaf.moduleDirectImage η).obj N) :
    ∃ φ : (Sheaf.moduleDirectImage εX).obj M ⟶
        (Sheaf.moduleDirectImage rZ).obj ((Sheaf.moduleDirectImage εY).obj N),
      ∀ (U' : C₁ᵒᵖ) (x₀ : ((Sheaf.moduleDirectImage εX).obj M).val.obj U'),
        φ.val.app U' x₀ =
          (t.toGeometricIso.beta.inv.app ((SheafOfModules.toSheaf (ringCatSheaf R₄) ⋙
            sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj N)).hom.app U'
            ((εX.geometric.R.map ((SheafOfModules.toSheaf (ringCatSheaf R₃) ⋙
              sheafCompose _ (forget AddCommGrpCat.{u + 1})).map m)).hom.app U' x₀) := by
  let φ : (Sheaf.moduleDirectImage εX).obj M ⟶
      (Sheaf.moduleDirectImage rZ).obj ((Sheaf.moduleDirectImage εY).obj N) :=
    (Sheaf.moduleDirectImage εX).map m ≫
      (Sheaf.moduleDirectImageCompIso εX η).hom.app N ≫
      (Sheaf.moduleDirectImageTwoIso t).hom.app N ≫
      (Sheaf.moduleDirectImageCompIso rZ εY).inv.app N
  exact ⟨φ, fun _ _ => rfl⟩

private theorem zariskiLiftedDirectImage_add_smul {X Y : Scheme.{u}} (r : Y ⟶ X)
    (Q : SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} Y).1))
    (U : X.Opensᵒᵖ) :
    let rZ := zariskiLiftedRingedToposMorphism.{u, u + 1} r
    let U' := AsSmall.equiv.functor.op.obj U
    let V' := AsSmall.equiv.functor.op.obj ((Opens.map r.base).op.obj U)
    (∀ x y : ((Sheaf.moduleDirectImage rZ).obj Q).val.obj U',
      @Add.add (((Sheaf.moduleDirectImage rZ).obj Q).val.obj U') inferInstance x y =
        @Add.add (Q.val.obj V') inferInstance x y) ∧
    (∀ (s : X.ringCatSheaf.obj.obj U) (x : ((Sheaf.moduleDirectImage rZ).obj Q).val.obj U'),
      let sX : (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).obj.obj U' := ULift.up.{u + 1} s
      let sY : (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} Y).1).obj.obj V' := ULift.up.{u + 1} (r.c.app U s)
      sX • x = @SMul.smul _ (Q.val.obj V') inferInstance sY x) := by
  intro rZ U' V'
  let eX : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
  let eY : Y.Opens ≌ AsSmall.{u + 1} Y.Opens := AsSmall.equiv
  let JX := Opens.grothendieckTopology X
  let JY := Opens.grothendieckTopology Y
  let J := eX.inverse.inducedTopology JX
  let K := eY.inverse.inducedTopology JY
  let _ : MonoidalCategory (Sheaf J (Type (u + 1))) :=
    CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
  let _ : MonoidalCategory (Sheaf K (Type (u + 1))) :=
    CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
  let _ : @BraidedCategory (Sheaf J (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let _ : @BraidedCategory (Sheaf K (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let _ : PreservesLimitsOfSize.{0, 0} rZ.geometric.R :=
    rZ.geometric.adj.rightAdjoint_preservesLimits
  let _ : PreservesFiniteProducts rZ.geometric.R := inferInstance
  let instR := Functor.Braided.ofChosenFiniteProducts rZ.geometric.R
  have hμ : ∀ (P₁ P₂ : Sheaf K (Type (u + 1)))
      (p : (rZ.geometric.R.obj P₁).obj.obj U') (q : (rZ.geometric.R.obj P₂).obj.obj U'),
      (@Functor.LaxMonoidal.μ _ _ _ _ _ _ rZ.geometric.R
        instR.toLaxBraided.toLaxMonoidal P₁ P₂).hom.app U' (p, q) = (p, q) := by
    intro P₁ P₂ p q
    have h₁ := ConcreteCategory.congr_hom (CC := fun X ↦ X) (NatTrans.congr_app
      (congrArg InducedCategory.Hom.hom
        (@Functor.Monoidal.μ_fst _ _ _ _ _ _ rZ.geometric.R instR.toMonoidal P₁ P₂)) U') (p, q)
    have h₂ := ConcreteCategory.congr_hom (CC := fun X ↦ X) (NatTrans.congr_app
      (congrArg InducedCategory.Hom.hom
        (@Functor.Monoidal.μ_snd _ _ _ _ _ _ rZ.geometric.R instR.toMonoidal P₁ P₂)) U') (p, q)
    exact Prod.ext h₁ h₂
  refine ⟨?_, ?_⟩
  · intro x y
    let XQ := (SheafOfModules.toSheaf (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} Y).1) ⋙
      sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj Q
    let addXQ := (Sheaf.moduleSheafAdditiveObject (zariskiLiftedCommRingSheaf.{u, u + 1} Y).1 Q).add
    exact congrArg (addXQ.hom.app V') (hμ XQ XQ x y)
  · intro s x sX sY
    let aR := (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction rZ.geometric).homEquiv
      (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedCommRingSheaf.{u, u + 1} Y).1
      rZ.structureMap
    have haR : aR.hom.app U' sX = sY := by
      dsimp only [aR, rZ, sX, sY, zariskiLiftedRingedToposMorphism]
      erw [Equiv.apply_symm_apply]
      let G := Opens.map r.base ⋙ eY.functor
      let _ : G.IsContinuous JX K := Functor.isContinuous_comp _ _ JX JY K
      let F := eX.inverse ⋙ G
      let _ : F.IsContinuous J K := Functor.isContinuous_comp _ _ J JX K
      have hδ := Classical.choose_spec (Sheaf.ringedDirectImage_precomposition F rZ.geometric rfl)
        (zariskiLiftedCommRingSheaf.{u, u + 1} Y).1
      have hδ' := ConcreteCategory.congr_hom (CC := fun X ↦ X)
        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hδ) U')
        (ULift.up (r.c.app U s))
      exact hδ'
    let XQ := (SheafOfModules.toSheaf (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} Y).1) ⋙
      sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj Q
    let SY := (sheafCompose _ (forget CommRingCat.{u + 1})).obj
      (zariskiLiftedCommRingSheaf.{u, u + 1} Y).1
    have hsmul : sX • x =
        (Sheaf.moduleSheafScalarAction (zariskiLiftedCommRingSheaf.{u, u + 1} Y).1 Q).hom.app V'
          ((@Functor.LaxMonoidal.μ _ _ _ _ _ _ rZ.geometric.R
            instR.toLaxBraided.toLaxMonoidal SY XQ).hom.app U' (aR.hom.app U' sX, x)) :=
      ModuleCat.restrictScalars.smul_def
        (RingCat.Hom.hom (((sheafCompose _ (forget₂ CommRingCat RingCat.{u + 1})).map aR).hom.app U'))
        sX x
    have hμ' : (@Functor.LaxMonoidal.μ _ _ _ _ _ _ rZ.geometric.R
          instR.toLaxBraided.toLaxMonoidal SY XQ).hom.app U' (aR.hom.app U' sX, x) =
        (sY, x) :=
      (hμ SY XQ (aR.hom.app U' sX) x).trans (Prod.ext haR rfl)
    rw [hsmul, hμ']
    rfl

private theorem zariskiPullbackHom_of_liftedHom {X Y : Scheme.{u}} (r : Y ⟶ X)
    (P : SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1))
    (Q : SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} Y).1))
    (A : X.Modules) (B : Y.Modules)
    (aFun : ∀ (U : X.Opensᵒᵖ), A.val.obj U → P.val.obj (AsSmall.equiv.functor.op.obj U))
    (ha_add : ∀ (U : X.Opensᵒᵖ) (x y : A.val.obj U),
      aFun U (x + y) = aFun U x + aFun U y)
    (ha_smul : ∀ (U : X.Opensᵒᵖ) (s : X.ringCatSheaf.obj.obj U) (x : A.val.obj U),
      let sX : (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).obj.obj
        (AsSmall.equiv.functor.op.obj U) := ULift.up.{u + 1} s
      aFun U (s • x) = sX • aFun U x)
    (ha_nat : ∀ {U₁ U₂ : X.Opensᵒᵖ} (i : U₁ ⟶ U₂) (x : A.val.obj U₁),
      aFun U₂ (A.val.map i x) = P.val.map (AsSmall.equiv.functor.op.map i) (aFun U₁ x))
    (bFun : ∀ (V : Y.Opensᵒᵖ), Q.val.obj (AsSmall.equiv.functor.op.obj V) → ULift.{u + 1} (B.val.obj V))
    (hb_add : ∀ (V : Y.Opensᵒᵖ) (x y : Q.val.obj (AsSmall.equiv.functor.op.obj V)),
      bFun V (x + y) = bFun V x + bFun V y)
    (hb_smul : ∀ (V : Y.Opensᵒᵖ) (s : Y.ringCatSheaf.obj.obj V)
        (x : Q.val.obj (AsSmall.equiv.functor.op.obj V)),
      let sY : (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} Y).1).obj.obj
        (AsSmall.equiv.functor.op.obj V) := ULift.up.{u + 1} s
      bFun V (sY • x) = ULift.up (s • (bFun V x).down))
    (hb_nat : ∀ {V₁ V₂ : Y.Opensᵒᵖ} (j : V₁ ⟶ V₂)
        (x : Q.val.obj (AsSmall.equiv.functor.op.obj V₁)),
      bFun V₂ (Q.val.map (AsSmall.equiv.functor.op.map j) x) =
        ULift.up (B.val.map j (bFun V₁ x).down))
    (φ : P ⟶ (Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} r)).obj Q) :
    ∃! e : (Scheme.Modules.pullback r).obj A ⟶ B,
      ∀ (U : X.Opens) (x : A.val.obj (op U)),
        let V := (Opens.map r.base).obj U
        let U' := op (AsSmall.equiv.functor.obj U)
        ULift.up (((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv _ _ e).app U x) =
          bFun (op V) (φ.val.app U' (aFun (op U) x)) := by
  let f : A ⟶ (Scheme.Modules.pushforward r).obj B :=
    { val :=
        { app := fun U =>
            let V := (Opens.map r.base).op.obj U
            let U' := AsSmall.equiv.functor.op.obj U
            ModuleCat.ofHom (X := A.val.obj U) (Y := ((Scheme.Modules.pushforward r).obj B).val.obj U)
              { toFun := fun x => (bFun V (φ.val.app U' (aFun U x))).down
                map_add' := fun x y => by
                  have hadd := (zariskiLiftedDirectImage_add_smul r Q U).1
                  have h1 := ha_add U x y
                  have h2 : φ.val.app U' (aFun U x + aFun U y) =
                      φ.val.app U' (aFun U x) + φ.val.app U' (aFun U y) :=
                    (φ.val.app U').hom.map_add (aFun U x) (aFun U y)
                  have h3 := hadd (φ.val.app U' (aFun U x)) (φ.val.app U' (aFun U y))
                  have h4 := hb_add V (φ.val.app U' (aFun U x)) (φ.val.app U' (aFun U y))
                  exact congrArg ULift.down ((congrArg (fun z => bFun V (φ.val.app U' z)) h1).trans
                    ((congrArg (bFun V) (h2.trans h3)).trans h4))
                map_smul' := fun s x => by
                  have hsmul := (zariskiLiftedDirectImage_add_smul r Q U).2
                  let sX : (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).obj.obj U' :=
                    ULift.up.{u + 1} s
                  let sY : Y.ringCatSheaf.obj.obj V := r.c.app U s
                  have h1 := ha_smul U s x
                  have h2 := (φ.val.app U').hom.map_smul sX (aFun U x)
                  have h3 := hsmul s (φ.val.app U' (aFun U x))
                  have h4 := hb_smul V sY (φ.val.app U' (aFun U x))
                  exact congrArg ULift.down (by rw [h1, h2]; erw [h3, h4]; rfl) }
          naturality := fun {U₁ U₂} i => by
            apply ModuleCat.hom_ext
            apply LinearMap.ext
            intro x
            let V₁ := (Opens.map r.base).op.obj U₁
            let V₂ := (Opens.map r.base).op.obj U₂
            let U₁' := AsSmall.equiv.functor.op.obj U₁
            let U₂' := AsSmall.equiv.functor.op.obj U₂
            have h1 := ha_nat i x
            have h2 : φ.val.app U₂' (P.val.map (AsSmall.equiv.functor.op.map i) (aFun U₁ x)) =
                Q.val.map (AsSmall.equiv.functor.op.map ((Opens.map r.base).op.map i))
                  (φ.val.app U₁' (aFun U₁ x)) :=
              ConcreteCategory.congr_hom (φ.val.naturality (AsSmall.equiv.functor.op.map i))
                (aFun U₁ x)
            have h3 := hb_nat ((Opens.map r.base).op.map i) (φ.val.app U₁' (aFun U₁ x))
            exact congrArg ULift.down
              ((congrArg (fun z => bFun V₂ (φ.val.app U₂' z)) h1).trans
                ((congrArg (bFun V₂) h2).trans h3)) } }
  let e : (Scheme.Modules.pullback r).obj A ⟶ B :=
    ((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv A B).symm f
  have he : ∀ (U : X.Opens) (x : A.val.obj (op U)),
      let V := (Opens.map r.base).obj U
      let U' := op (AsSmall.equiv.functor.obj U)
      ULift.up (((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv _ _ e).app U x) =
        bFun (op V) (φ.val.app U' (aFun (op U) x)) := by
    intro U x
    have heq : (Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv A B e = f :=
      Equiv.apply_symm_apply _ f
    rw [heq]
    rfl
  refine ⟨e, he, ?_⟩
  intro e' he'
  apply ((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv A B).injective
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply ULift.up.inj
  exact (he' U.unop x).trans (he U.unop x).symm

private theorem etaleZariskiHom_laws {X : Scheme.{u}}
    {M : SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))}
    {A : X.Modules}
    (a : uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj A.val ≅
      schemeEtaleZariskiModulePresheaf X M) :
    let P := (Sheaf.moduleDirectImage (ε X)).obj M
    let aFun : ∀ (U : X.Opensᵒᵖ), A.val.obj U → P.val.obj (AsSmall.equiv.functor.op.obj U) :=
      fun U x => a.hom.app U (ULift.up x)
    (∀ (U : X.Opensᵒᵖ) (x y : A.val.obj U), aFun U (x + y) = aFun U x + aFun U y) ∧
    (∀ (U : X.Opensᵒᵖ) (s : X.ringCatSheaf.obj.obj U) (x : A.val.obj U),
      let sX : (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).obj.obj
        (AsSmall.equiv.functor.op.obj U) := ULift.up.{u + 1} s
      aFun U (s • x) = sX • aFun U x) ∧
    (∀ {U₁ U₂ : X.Opensᵒᵖ} (i : U₁ ⟶ U₂) (x : A.val.obj U₁),
      aFun U₂ (A.val.map i x) = P.val.map (AsSmall.equiv.functor.op.map i) (aFun U₁ x)) :=
  ⟨fun U x y => (a.hom.app U).hom.map_add (ULift.up x) (ULift.up y),
   fun U s x => (a.hom.app U).hom.map_smul s (ULift.up x),
   fun {_ _} i x => ConcreteCategory.congr_hom (a.hom.naturality i) (ULift.up x)⟩

private theorem etaleZariskiInv_laws {Y : Scheme.{u}}
    {N : SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y))}
    {B : Y.Modules}
    (b : uliftModulePresheaf.{u + 1} Y.ringCatSheaf.obj B.val ≅
      schemeEtaleZariskiModulePresheaf Y N) :
    let Q := (Sheaf.moduleDirectImage (ε Y)).obj N
    let bFun : ∀ (V : Y.Opensᵒᵖ),
        Q.val.obj (AsSmall.equiv.functor.op.obj V) → ULift.{u + 1} (B.val.obj V) :=
      fun V x => b.inv.app V x
    (∀ (V : Y.Opensᵒᵖ) (x y : Q.val.obj (AsSmall.equiv.functor.op.obj V)),
      bFun V (x + y) = bFun V x + bFun V y) ∧
    (∀ (V : Y.Opensᵒᵖ) (s : Y.ringCatSheaf.obj.obj V)
        (x : Q.val.obj (AsSmall.equiv.functor.op.obj V)),
      let sY : (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} Y).1).obj.obj
        (AsSmall.equiv.functor.op.obj V) := ULift.up.{u + 1} s
      bFun V (sY • x) = ULift.up (s • (bFun V x).down)) ∧
    (∀ {V₁ V₂ : Y.Opensᵒᵖ} (j : V₁ ⟶ V₂)
        (x : Q.val.obj (AsSmall.equiv.functor.op.obj V₁)),
      bFun V₂ (Q.val.map (AsSmall.equiv.functor.op.map j) x) =
        ULift.up (B.val.map j (bFun V₁ x).down)) :=
  ⟨fun V x y => (b.inv.app V).hom.map_add x y,
   fun V s x => (b.inv.app V).hom.map_smul s x,
   fun {_ _} j x => ConcreteCategory.congr_hom (b.inv.naturality j) x⟩

/-- Given a morphism of small étale module sheaves `m : M ⟶ η_* N` together with a 2-isomorphism
`t : rZ ∘ ε_Y ≅ ε_X ∘ η` and Zariski module identifications `a, b`, there is a unique morphism
`r^* A ⟶ B` whose Zariski adjoint matches the direct-image section transport through `t`. -/
@[blueprint "flat_scheme_degree_zero_comparison.section_map_comparison.etale_zariski_pullback_hom"]
theorem etaleZariskiPullbackHom {X Y : Scheme.{u}} (r : Y ⟶ X)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))
    (N : SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y)))
    (A : X.Modules) (B : Y.Modules)
    (a : uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj A.val ≅
      schemeEtaleZariskiModulePresheaf X M)
    (b : uliftModulePresheaf.{u + 1} Y.ringCatSheaf.obj B.val ≅
      schemeEtaleZariskiModulePresheaf Y N)
    (η : Sheaf.RingedToposMorphism (SmallRing X) (SmallRing Y))
    (t : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} r) (ε Y))
      (Sheaf.RingedToposMorphism.comp (ε X) η))
    (m : M ⟶ (Sheaf.moduleDirectImage η).obj N) :
    ∃! e : (Scheme.Modules.pullback r).obj A ⟶ B,
      ∀ (U : X.Opens) (x : A.val.obj (op U)),
        let V := (Opens.map r.base).obj U
        let opens : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
        let U' := op (opens.functor.obj U)
        let x₀ := a.hom.app (op U) (ULift.up x)
        let TX := SheafOfModules.toSheaf (ringCatSheaf (SmallRing X)) ⋙
          sheafCompose _ (forget AddCommGrpCat.{u + 1})
        let TY := SheafOfModules.toSheaf (ringCatSheaf (SmallRing Y)) ⋙
          sheafCompose _ (forget AddCommGrpCat.{u + 1})
        let commute := t.toGeometricIso.beta
        ULift.up (((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv _ _ e).app U x) =
          b.inv.app (op V)
            ((commute.inv.app (TY.obj N)).hom.app U'
              (((ε X).geometric.R.map (TX.map m)).hom.app U' x₀)) := by
  let rZ := zariskiLiftedRingedToposMorphism.{u, u + 1} r
  obtain ⟨φ, hφ⟩ := sectionMapTransport_exists rZ (ε X) (ε Y) η t m
  obtain ⟨ha_add, ha_smul, ha_nat⟩ := etaleZariskiHom_laws a
  obtain ⟨hb_add, hb_smul, hb_nat⟩ := etaleZariskiInv_laws b
  have hE := zariskiPullbackHom_of_liftedHom r
    ((Sheaf.moduleDirectImage (ε X)).obj M)
    ((Sheaf.moduleDirectImage (ε Y)).obj N)
    A B
    (fun U x => a.hom.app U (ULift.up x)) ha_add ha_smul ha_nat
    (fun V x => b.inv.app V x) hb_add hb_smul hb_nat
    φ
  refine ⟨hE.choose, fun U x => (hE.choose_spec.1 U x).trans
    (congrArg (fun z => b.inv.app (op ((Opens.map r.base).obj U)) z)
      (hφ (op (AsSmall.equiv.functor.obj U)) (a.hom.app (op U) (ULift.up x)))),
    fun e' he' => hE.choose_spec.2 e' fun U x => (he' U x).trans
      (congrArg (fun z => b.inv.app (op ((Opens.map r.base).obj U)) z)
        (hφ (op (AsSmall.equiv.functor.obj U)) (a.hom.app (op U) (ULift.up x)))).symm⟩

end HodgeAtoms.Stack
