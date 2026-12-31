module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.cotangent_descent_atlas_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.api.val
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.dm_cotangent_presentation_iso_naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement.relativeDmCotangentCommonRefinement_identity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_refinement_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.val_congr_left
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.pullback_top_homology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.ringed_topos_cochain_compatibility
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api.dmEtaleDerivedTwoMorphism_eq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_vertical_composition
public import HodgeAtoms.Nodes.def.chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "EtaleRing" X:max =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z
local notation "StMap" p:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map p)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y)
    (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- `dmCotangentPresentationIso` changes presentations by the identity-square isomorphism. -/
@[blueprint "HodgeAtoms.Stack.dmCotangentPresentationIso_identitySquareIso"]
theorem dmCotangentPresentationIso_identitySquareIso
    {X S : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (A B : RelativeDmCotangentPresentation f)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (EtaleRing X)))] :
    (dmCotangentPresentationIso hX hS f A).hom ≫
      (dmCotangentIdentitySquareIso hX hS.isAlgebraicStack f A B).hom =
    (dmCotangentPresentationIso hX hS f B).hom := by
  let u := dmDerivedPullbackIdentityIso X hX
  let cell : 𝟙 X.toSchPseudofunctor ≫ f ≅
      f ≫ 𝟙 S.toSchPseudofunctor :=
    (Bicategory.leftUnitor (a := X.toSchPseudofunctor)
      (b := S.toSchPseudofunctor) f).trans
      (Bicategory.rightUnitor (a := X.toSchPseudofunctor)
        (b := S.toSchPseudofunctor) f).symm
  obtain ⟨C, P, Q, _hPflat, _hPet, hQflat, hQet⟩ :=
    relativeDmCotangentCommonRefinement_identity A B
  let iC := @dmCotangentPresentationIso X S hX hS f C
    (show HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (EtaleRing X))) from inferInstance)
  haveI hQflatI : AlgebraicGeometry.Flat Q.baseMap := hQflat
  let Pmap := P.cotangentMap hX hX hS.isAlgebraicStack hS.isAlgebraicStack
  let Qmap := Q.cotangentMap hX hX hS.isAlgebraicStack hS.isAlgebraicStack
  let cAB := (RelativeDmCotangentDescent hX hX hS.isAlgebraicStack hS.isAlgebraicStack
    f f (𝟙 X.toSchPseudofunctor) (𝟙 S.toSchPseudofunctor) cell A B).val
  let r := u.inv.app (B.cotangentObject hX hS.isAlgebraicStack) ≫ Qmap
  have hQiso : IsIso Qmap :=
    relativeDmCotangentRefinement_isIso Q hQet hX hS.isAlgebraicStack
  have href := relativeDmCotangentDescent_refinement (hX := hX)
    (hX' := hX) (hS := hS.isAlgebraicStack) (hS' := hS.isAlgebraicStack)
    (g := 𝟙 X.toSchPseudofunctor)
    (h := 𝟙 S.toSchPseudofunctor) (e := cell)
    (A := A) (A' := B) C P Q
  have hP := dmCotangentPresentationIso_idRefinement (hX := hX) (hS := hS)
    (f := f) (A := A) (B := C) P
  have hQ := dmCotangentPresentationIso_idRefinement (hX := hX) (hS := hS)
    (f := f) (A := B) (B := C) Q
  have hPtr : (dmCotangentPresentationIso hX hS f A).hom ≫
      u.inv.app (A.cotangentObject hX hS.isAlgebraicStack) ≫ Pmap = iC.hom := by
    simpa only [Pmap, Category.assoc] using hP
  have hQtr : (dmCotangentPresentationIso hX hS f B).hom ≫
      u.inv.app (B.cotangentObject hX hS.isAlgebraicStack) ≫ Qmap = iC.hom := by
    simpa only [Qmap, Category.assoc] using hQ
  have href' : cAB ≫ r = Pmap := by
    simpa only [cAB, r, Qmap, Category.assoc] using href
  have hcancel : (dmCotangentPresentationIso hX hS f A).hom ≫
      (u.inv.app (A.cotangentObject hX hS.isAlgebraicStack) ≫ cAB) =
      (dmCotangentPresentationIso hX hS f B).hom := by
    haveI : IsIso Qmap := hQiso
    haveI : IsIso (u.inv.app (B.cotangentObject hX hS.isAlgebraicStack)) := inferInstance
    have hleft : ((dmCotangentPresentationIso hX hS f A).hom ≫
        (u.inv.app (A.cotangentObject hX hS.isAlgebraicStack) ≫ cAB)) ≫ r = iC.hom := by
      calc
        ((dmCotangentPresentationIso hX hS f A).hom ≫
            (u.inv.app (A.cotangentObject hX hS.isAlgebraicStack) ≫ cAB)) ≫ r
            = (dmCotangentPresentationIso hX hS f A).hom ≫
                (u.inv.app (A.cotangentObject hX hS.isAlgebraicStack) ≫
                  (cAB ≫ r)) := by simp only [Category.assoc]
        _ = (dmCotangentPresentationIso hX hS f A).hom ≫
              (u.inv.app (A.cotangentObject hX hS.isAlgebraicStack) ≫ Pmap) := by
              rw [href']
        _ = iC.hom := by
              simpa only [Category.assoc] using hPtr
    have hright : (dmCotangentPresentationIso hX hS f B).hom ≫ r = iC.hom := by
      simpa only [r, Qmap, Category.assoc] using hQtr
    exact (cancel_mono r).mp (hleft.trans hright.symm)
  exact hcancel

/-- Changing the lift in a square with an invertible 2-cell changes the descended cotangent
comparison by precomposition with the derived-pullback comparison of the 2-cell. -/
@[blueprint "HodgeAtoms.Stack.relativeDmCotangentDescent_val_change_lift"]
theorem relativeDmCotangentDescent_val_change_lift
    {Y B : Scheme.{u}}
    (hY : IsDeligneMumford (schemeStack Y)) (hB : IsDeligneMumford (schemeStack B))
    (pStack : St (schemeStack Y) ⟶ St (schemeStack B))
    {X S : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (f : St X ⟶ St S) (h : St S ⟶ St (schemeStack B))
    (F F₁ : St X ⟶ St (schemeStack Y))
    (e : F ≫ pStack ≅ f ≫ h) (e₁ : F₁ ≫ pStack ≅ f ≫ h)
    (θ : Cell(X, schemeStack Y; F, F₁))
    (A : RelativeDmCotangentPresentation pStack)
    (C : RelativeDmCotangentPresentation f)
    [locY : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing (schemeStack Y))))]
    [locX : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing X)))] :
    (dmEtaleDerivedTwoMorphism hY hX θ).hom.app
        (A.cotangentObject hY hB.isAlgebraicStack) ≫
      (RelativeDmCotangentDescent hY hX hB.isAlgebraicStack hS
        pStack f F₁ h e₁ A C).val =
    (RelativeDmCotangentDescent hY hX hB.isAlgebraicStack hS
      pStack f F h e A C).val := by
  have hsub : ∀ {a₁ a₂ : X.toSchPseudofunctor ⟶
      (schemeStack B).toSchPseudofunctor}, Subsingleton (a₁ ⟶ a₂) := by
    intro a₁ a₂
    refine ⟨fun m n => ?_⟩
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro b
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    obtain ⟨b⟩ := b
    exact (instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
      (T := b.unop) (F := yoneda.obj B)
      (M := (a₁.app (.mk b)).toFunctor.obj x)
      (N := (a₂.app (.mk b)).toFunctor.obj x)).elim _ _
  have hcompat : Bicategory.whiskerRightIso θ pStack ≪≫ e₁ = e := by
    apply Iso.ext
    exact hsub.elim _ _
  exact relativeDmCotangentDescent_val_congr_left
    (hX := hY) (hX' := hX) (hS := hB.isAlgebraicStack) (hS' := hS)
    (f := pStack) (f' := f) (g := F) (h := h) (e := e)
    (A := A) (A' := C) (g' := F₁) (e' := e₁) (α := θ) hcompat

/-- Naturality of the single-complex pullback comparison under an invertible 2-cell of lifts. -/
@[blueprint "HodgeAtoms.Stack.smoothTargetRelativeDifferential_pullback_naturality"]
theorem smoothTargetRelativeDifferential_pullback_naturality
    {Y B : Scheme.{u}} (p : Y ⟶ B) [Smooth p]
    (hY : IsDeligneMumford (schemeStack Y)) (hB : IsDeligneMumford (schemeStack B))
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (F F₁ : St X ⟶ St (schemeStack Y))
    (θ : Cell(X, schemeStack Y; F, F₁))
    [locY : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing (schemeStack Y))))]
    [locX : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing X)))] :
    let pStack : St (schemeStack Y) ⟶ St (schemeStack B) := StMap p
    let Ω := (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism pStack hB hY).structureMap).1
    let β0 := ringedToposSinglePullbackComparison
      (inducedEtaleRingedToposMorphism F hY hX) 0 Ω
    let β1 := ringedToposSinglePullbackComparison
      (inducedEtaleRingedToposMorphism F₁ hY hX) 0 Ω
    let alpha := (DerivedCategory.singleFunctor
      (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing X))) 0).mapIso
      ((CategoryTheory.Sheaf.modulePullbackTwoIso
        (etaleRingedToposTwoCellIso hY hX θ)).app Ω)
    β0 ≫ alpha.hom =
      (dmEtaleDerivedTwoMorphism hY hX θ).hom.app
        ((DerivedCategory.singleFunctor _ 0).obj Ω) ≫ β1 := by
  intro pStack Ω β0 β1 alpha
  let φ0 := inducedEtaleRingedToposMorphism F hY hX
  let φ1 := inducedEtaleRingedToposMorphism F₁ hY hX
  let rIso := etaleRingedToposTwoCellIso hY hX θ
  let R0 := EtaleRing (schemeStack Y)
  let R1 := EtaleRing X
  let F0 := Sheaf.modulePullback R0 R1 φ0
  let F1 := Sheaf.modulePullback R0 R1 φ1
  let hAdd0 := Classical.choose
    (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso R0 R1 φ0)
  let h0 := Classical.choose_spec
    (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso R0 R1 φ0)
  let hAdd1 := Classical.choose
    (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso R0 R1 φ1)
  let h1 := Classical.choose_spec
    (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso R0 R1 φ1)
  letI : F0.Additive := hAdd0
  letI : F1.Additive := hAdd1
  letI : Functor.HasLeftDerivedFunctor
      ((Sheaf.modulePullback R0 R1 φ0).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso (SheafOfModules.{u + 1} (ringCatSheaf R0))
        (ComplexShape.up ℤ)) := h0.2
  letI : Functor.HasLeftDerivedFunctor
      ((Sheaf.modulePullback R0 R1 φ1).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso (SheafOfModules.{u + 1} (ringCatSheaf R0))
        (ComplexShape.up ℤ)) := h1.2
  have h := derivedSingleCochainComparison_iso
    F0 F1
    (Sheaf.ringedToposTotalLeftPullback R0 R1 φ0)
    (Sheaf.ringedToposTotalLeftPullback R0 R1 φ1)
    (CategoryTheory.Sheaf.ringedToposPullbackCochainComparison R0 R1 φ0)
    (CategoryTheory.Sheaf.ringedToposPullbackCochainComparison R0 R1 φ1)
    (dmEtaleDerivedTwoMorphism hY hX θ).hom
    (CategoryTheory.Sheaf.modulePullbackTwoIso.{u + 1}
      (R := R0) (S := R1) (f := φ0) (f' := φ1) rIso)
    (by
      intro K
      rw [dmEtaleDerivedTwoMorphism_eq hY hX θ]
      exact CategoryTheory.Sheaf.ringedToposCochainComparison_twoIso rIso K) 0 Ω
  exact h.symm

/-- Associativity algebra for the comparison of smooth-target differentials. -/
@[blueprint "HodgeAtoms.Stack.smoothTargetRelativeDifferential_change_algebra"]
theorem smoothTargetRelativeDifferential_change_algebra
    {C0 C1 : Type*} [Category C0] [Category C1] (J : C0 ⥤ C1)
    {S0 A1o A2o : C0} {D1 D2 T1 T2 B1 E2 : C1}
    (κ1 : S0 ⟶ A1o) (κ2 : S0 ⟶ A2o) (m : A1o ⟶ A2o)
    (β0 : J.obj S0 ⟶ D1) (β1 : B1 ⟶ D2)
    (d : D1 ⟶ T1) (d' : D2 ⟶ T2) (l : T1 ⟶ T2) (alpha : D1 ⟶ D2)
    (f : J.obj S0 ⟶ B1)
    (c1 : J.obj A1o ⟶ T1) (c2 : J.obj A2o ⟶ T2)
    (c2' : E2 ⟶ T2) (j1 : B1 ⟶ E2) (g : J.obj A2o ⟶ E2)
    (hβ : β0 ≫ alpha = f ≫ β1)
    (hval1 : β1 ≫ d' = j1 ≫ c2')
    (hnat : f ≫ j1 = J.map κ2 ≫ g)
    (hchange : g ≫ c2' = c2)
    (hval0 : β0 ≫ d = J.map κ1 ≫ c1)
    (hfile1 : c1 ≫ l = J.map m ≫ c2)
    (hκ : κ2 = κ1 ≫ m) :
    β0 ≫ (alpha ≫ d') = β0 ≫ (d ≫ l) := by
  have hLHS : β0 ≫ (alpha ≫ d') = J.map κ2 ≫ c2 := by
    have hnat' : f ≫ j1 = J.map κ2 ≫ g := hnat
    let t1 : β0 ≫ (alpha ≫ d') = (β0 ≫ alpha) ≫ d' :=
      (Category.assoc β0 alpha d').symm
    let t2 : (β0 ≫ alpha) ≫ d' = (f ≫ β1) ≫ d' :=
      congrArg (fun z => z ≫ d') hβ
    let t3 : (f ≫ β1) ≫ d' = f ≫ (β1 ≫ d') :=
      Category.assoc f β1 d'
    let t4 : f ≫ (β1 ≫ d') = f ≫ (j1 ≫ c2') :=
      congrArg (fun z => f ≫ z) hval1
    let t5 : f ≫ (j1 ≫ c2') = (f ≫ j1) ≫ c2' :=
      (Category.assoc f j1 c2').symm
    let t6 : (f ≫ j1) ≫ c2' = (J.map κ2 ≫ g) ≫ c2' :=
      congrArg (fun z => z ≫ c2') hnat'
    let t7 : (J.map κ2 ≫ g) ≫ c2' = J.map κ2 ≫ c2 :=
      (Category.assoc (J.map κ2) g c2').trans
        (congrArg (fun z => J.map κ2 ≫ z) hchange)
    exact t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (t6.trans t7)))))
  have hRHS : β0 ≫ (d ≫ l) = J.map κ2 ≫ c2 := by
    let s1 : β0 ≫ (d ≫ l) = (β0 ≫ d) ≫ l :=
      (Category.assoc β0 d l).symm
    let s2 : (β0 ≫ d) ≫ l = (J.map κ1 ≫ c1) ≫ l :=
      congrArg (fun z => z ≫ l) hval0
    let s3 : (J.map κ1 ≫ c1) ≫ l = J.map κ1 ≫ (c1 ≫ l) :=
      Category.assoc (J.map κ1) c1 l
    let s4 : J.map κ1 ≫ (c1 ≫ l) = J.map κ1 ≫ (J.map m ≫ c2) :=
      congrArg (fun z => J.map κ1 ≫ z) hfile1
    let s5 : J.map κ1 ≫ (J.map m ≫ c2) = (J.map κ1 ≫ J.map m) ≫ c2 :=
      (Category.assoc (J.map κ1) (J.map m) c2).symm
    let s6 : (J.map κ1 ≫ J.map m) ≫ c2 = J.map (κ1 ≫ m) ≫ c2 :=
      congrArg (fun z => z ≫ c2) (Functor.map_comp J κ1 m).symm
    let s7 : J.map (κ1 ≫ m) ≫ c2 = J.map κ2 ≫ c2 :=
      congrArg (fun z : S0 ⟶ A2o => J.map z ≫ c2) hκ.symm
    exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans s7)))))
  exact hLHS.trans hRHS.symm

/-- Changing the lift and both of the two presentation atlases in the smooth-target
relative differential multiplies it by the pullback isomorphism of the cotangent sheaf
given by the invertible 2-cell between the two lifts. -/
@[blueprint "HodgeAtoms.Stack.smoothTargetRelativeDifferential_change"]
theorem smoothTargetRelativeDifferential_change
    {Y B : Scheme.{u}} (p : Y ⟶ B) [hSmooth : Smooth p]
    (hY : IsDeligneMumford (schemeStack Y)) (hB : IsDeligneMumford (schemeStack B))
    (aS bS : SmoothAtlas (schemeStack B).toSchPseudofunctor)
    {X S : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (f : St X ⟶ St S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a' b' : SmoothAtlas S.toSchPseudofunctor)
    (h : St S ⟶ St (schemeStack B))
    (F F₁ : St X ⟶ St (schemeStack Y))
    (e : F ≫ StMap p ≅ f ≫ h) (e₁ : F₁ ≫ StMap p ≅ f ≫ h)
    (θ : Cell(X, schemeStack Y; F, F₁))
    [locY : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing (schemeStack Y))))]
    [locX : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing X)))] :
    let pStack : St (schemeStack Y) ⟶ St (schemeStack B) := StMap p
    let Ω := (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism pStack hB hY).structureMap).1
    let d := (@smoothTargetRelativeDifferential Y B p hSmooth hY hB aS X S
      hX hS f hf a' h F e locY locX).val
    let d' := (@smoothTargetRelativeDifferential Y B p hSmooth hY hB bS X S
      hX hS f hf b' h F₁ e₁ locY locX).val
    let l := (dmCotangentIdentitySquareIso hX hS f
      (RelativeDmCotangentPresentation.ofSmoothAtlas (f := f) hX hS a')
      (RelativeDmCotangentPresentation.ofSmoothAtlas (f := f) hX hS b')).hom
    let alpha := (DerivedCategory.singleFunctor
      (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing X))) 0).mapIso
      ((CategoryTheory.Sheaf.modulePullbackTwoIso
        (etaleRingedToposTwoCellIso hY hX θ)).app Ω)
    alpha.hom ≫ d' = d ≫ l := by
  intro pStack Ω d d' l alpha
  let A1 := RelativeDmCotangentPresentation.ofSmoothAtlas (f := pStack)
    hY hB.isAlgebraicStack aS
  let A2 := RelativeDmCotangentPresentation.ofSmoothAtlas (f := pStack)
    hY hB.isAlgebraicStack bS
  let C1 := RelativeDmCotangentPresentation.ofSmoothAtlas (f := f) hX hS a'
  let C2 := RelativeDmCotangentPresentation.ofSmoothAtlas (f := f) hX hS b'
  let φP := inducedEtaleRingedToposMorphism pStack hB hY
  let φ0 := inducedEtaleRingedToposMorphism F hY hX
  let φ1 := inducedEtaleRingedToposMorphism F₁ hY hX
  let β0 := ringedToposSinglePullbackComparison φ0 0 Ω
  let β1 := ringedToposSinglePullbackComparison φ1 0 Ω
  have hβ0 : IsIso β0 := ((smoothEtaleCotangentComparison p hY hB).2.2 hX F).1
  have hβ1 : IsIso β1 := ((smoothEtaleCotangentComparison p hY hB).2.2 hX F₁).1
  let α0 := DerivedCategory.Q.map
    (cotangentDegreeZeroAugmentation_existsUnique φP.structureMap).choose
  have hα0 : IsIso α0 := (smoothEtaleCotangentComparison p hY hB).1
  let i1 := @dmCotangentPresentationIso (schemeStack Y) (schemeStack B)
    hY hB pStack A1 locY
  let i2 := @dmCotangentPresentationIso (schemeStack Y) (schemeStack B)
    hY hB pStack A2 locY
  let J := dmStackDerivedPullback F hY hX
  let c1 := (RelativeDmCotangentDescent hY hX hB.isAlgebraicStack hS
    pStack f F h e A1 C1).val
  let c2 := (RelativeDmCotangentDescent hY hX hB.isAlgebraicStack hS
    pStack f F h e A2 C2).val
  let c2' := (RelativeDmCotangentDescent hY hX hB.isAlgebraicStack hS
    pStack f F₁ h e₁ A2 C2).val
  let κ1 := inv α0 ≫ i1.hom
  let κ2 := inv α0 ≫ i2.hom
  let m := (dmCotangentIdentitySquareIso hY hB.isAlgebraicStack pStack A1 A2).hom
  have hval0 : β0 ≫ d = J.map κ1 ≫ c1 := by
    simpa only [pStack, Ω, d, β0, α0, i1, A1, C1, φ0, φP, J, c1, κ1] using
      (@smoothTargetRelativeDifferential_value Y B p hSmooth hY hB aS X S
        hX hS f hf a' h F e locY locX)
  have hval1 : β1 ≫ d' = (dmStackDerivedPullback F₁ hY hX).map κ2 ≫ c2' := by
    simpa only [pStack, Ω, d', β1, α0, i2, A2, C2, φ1, φP, c2', κ2] using
      (@smoothTargetRelativeDifferential_value Y B p hSmooth hY hB bS X S
        hX hS f hf b' h F₁ e₁ locY locX)
  have hβnat : β0 ≫ alpha.hom =
      (dmEtaleDerivedTwoMorphism hY hX θ).hom.app
        ((DerivedCategory.singleFunctor _ 0).obj Ω) ≫ β1 := by
    simpa only [pStack, Ω, β0, β1, alpha, φ0, φ1] using
      smoothTargetRelativeDifferential_pullback_naturality p hY hB hX F F₁ θ
  have hchange : (dmEtaleDerivedTwoMorphism hY hX θ).hom.app
        (A2.cotangentObject hY hB.isAlgebraicStack) ≫ c2' = c2 :=
    relativeDmCotangentDescent_val_change_lift hY hB pStack hX hS
      (f := f) (h := h) (F := F) (F₁ := F₁) (e := e) (e₁ := e₁) (θ := θ)
      (A := A2) (C := C2)
  have hfile1 : c1 ≫ l = J.map m ≫ c2 :=
    relativeDmCotangentDescent_atlas_change
      (hX := hY) (hX' := hX) (hS := hB.isAlgebraicStack) (hS' := hS)
      (g := F) (h := h) (e := e) (A := A1) (B := A2) (A' := C1) (B' := C2)
  have hisoChange : i1.hom ≫ m = i2.hom :=
    dmCotangentPresentationIso_identitySquareIso hY hB (f := pStack) A1 A2
  have hκ : κ2 = κ1 ≫ m := by
    calc
      κ2 = inv α0 ≫ i2.hom := rfl
      _ = inv α0 ≫ (i1.hom ≫ m) := by rw [← hisoChange]; rfl
      _ = (inv α0 ≫ i1.hom) ≫ m := (Category.assoc (inv α0) i1.hom m).symm
      _ = κ1 ≫ m := rfl
  have hnat : (dmEtaleDerivedTwoMorphism hY hX θ).hom.app
        ((DerivedCategory.singleFunctor _ 0).obj Ω) ≫
      (dmStackDerivedPullback F₁ hY hX).map κ2 =
      (dmStackDerivedPullback F hY hX).map κ2 ≫
        (dmEtaleDerivedTwoMorphism hY hX θ).hom.app
          (A2.cotangentObject hY hB.isAlgebraicStack) :=
    ((dmEtaleDerivedTwoMorphism hY hX θ).hom.naturality κ2).symm
  apply (cancel_epi β0).mp
  exact smoothTargetRelativeDifferential_change_algebra
    (J := J)
    (S0 := (DerivedCategory.singleFunctor (SheafOfModules.{u + 1}
      (ringCatSheaf (EtaleRing (schemeStack Y)))) 0).obj Ω)
    (A1o := A1.cotangentObject hY hB.isAlgebraicStack)
    (A2o := A2.cotangentObject hY hB.isAlgebraicStack)
    (D1 := (DerivedCategory.singleFunctor (SheafOfModules.{u + 1}
      (ringCatSheaf (EtaleRing X))) 0).obj
        ((Sheaf.modulePullback (EtaleRing (schemeStack Y)) (EtaleRing X) φ0).obj Ω))
    (D2 := (DerivedCategory.singleFunctor (SheafOfModules.{u + 1}
      (ringCatSheaf (EtaleRing X))) 0).obj
        ((Sheaf.modulePullback (EtaleRing (schemeStack Y)) (EtaleRing X) φ1).obj Ω))
    (T1 := C1.cotangentObject hX hS)
    (T2 := C2.cotangentObject hX hS)
    (B1 := (dmStackDerivedPullback F₁ hY hX).obj
      ((DerivedCategory.singleFunctor (SheafOfModules.{u + 1}
        (ringCatSheaf (EtaleRing (schemeStack Y)))) 0).obj Ω))
    (E2 := (dmStackDerivedPullback F₁ hY hX).obj
      (A2.cotangentObject hY hB.isAlgebraicStack))
    κ1 κ2 m β0 β1 d d' l alpha.hom
    ((dmEtaleDerivedTwoMorphism hY hX θ).hom.app
      ((DerivedCategory.singleFunctor (SheafOfModules.{u + 1}
        (ringCatSheaf (EtaleRing (schemeStack Y)))) 0).obj Ω))
    c1 c2 c2'
    ((dmStackDerivedPullback F₁ hY hX).map κ2)
    ((dmEtaleDerivedTwoMorphism hY hX θ).hom.app
      (A2.cotangentObject hY hB.isAlgebraicStack))
    hβnat hval1 hnat hchange hval0 hfile1 hκ

end HodgeAtoms.Stack
