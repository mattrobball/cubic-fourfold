module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.augmented_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_unit
public section
open CategoryTheory CategoryTheory.Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
attribute [local instance] _root_.Child1
attribute [local irreducible] instCategoryDerivedCategory
attribute [-instance] HodgeAtoms.Stack.smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
set_option cleanup.letToHave false
set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "pt" => (⟨schemeStack S₀, 𝟙 (schemeStack S₀).toSchPseudofunctor⟩ : StackOver S₀)

open CategoryTheory.Limits DerivedCategory
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)

open TauCeti.SheafOfModules (ringCatSheaf)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Tor" S:max r:max => splitTorusOver S (ULift.{0} (Fin r))
local notation "Res(" F "," hF "," N ")" =>
  EquivariantActionGroupoidDescent _ (Tor _ 1).X hF (trivialDmStackGroupAction (Tor _ 1) F)
    N (groupSchemeActionProduct_isDeligneMumford (Tor _ 1) (OnBase F) hF)
    (smallEtaleHasDerivedCategory _) (groupSchemeActionTriple_isDeligneMumford (Tor _ 1) (OnBase F) hF)
    (smallEtaleHasDerivedCategory _)

open Bicategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- The weight-zero arm over the full domain base. The augmented cycle
and the spectral splitting of the domain use the same moving term. -/
theorem bigJFixed_marked_augmentation
    {Fₐ : FppfSliceStack S₀} {C : StackOver S₀} {c : ℤ} {r₁ r₀ : ℕ}
    (hX : IsSeparatedDMFiniteType (OnBase Fₐ)) [ConnectedSpace (StackPoints (OnBase Fₐ).X)]
    (hB : SmoothAlgebraicStackOfDimension pt 0)
    (hC : SmoothAlgebraicStackOfDimension C c)
    {Y : StackOver S₀} (hY : IsDeligneMumford Y.X)
    (p : StackOver.Hom Y C) (i : StackOver.Hom (OnBase Fₐ) Y)
    (hp : Y.toBase = p.left.vcomp C.toBase)
    (R : RelativePerfectObstructionTheory (X := Y.X) (Y := C.X) p.left hY hC.1)
    (J : RelativeDmCotangentPresentation Y.toBase)
    (U : StackCotangentTransitivityForComposite p.left C.toBase hY hC.1 hB.1 R.presentation (hp ▸ J))
    (A : StableMapAbsoluteObstructionTheory p.left C.toBase Y.toBase hp hY hC.1 hB.1 R J U)
    (hj : J.base = schemeStackSmoothAtlas S₀)
    {M : D[Y.X]} (hm : PerfectAmplitudeComplex Y.X hY M)
    (e : M ≅ A.homotopyFiber.fiber)
    (r : M ⟶ J.cotangentObject hY hB.1)
    (hr : HEq r (e.hom ≫ A.morphism))
    (V₀ : rationalChowGroup (OnBase Fₐ).X (0 + (r₀ : ℤ) - r₁)) :
    let τ : St (OnBase Fₐ).X ⟶ St Y.X := i.left
    let g : StackOver.Hom (OnBase Fₐ) C := Over.homMk (τ.vcomp p.left) (Over.w (i ≫ p))
    let d := (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (τ ≫ p.left : St (OnBase Fₐ).X ⟶ St C.X)).symm
    let z : StackOver.Hom (OnBase Fₐ) pt := Over.homMk (g.left.vcomp C.toBase) ((Category.comp_id _).trans (Over.w g))
    let H := dmStackDerivedPullback τ hY hX.1
    let K₀ := J.cotangentObject hY hB.1
    let N : D[Y.X] := Q.obj R.resolution
    ∀ (η : (τ ≫ p.left : St (OnBase Fₐ).X ⟶ St C.X) ≅ τ ≫ p.left)
      (g₁ : St (OnBase Fₐ).X ⟶ St (schemeStack (Tor S₀ 1).X.left))
      (e₁ : Res(Fₐ,hX.1,(H.obj M))) (e₂ : Res(Fₐ,hX.1,(H.obj N))) (e₃ : Res(Fₐ,hX.1,(H.obj K₀)))
      (u : H.obj K₀ ⟶ H.obj K₀),
      BigJFixedMarkedOutput (N := M) (V := N) (L := U.pullback) (K₀ := K₀) hY hC.1 hB.1 hX.1 C.toBase p.left τ η R.presentation r R.morphism
        (e.hom ≫ A.homotopyFiber.inclusion) U.transitivity
        (A.homotopyFiber.out ≫ (shiftFunctor D[Y.X] (1 : ℤ)).map e.inv) u Fₐ hX.1 τ
        (Pseudofunctor.StrongTrans.id (OnBase Fₐ).X.toSchPseudofunctor) (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) τ) g₁ e₁ e₂ e₃ →
    ∀ (W₂ : SplitTorusWeightSummandsObjData 1 Fₐ hX.1 (H.obj N) e₂)
      (V : D[(OnBase Fₐ).X]) (Θ : H.obj N ≅ complexDual V)
      (a : H.obj N ⟶ H.obj N) (t : V ⟶ V),
    let G := W₂.summand 1
    let P := W₂.split 1
    let π := derivedWeightProjector 1 Fₐ hX.1 (H.obj M) e₁ 1
    let σ := dmMonomialEndo g₁ (1 : TauCeti.SplitTorus.characterGroup (Fin 1))
    (∃ K : (etaleLocallyPerfect (OnBase Fₐ).X.toSchPseudofunctor).FullSubcategory,
      Nonempty (V ≅ (etaleDerivedModuleEquivalence (OnBase Fₐ).X hX.1).functor.obj K.obj.obj)) →
    bigJFixed_spectral_retract (a - derivedUnitAction (Z := (OnBase Fₐ).X) σ _) P →
    a ≫ Θ.hom = Θ.hom ≫ complexDualMap t →
    ∀ (w : (τ ≫ Y.toBase : St (OnBase Fₐ).X ⟶ St (schemeStack S₀)) ≅
      (g.left.vcomp C.toBase) ≫ 𝟙 (schemeStack S₀).toSchPseudofunctor),
      (∀ K : RelativeDmCotangentPresentation (g.left.vcomp C.toBase),
        ∃ (E : RelativePerfectObstructionTheory (X := (OnBase Fₐ).X) (Y := schemeStack S₀) z.left hX.1 hB.1)
          (HE : BehrendFantechiConeWitness hX hB z E r₁ r₀)
          (P : Retract (Q.obj E.resolution) (H.obj M)),
          E.presentation = K ∧
          behrendFantechiVirtualClass hX hB z E HE = V₀ ∧
          P.r ≫ P.i = π ∧
          let φ := H.map r ≫ (RelativeDmCotangentDescent hY hX.1 hB.1 hB.1 Y.toBase
            (g.left.vcomp C.toBase) τ (𝟙 _) w J E.presentation).val
          E.morphism = P.i ≫ φ ∧ P.r ≫ P.i ≫ φ = φ) →
      ∃ S : Retract (complexDual G) V,
        bigJFixed_spectral_retract (t - derivedUnitAction (Z := (OnBase Fₐ).X) σ V) S ∧
      ∃ (F : RelativeDmCotangentPresentation (X := (OnBase Fₐ).X) (S := C.X) g.left)
        (K : RelativeDmCotangentPresentation (g.left.vcomp C.toBase))
        (T : StackCotangentTransitivityForComposite g.left C.toBase hX.1 hC.1 hB.1 F K)
        (Z : D[(OnBase Fₐ).X]) (N : Retract Z (T.pullback⟦(1 : ℤ)⟧))
        (B : D[(OnBase Fₐ).X]) (j : Z ⊞ B ≅ T.pullback⟦(1 : ℤ)⟧)
        (v : B ⟶ F.cotangentObject hX.1 hC.1)
        (R' : RelativePerfectObstructionTheory (X := (OnBase Fₐ).X) (Y := C.X) g.left hX.1 hC.1)
        (k : Q.obj R'.resolution ≅ complexDual (complexDual G) ⊞ B) (s₁ s₀ : ℕ)
        (D : BehrendFantechiConeWitness hX hC g R' s₁ s₀)
        (eq : c + (s₀ : ℤ) - s₁ = 0 + (r₀ : ℤ) - r₁),
        K.base = schemeStackSmoothAtlas S₀ ∧
        biprod.inl ≫ j.hom = N.i ∧ j.inv ≫ biprod.fst = N.r ∧
        v ≫ T.transitivity = biprod.inr ≫ j.hom ∧
        R'.presentation = F ∧
        let α := H.map R.morphism ≫
          (RelativeDmCotangentDescent hY hX.1 hC.1 hC.1 p.left g.left τ (𝟙 _) d R.presentation F).val
        HEq R'.morphism (k.hom ≫ biprod.desc ((complexDualMap S.r ≫ Θ.inv) ≫ α) v) ∧
        rationalChowReindex (X := (OnBase Fₐ).X) eq (behrendFantechiVirtualClass hX hC g R' D) = V₀ ∧
        let f := (τ ≫ p.left : St (OnBase Fₐ).X ⟶ St C.X)
        let t₀ := (λ_ f) ≪≫ η ≪≫ (ρ_ f).symm
        ∃ (F₀ : RelativeDmCotangentPresentation f) (F' : RelativeDmCotangentPresentation (f ≫ C.toBase))
          (T' : StackCotangentTransitivityForComposite f C.toBase hX.1 hC.1 hB.1 F₀ F')
          (_hd : F'.base = schemeStackSmoothAtlas S₀) (y : T'.pullback ≅ T'.pullback),
          let v₀ := (dmDerivedPullbackIdentityIso (OnBase Fₐ).X hX.1).inv.app (F₀.cotangentObject hX.1 hC.1) ≫
            (RelativeDmCotangentDescent hX.1 hX.1 hC.1 hC.1 f f (𝟙 _) (𝟙 _) t₀ F₀ F₀).val
          let x := y.hom⟦(1 : ℤ)⟧' - derivedUnitAction (Z := (OnBase Fₐ).X) σ (T'.pullback⟦(1 : ℤ)⟧)
          let g₀ := relativeDmCotangentChangeBaseMap C.toBase _ T'.chartComparison hX.1 hC.1 hB.1
          𝟙 _ ≫ g₀ = g₀ ≫ v₀ ∧
          v₀ ≫ T'.transitivity = T'.transitivity ≫ y.hom⟦(1 : ℤ)⟧' ∧
          y.hom⟦(1 : ℤ)⟧' ≫ T'.middle = T'.middle ≫ (𝟙 _)⟦(1 : ℤ)⟧' ∧
          ∃ (I : D[(OnBase Fₐ).X]) (P' : Retract I (T'.pullback⟦(1 : ℤ)⟧))
            (k' : I ⊞ B ≅ T'.pullback⟦(1 : ℤ)⟧),
            bigJFixed_spectral_retract ((x ≫ x) ≫ x ≫ x) P' ∧
            biprod.inl ≫ k'.hom = P'.i ∧ k'.inv ≫ biprod.fst = P'.r := by
  intro τ g d z H K₀ N η g₁ e₁ e₂ e₃ u test W₂ V Θ a t G P π σ perf spec ht w fixed
  obtain ⟨F₀,F',T',hbase,y,l,loop,_,all⟩ := bigJFixed_marked_unit hY hC.1 hB.1 Fₐ hX.1
    C.toBase p.left τ η R.presentation r R.morphism _ _ _ u g₁ e₁ e₂ e₃ test
  obtain ⟨I,L,P',tri,ho,hb,hd,spec',ii⟩ := all
    (mkSplitTorusWeightSummandsObjData 1 Fₐ hX.1 _ e₁) W₂
    (mkSplitTorusWeightSummandsObjData 1 Fₐ hX.1 _ e₃) 1
  obtain ⟨S,hS,F,K,T,Z,N',B,j,v,R',k,s₁,s₀,D',eq,hk,hj,hj',hv,hf,hm',vc,app⟩ :=
    bigJFixed_augmented_sections hX hB hC hY p g τ hp R J U A hj hm e r hr d w V₀
      V G Θ P π a t σ perf spec ht ho fixed
  obtain ⟨k',ik,rk⟩ := app _ I _ _ L tri hb hd _ _ P' ii
  exact ⟨S,hS,F,K,T,Z,N',B,j,v,R',k,s₁,s₀,D',eq,hk,hj,hj',hv,hf,hm',vc,
    F₀,F',T',hbase,y,loop.1,loop.2.1,loop.2.2.1,I,P',k',spec',ik,rk⟩

end HodgeAtoms.Stack
