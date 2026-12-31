module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.relative_orbit.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_ambient_value
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.descent_change_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.section_marking
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.uniform_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.uniform_output.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.sections_perfect
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_augmentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.unit_projector
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_projector
public section

set_option autoImplicit false
set_option cleanup.letToHave false

open CategoryTheory CategoryTheory.Sheaf
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "adj(" f "," hS "," hX ")" =>
  DerivedPullbackDirectImageAdjunctionData.derivedAdj (derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism f hS hX))

local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)

attribute [-instance] HodgeAtoms.Stack.smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
attribute [local irreducible] groupSchemeActionProjectionPseudofunctor instCategoryDerivedCategory
attribute [local irreducible] RelativeDmCotangentPresentation.cotangentObject
attribute [local irreducible] RelativeDmCotangentPresentation.ofSmoothAtlas inducedEtaleRingedToposMorphism
local notation "pr[" G "," X "]" => groupSchemeActionProjectionPseudofunctor G X
local notation "eqc" => @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
local notation "Base(" S ")" => (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S)

open CategoryTheory.Bicategory
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "F(" f "," V ")" => ((f).app V).toFunctor
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "snd(" p "," q ")" => TauCeti.Stack.twoFiberProduct.snd.{1, 0} p q
local notation "Us(" p "," q ")" => twoFibreProductStack p q
open CategoryTheory.Limits
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))

open Opposite MarkedCurveSections
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "base" => Spec (CommRingCat.of ℂ)

local notation "YS(" Y ")" =>
  (⟨schemeStack (SmoothProjectiveComplexVariety.scheme Y),schemeStackMap (SmoothProjectiveComplexVariety.structureMap Y)⟩ : StackOver base)


local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Tor" S:max r:max => splitTorusOver S (ULift.{0} (Fin r))
local notation "Res(" F "," hF "," N ")" =>
  EquivariantActionGroupoidDescent _ (Tor _ 1).X hF (trivialDmStackGroupAction (Tor _ 1) F)
    N (groupSchemeActionProduct_isDeligneMumford (Tor _ 1) (OnBase F) hF)
    (smallEtaleHasDerivedCategory _) (groupSchemeActionTriple_isDeligneMumford (Tor _ 1) (OnBase F) hF)
    (smallEtaleHasDerivedCategory _)


open DerivedCategory
local notation "S₀" => base
local notation "C₀(" P ")" => (⟨(P).B,(P).theory.b⟩ : StackOver base)
variable {Y : SmoothProjectiveComplexVariety} {k : ℕ} {Δ : H₂(Y)}
    (P : PrestableTheory Y k Δ) (μ : P.CurveModel)
    {Fₐ : FppfSliceStack base} (hQ : IsSeparatedDMFiniteType (OnBase Fₐ)) [ConnectedSpace (StackPoints (OnBase Fₐ).X)] (x : StackOver.Hom (OnBase Fₐ) M(Y,k,Δ))
    (A₀ : RelativeDmCotangentPresentation (schemeStackMap Y.structureMap))
    {K : D[schemeStack Y.scheme]}
    (φ₀ : K ≅ A₀.cotangentObject (SDM Y.scheme) (SDM base).isAlgebraicStack)
    {G : Over base} (pt : Over.mk (𝟙 base) ⟶ G)
      (hT : IsDeligneMumford (groupSchemeActionProduct G YS(Y)).X)
      (act : StackInGroupoids.Hom (groupSchemeActionProduct G YS(Y)).X (schemeStack Y.scheme))
      (α : (dmStackDerivedPullback act (SDM Y.scheme) hT).obj (complexDual K) ⟶
        (dmStackDerivedPullback pr[G,YS(Y)] (SDM Y.scheme) hT).obj (complexDual K))
    (η : Cell((OnBase Fₐ).X,P.B;x.left.vcomp P.p,x.left.vcomp P.p))

    (hK : IsBundleComplex K) {c : ℤ} {r₁ r₀ : ℕ}
    (hB : SmoothAlgebraicStackOfDimension Base(base) 0)
    (hC : SmoothAlgebraicStackOfDimension C₀(P) c)
    (hp : M(Y,k,Δ).toBase = P.p.vcomp P.theory.b)
    (J : RelativeDmCotangentPresentation M(Y,k,Δ).toBase)
    (U : StackCotangentTransitivityForComposite P.p P.theory.b P.theory.hM hC.1 hB.1 P.theory.pot.presentation (hp ▸ J))
    (A : StableMapAbsoluteObstructionTheory P.p P.theory.b M(Y,k,Δ).toBase hp P.theory.hM hC.1 hB.1 P.theory.pot J U)
    (hj : J.base = schemeStackSmoothAtlas S₀)
    {M : D[M(Y,k,Δ).X]} (hm : PerfectAmplitudeComplex M(Y,k,Δ).X P.theory.hM M)
    (e : M ≅ A.homotopyFiber.fiber)
    (r : M ⟶ J.cotangentObject P.theory.hM hB.1)
    (hr : HEq r (e.hom ≫ A.morphism))
    (V₀ : rationalChowGroup (OnBase Fₐ).X (0 + (r₀ : ℤ) - r₁))

    (Θ : DerivedCategory.Q.obj P.theory.pot.resolution ≅
      complexDual ((R*(fst(P.p,P.q),P.theory.hM,P.theory.hU)).obj
        ((dmStackDerivedPullback P.theory.F (SDM Y.scheme) P.theory.hU).obj (complexDual K))))

include hK hj hm hr
/-- The full prestable theory of a fixed arm uses the same relative
pairing on the model as its spectral section projector. -/
theorem bigJFixed_uniform_augmentation :
    let p : StackOver.Hom M(Y,k,Δ) C₀(P) := Over.homMk P.p hp.symm
    let τ : St (OnBase Fₐ).X ⟶ St M(Y,k,Δ).X := x.left
    let g : StackOver.Hom (OnBase Fₐ) C₀(P) := Over.homMk (τ.vcomp p.left) (Over.w (x ≫ p))
    let d := (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (τ ≫ p.left : St (OnBase Fₐ).X ⟶ St P.B)).symm
    let z : StackOver.Hom (OnBase Fₐ) Base(base) := Over.homMk (g.left.vcomp P.theory.b) ((Category.comp_id _).trans (Over.w g))
    let H := dmStackDerivedPullback τ P.theory.hM hQ.1
    let K₀ := J.cotangentObject P.theory.hM hB.1
    let E : D[M(Y,k,Δ).X] := Q.obj P.theory.pot.resolution
    ∀ (g₁ : St (OnBase Fₐ).X ⟶ St (schemeStack (Tor S₀ 1).X.left))
      (e₁ : Res(Fₐ,hQ.1,(H.obj M))) (e₂ : Res(Fₐ,hQ.1,(H.obj E))) (e₃ : Res(Fₐ,hQ.1,(H.obj K₀))),
      bigJFixed_uniform_output P μ hQ x A₀ φ₀ pt hT act α η r
        (e.hom ≫ A.homotopyFiber.inclusion) U.transitivity
        (A.homotopyFiber.out ≫ (shiftFunctor D[M(Y,k,Δ).X] (1 : ℤ)).map e.inv) Fₐ hQ.1 τ
        (Pseudofunctor.StrongTrans.id (OnBase Fₐ).X.toSchPseudofunctor)
        (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) τ) g₁ e₁ e₂ e₃ Θ →
    let π := derivedWeightProjector 1 Fₐ hQ.1 (H.obj M) e₁ 1
    let σ := dmMonomialEndo g₁ (1 : TauCeti.SplitTorus.characterGroup (Fin 1))
    ∀ (w : (τ ≫ M(Y,k,Δ).toBase : St (OnBase Fₐ).X ⟶ St (schemeStack S₀)) ≅
      (g.left.vcomp P.theory.b) ≫ 𝟙 (schemeStack S₀).toSchPseudofunctor),
      (∀ K : RelativeDmCotangentPresentation (g.left.vcomp P.theory.b),
        ∃ (E : RelativePerfectObstructionTheory (X := (OnBase Fₐ).X) (Y := schemeStack S₀) z.left hQ.1 hB.1)
          (HE : BehrendFantechiConeWitness hQ hB z E r₁ r₀)
          (P₀ : Retract (Q.obj E.resolution) (H.obj M)),
          E.presentation = K ∧
          behrendFantechiVirtualClass hQ hB z E HE = V₀ ∧
          P₀.r ≫ P₀.i = π ∧
          let φ := H.map r ≫ (RelativeDmCotangentDescent P.theory.hM hQ.1 hB.1 hB.1 M(Y,k,Δ).toBase
            (g.left.vcomp P.theory.b) τ (𝟙 _) w J E.presentation).val
          E.morphism = P₀.i ≫ φ ∧ P₀.r ≫ P₀.i ≫ φ = φ) →

    let π₀ : St Us(P.p,P.q) ⟶ St M(Y,k,Δ).X := fst(P.p,P.q)
    let N := (R*(π₀,P.theory.hM,P.theory.hU)).obj
      ((dmStackDerivedPullback P.theory.F (SDM Y.scheme) P.theory.hU).obj (complexDual K))
    let V := H.obj N
    let W₂ := mkSplitTorusWeightSummandsObjData 1 Fₐ hQ.1 (H.obj E) e₂
    ∃ (t : V ⟶ V) (i : H.obj (complexDual N) ≅ complexDual V) (a : H.obj E ⟶ H.obj E),
      i.hom = dualPullback P.theory.hM hQ.1 x.left N ∧
      a ≫ (H.mapIso Θ ≪≫ i).hom = (H.mapIso Θ ≪≫ i).hom ≫ complexDualMap t ∧
      bigJFixed_spectral_retract (a - derivedUnitAction (Z := (OnBase Fₐ).X) σ _) (W₂.split 1) ∧
  ∃ w : ∀ (j : Fin k) (t : StackInGroupoids.Hom (OnBase Fₐ).X (schemeStack Y.scheme)),
      Cell((OnBase Fₐ).X,schemeStack Y.scheme; x.left.vcomp (value(Y,k,Δ,j).vcomp (schemeStackMap (𝟙 Y.scheme))), t) →
        (V ⟶ (dmStackDerivedPullback t (SDM Y.scheme) hQ.1).obj (complexDual K)),
    bigJFixed_model_marks hQ (complexDual K) (𝟙 Y.over) x V w P μ P.theory.F (Iso.refl _) ∧
    bigJFixed_marked_orbit hQ (complexDual K) pt hT act α x P μ η V
      t w ∧
    (∀ (j : Fin k) (t : StackInGroupoids.Hom (OnBase Fₐ).X (schemeStack Y.scheme))
      (ζ : Cell((OnBase Fₐ).X,schemeStack Y.scheme; x.left.vcomp (value(Y,k,Δ,j).vcomp (schemeStackMap (𝟙 Y.scheme))), t))
      (L' : RelativeDmCotangentPresentation (x.left.vcomp P.p))
      (c' : Cell((OnBase Fₐ).X, schemeStack base; t.vcomp (schemeStackMap Y.structureMap),
        (x.left.vcomp P.p).vcomp (P.theory.b.vcomp (Pseudofunctor.StrongTrans.id (St (schemeStack base)))))),
    let e := (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (x.left.vcomp P.p : St (OnBase Fₐ).X ⟶ St P.B)).symm
    pullbackToDual hQ.1 (SDM Y.scheme) t K ≫ complexDualMap (w j t ζ) ≫ (H.mapIso Θ ≪≫ i).inv ≫
      H.map P.theory.pot.morphism ≫
        (RelativeDmCotangentDescent P.theory.hM hQ.1 P.theory.hB P.theory.hB P.p (x.left.vcomp P.p)
          x.left (Pseudofunctor.StrongTrans.id (St P.B)) e P.theory.pot.presentation L').val =
      (dmStackDerivedPullback t (SDM Y.scheme) hQ.1).map φ₀.hom ≫
        (RelativeDmCotangentDescent (SDM Y.scheme) hQ.1 (SDM base).isAlgebraicStack P.theory.hB
          (schemeStackMap Y.structureMap) (x.left.vcomp P.p) t (P.theory.b.vcomp (Pseudofunctor.StrongTrans.id (St (schemeStack base)))) c' A₀ L').val) ∧
    let G := W₂.summand 1
      ∃ S : Retract (complexDual G) V,
        bigJFixed_spectral_retract (t - derivedUnitAction (Z := (OnBase Fₐ).X) σ V) S ∧
      ∃ (F : RelativeDmCotangentPresentation (X := (OnBase Fₐ).X) (S := P.B) g.left)
        (K : RelativeDmCotangentPresentation (g.left.vcomp P.theory.b))
        (T : StackCotangentTransitivityForComposite g.left P.theory.b hQ.1 hC.1 hB.1 F K)
        (Z : D[(OnBase Fₐ).X]) (N : Retract Z (T.pullback⟦(1 : ℤ)⟧))
        (B : D[(OnBase Fₐ).X]) (j : Z ⊞ B ≅ T.pullback⟦(1 : ℤ)⟧)
        (v : B ⟶ F.cotangentObject hQ.1 hC.1)
        (R' : RelativePerfectObstructionTheory (X := (OnBase Fₐ).X) (Y := P.B) g.left hQ.1 hC.1)
        (k : Q.obj R'.resolution ≅ complexDual (complexDual G) ⊞ B) (s₁ s₀ : ℕ)
        (D : BehrendFantechiConeWitness hQ hC g R' s₁ s₀)
        (eq : c + (s₀ : ℤ) - s₁ = 0 + (r₀ : ℤ) - r₁),
        K.base = schemeStackSmoothAtlas S₀ ∧
        biprod.inl ≫ j.hom = N.i ∧ j.inv ≫ biprod.fst = N.r ∧
        v ≫ T.transitivity = biprod.inr ≫ j.hom ∧
        R'.presentation = F ∧
        let α := H.map P.theory.pot.morphism ≫
          (RelativeDmCotangentDescent P.theory.hM hQ.1 hC.1 hC.1 p.left g.left τ (𝟙 _) d P.theory.pot.presentation F).val
        HEq R'.morphism (k.hom ≫ biprod.desc ((complexDualMap S.r ≫ (H.mapIso Θ ≪≫ i).inv) ≫ α) v) ∧
        rationalChowReindex (X := (OnBase Fₐ).X) eq (behrendFantechiVirtualClass hQ hC g R' D) = V₀ ∧
        let f := (τ ≫ p.left : St (OnBase Fₐ).X ⟶ St P.B)
        let t₀ := (λ_ f) ≪≫ η ≪≫ (ρ_ f).symm
        ∃ (F₀ : RelativeDmCotangentPresentation f) (F' : RelativeDmCotangentPresentation (f ≫ P.theory.b))
          (T' : StackCotangentTransitivityForComposite f P.theory.b hQ.1 hC.1 hB.1 F₀ F')
          (_hd : F'.base = schemeStackSmoothAtlas S₀) (y : T'.pullback ≅ T'.pullback),
          let v₀ := (dmDerivedPullbackIdentityIso (OnBase Fₐ).X hQ.1).inv.app (F₀.cotangentObject hQ.1 hC.1) ≫
            (RelativeDmCotangentDescent hQ.1 hQ.1 hC.1 hC.1 f f (𝟙 _) (𝟙 _) t₀ F₀ F₀).val
          let x := y.hom⟦(1 : ℤ)⟧' - derivedUnitAction (Z := (OnBase Fₐ).X) σ (T'.pullback⟦(1 : ℤ)⟧)
          let g₀ := relativeDmCotangentChangeBaseMap P.theory.b _ T'.chartComparison hQ.1 hC.1 hB.1
          𝟙 _ ≫ g₀ = g₀ ≫ v₀ ∧
          v₀ ≫ T'.transitivity = T'.transitivity ≫ y.hom⟦(1 : ℤ)⟧' ∧
          y.hom⟦(1 : ℤ)⟧' ≫ T'.middle = T'.middle ≫ (𝟙 _)⟦(1 : ℤ)⟧' ∧
          ∃ (I : D[(OnBase Fₐ).X]) (P' : Retract I (T'.pullback⟦(1 : ℤ)⟧))
            (k' : I ⊞ B ≅ T'.pullback⟦(1 : ℤ)⟧),
            bigJFixed_spectral_retract ((x ≫ x) ≫ x ≫ x) P' ∧
            biprod.inl ≫ k'.hom = P'.i ∧ k'.inv ≫ biprod.fst = P'.r := by
  intro p τ g d z H K₀ E g₁ e₁ e₂ e₃ test π σ w ha π₀ N V W₂
  obtain ⟨δ,hδ,a,orb,spec⟩ := (bigJFixed_uniform_output_iff P μ hQ x A₀ φ₀ pt hT act α η r
    (e.hom ≫ A.homotopyFiber.inclusion) U.transitivity
    (A.homotopyFiber.out ≫ (shiftFunctor D[M(Y,k,Δ).X] (1 : ℤ)).map e.inv) Fₐ hQ.1 τ
    (Pseudofunctor.StrongTrans.id (OnBase Fₐ).X.toSchPseudofunctor)
    (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) τ) g₁ e₁ e₂ e₃ Θ).mp test
  obtain ⟨t,i,hi,ht,f,model,orbit,values⟩ := bigJFixed_uniform_value P μ hQ x A₀ φ₀ pt hT act α η a Θ orb
  have hs := bigJFixed_spectral_projector (spec 1 W₂)
    (bigJFixed_unit_projector P.theory.hM hQ.1 τ E (W₂.split 1))
  refine ⟨t,i,a,hi,ht,hs,f,model,orbit,values,?_⟩
  exact bigJFixed_marked_augmentation hQ hB hC P.theory.hM p x hp P.theory.pot J U A hj hm e r hr V₀
    η g₁ e₁ e₂ e₃ δ hδ W₂ V (H.mapIso Θ ≪≫ i) a t
    (bigJFixed_sections_perfect P hQ.1 τ hK) hs ht w ha

end HodgeAtoms.Stack
