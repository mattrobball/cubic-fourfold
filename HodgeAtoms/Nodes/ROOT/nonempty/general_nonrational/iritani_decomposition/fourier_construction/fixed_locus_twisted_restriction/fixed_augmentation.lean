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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.uniform_augmentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_fixed_differential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_nontrivial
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
/-- Augment the arm theory over the prestable base while retaining the
fixed evaluation map for the chosen target splitting. -/
theorem bigJFixed_fixed_augmentation
    (hZ : IsBundleComplex (complexDual K))
    (F₁ : Over base) [Smooth F₁.hom]
    (AF : RelativeDmCotangentPresentation (schemeStackMap F₁.hom))
    {J₁ : D[schemeStack F₁.left]} (φ : J₁ ≅ AF.cotangentObject (SDM F₁.left) (SDM base).isAlgebraicStack)
    (j₁ : StackInGroupoids.Hom (schemeStack F₁.left) (schemeStack Y.scheme))
    (ec : Cell(schemeStack F₁.left, schemeStack base; j₁.vcomp (schemeStackMap Y.structureMap),
      (schemeStackMap F₁.hom).vcomp (Pseudofunctor.StrongTrans.id (St (schemeStack base)))))
    (l : J₁ ⟶ (dmStackDerivedPullback j₁ (SDM Y.scheme) (SDM F₁.left)).obj K)
    (hl : l ≫ (dmStackDerivedPullback j₁ (SDM Y.scheme) (SDM F₁.left)).map φ₀.hom ≫
      (RelativeDmCotangentDescent (SDM Y.scheme) (SDM F₁.left) (SDM base).isAlgebraicStack
        (SDM base).isAlgebraicStack (schemeStackMap Y.structureMap) (schemeStackMap F₁.hom)
        j₁ (𝟙 _) ec A₀ AF).val = φ.hom)
    (b : (dmStackDerivedPullback j₁ (SDM Y.scheme) (SDM F₁.left)).obj (complexDual K) ⟶
      (dmStackDerivedPullback j₁ (SDM Y.scheme) (SDM F₁.left)).obj (complexDual K))
    (hb : bigJFixed_node_action (SDM F₁.left) (SDM Y.scheme) hT pr[G,YS(Y)] act
      (actFst (G := G) YS(Y).toBase) ((schemeStackMap F₁.hom).vcomp (schemeStackMap pt.left))
      (complexDual K) α j₁ b)
    (R : Retract (complexDual J₁)
      ((dmStackDerivedPullback j₁ (SDM Y.scheme) (SDM F₁.left)).obj (complexDual K)))
    (hR : R.r = dualPullback (SDM Y.scheme) (SDM F₁.left) j₁ K ≫ complexDualMap l)
    (hsR : bigJFixed_spectral_retract (b - 𝟙 _) R) :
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
      bigJFixed_spectral_retract (a - derivedUnitAction (Z := (OnBase Fₐ).X) σ (H.obj E)) (W₂.split 1) ∧
  ∃ w : ∀ (j : Fin k) (t : StackInGroupoids.Hom (OnBase Fₐ).X (schemeStack Y.scheme)),
      Cell((OnBase Fₐ).X,schemeStack Y.scheme; x.left.vcomp (value(Y,k,Δ,j).vcomp (schemeStackMap (𝟙 Y.scheme))), t) →
        (V ⟶ (dmStackDerivedPullback t (SDM Y.scheme) hQ.1).obj (complexDual K)),
    bigJFixed_model_marks hQ (complexDual K) (𝟙 Y.over) x V w P μ P.theory.F (Iso.refl _) ∧
    bigJFixed_marked_orbit hQ (complexDual K) pt hT act α x P μ η V
      t w ∧
    let G := W₂.summand 1
      ∃ S : Retract (complexDual G) V,
        bigJFixed_spectral_retract (t - derivedUnitAction (Z := (OnBase Fₐ).X) σ V) S ∧
      ∃ (F : RelativeDmCotangentPresentation (X := (OnBase Fₐ).X) (S := P.B) g.left)
        (Kpres : RelativeDmCotangentPresentation (g.left.vcomp P.theory.b))
        (T : StackCotangentTransitivityForComposite g.left P.theory.b hQ.1 hC.1 hB.1 F Kpres)
        (Z : D[(OnBase Fₐ).X]) (N : Retract Z (T.pullback⟦(1 : ℤ)⟧))
        (B : D[(OnBase Fₐ).X]) (j : Z ⊞ B ≅ T.pullback⟦(1 : ℤ)⟧)
        (v : B ⟶ F.cotangentObject hQ.1 hC.1)
        (R' : RelativePerfectObstructionTheory (X := (OnBase Fₐ).X) (Y := P.B) g.left hQ.1 hC.1)
        (splitIso : Q.obj R'.resolution ≅ complexDual (complexDual G) ⊞ B) (s₁ s₀ : ℕ)
        (D : BehrendFantechiConeWitness hQ hC g R' s₁ s₀)
        (eq : c + (s₀ : ℤ) - s₁ = 0 + (r₀ : ℤ) - r₁),
        (∀ (m : Fin k) (u : StackInGroupoids.Hom (OnBase Fₐ).X (schemeStack F₁.left))
          (hu : Cell((OnBase Fₐ).X, schemeStack base; u.vcomp (schemeStackMap F₁.hom),(OnBase Fₐ).toBase))
          (ζ : Cell((OnBase Fₐ).X,schemeStack Y.scheme;
            x.left.vcomp (value(Y,k,Δ,m).vcomp (schemeStackMap (𝟙 Y.scheme))),u.vcomp j₁))
          (dt : Cell((OnBase Fₐ).X, schemeStack base; u.vcomp (schemeStackMap F₁.hom),
            g.left.vcomp P.theory.b)),
          let L := dmStackDerivedPullback u (SDM F₁.left) hQ.1
          let C := dmDerivedPullbackCompIso j₁ u (SDM Y.scheme) (SDM F₁.left) hQ.1
          pullbackToDual hQ.1 (SDM F₁.left) u J₁ ≫
            complexDualMap (S.i ≫ w m (u.vcomp j₁) ζ ≫ C.hom.app (complexDual K) ≫ L.map R.r) ≫
            ((biprod.inl : complexDual (complexDual G) ⟶ complexDual (complexDual G) ⊞ B) ≫ splitIso.inv ≫ R'.morphism) =
          L.map φ.hom ≫ (RelativeDmCotangentDescent (SDM F₁.left) hQ.1 (SDM base).isAlgebraicStack hC.1
            (schemeStackMap F₁.hom) g.left u P.theory.b dt AF R'.presentation).val) ∧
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
  have ans := bigJFixed_uniform_augmentation P μ hQ x A₀ φ₀ pt hT act α η hK hB hC hp J U A hj hm e r hr V₀ Θ
    g₁ e₁ e₂ e₃ test w ha
  refine ans.elim fun t h => h.elim fun i h => h.elim fun a h => ?_
  refine ⟨t,i,a,h.1,h.2.1,h.2.2.1,?_⟩
  refine h.2.2.2.elim fun f r₁' => ⟨f,r₁'.1,r₁'.2.1,?_⟩
  have vals := r₁'.2.2.1
  refine r₁'.2.2.2.elim fun S hS => ⟨S,hS.1,?_⟩
  refine hS.2.elim fun F h => h.elim fun D₀ h => h.elim fun T h => h.elim fun Z h =>
    h.elim fun N' h => h.elim fun B h => h.elim fun j h => h.elim fun v h =>
    h.elim fun R' h => h.elim fun k' h => h.elim fun s₁ h => h.elim fun s₀ h =>
    h.elim fun D h => h.elim fun eq h => ?_
  refine ⟨F,D₀,T,Z,N',B,j,v,R',k',s₁,s₀,D,eq,?_,h.2.2.2.2.2.2⟩
  intro m u hu ζ dt L C
  have hs : bigJFixed_spectral_retract (t - 𝟙 _) S := by
    have hh : derivedUnitAction (Z := (OnBase Fₐ).X) σ V = 𝟙 V := bigJFixed_point_trivial g₁ V
    rw [← hh]
    exact hS.1
  have zero := bigJFixed_fixed_value hQ (complexDual K) pt hT act α x P μ η V t f hZ hp r₁'.2.1
    m (SDM F₁.left) F₁.hom j₁ u hu ζ b hb S hs R hsR
  rw [hR] at zero ⊢
  let a₀ := H.map P.theory.pot.morphism ≫
    (RelativeDmCotangentDescent P.theory.hM hQ.1 hC.1 hC.1 p.left g.left τ (𝟙 _) d P.theory.pot.presentation F).val
  exact bigJFixed_arm_fixed_differential hQ hC g R' F₁ u AF φ dt (SDM Y.scheme) j₁ ec A₀ φ₀ l hl
    S (f m (u.vcomp j₁) ζ) (H.mapIso Θ ≪≫ i) F h.2.2.2.2.1 a₀ k' v h.2.2.2.2.2.1
    (vals m (u.vcomp j₁) ζ F) zero

end HodgeAtoms.Stack
