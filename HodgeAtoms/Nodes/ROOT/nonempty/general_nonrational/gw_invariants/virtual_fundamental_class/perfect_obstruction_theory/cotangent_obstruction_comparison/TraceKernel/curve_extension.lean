module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.eval_bf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.Classes.classes.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.single_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cotangent_morphism_descent_on_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cotangent_morphism_descent_on_square.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.target_differentials
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_differential

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.lift_pair.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_differential_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.smooth_vanish
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.isFiniteLocallyFree_flat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.conormal_transport.normalization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change.api
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
public import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.finite_simultaneous_subproduct_refinement.etale_fibre_cover
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.contraction_values
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_lift_pair
public noncomputable section
open CategoryTheory.Sheaf

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

open Opposite MonoidalCategory Functor.LaxMonoidal
open TauCeti.AlgebraicGeometry.Spaces
attribute [local instance] _root_.Child1
set_option quotPrecheck false
attribute [local irreducible] inducedEtaleRingedToposMorphism Sheaf.modulePullback
  Sheaf.modulePullbackDirectImageAdjunction ringedToposTotalLeftPullback
  dmDerivedPullbackCompIso dmEtaleDerivedTwoMorphism
set_option cleanup.letToHave false
open scoped TensorProduct
open CategoryTheory.Limits
set_option synthInstance.maxSize 512
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency true

local notation "EtaleRing" X:max => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z
local notation "StMap" p:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map p)

attribute [-instance] Stacks.CategoryTheory.Sheaf.hasSheafifyType in
/-- The descended smooth differential on a square-zero test is represented
by the negative boundary of an extension with splittings detected by differentials. -/
theorem traceKernel_curve_extension
    {Y B : Scheme.{0}} (p : Y ⟶ B) [hSmooth : Smooth p]
    (hY : IsDeligneMumford (schemeStack Y)) (hB : IsDeligneMumford (schemeStack B))
    (b : SmoothAtlas (schemeStack B).toSchPseudofunctor)
    {X S : StackInGroupoids.{0}} (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (f : St X ⟶ St S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor)
    (h : St S ⟶ St (schemeStack B)) (F : St X ⟶ St (schemeStack Y))
    (e : F ≫ StMap p ≅ f ≫ h)
    [locY : HasDerivedCategory.{1}
      (SheafOfModules.{1} (ringCatSheaf (EtaleRing (schemeStack Y))))]
    [locX : HasDerivedCategory.{1}
      (SheafOfModules.{1} (ringCatSheaf (EtaleRing X)))]
    {X' S' : StackInGroupoids.{0}} (hX' : IsDeligneMumford X') (hS' : IsDeligneMumford S')
    (f' : St X' ⟶ St S') (hf' : IsRepresentableWith (fun _ _ _ => True) f')
    (a' : SmoothAtlas S'.toSchPseudofunctor)
    (k : St S' ⟶ St S) (g : St X' ⟶ St X)
    (q : g ≫ f ≅ f' ≫ k)
    [locX' : HasDerivedCategory.{1}
      (SheafOfModules.{1} (ringCatSheaf (EtaleRing X')))] :
    let pStack : St (schemeStack Y) ⟶ St (schemeStack B) := StMap p
    let Ω := (sheafDifferentialPair (inducedEtaleRingedToposMorphism pStack hB hY).structureMap).1
    let F' : St X' ⟶ St (schemeStack Y) := g ≫ F
    let h' : St S' ⟶ St (schemeStack B) := k ≫ h
    let e' : F' ≫ pStack ≅ f' ≫ h' :=
      letI : IsIso (CategoryTheory.Bicategory.rightAdjointSquare.hcomp e.hom q.hom) := by
        dsimp [CategoryTheory.Bicategory.rightAdjointSquare.hcomp]
        infer_instance
      asIso (CategoryTheory.Bicategory.rightAdjointSquare.hcomp e.hom q.hom)
    let β := ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism F hY hX) 0 Ω
    let β' := ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism F' hY hX') 0 Ω
    let J := @dmStackDerivedPullback X X' g hX hX' locX locX'
    let γ := (@dmDerivedPullbackCompIso (schemeStack Y) X X' F g hY hX hX'
        locY locX locX').hom.app ((DerivedCategory.singleFunctor _ 0).obj Ω)
    let A := RelativeDmCotangentPresentation.ofSmoothAtlas (f := f) hX hS a
    let A' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := f') hX' hS'.isAlgebraicStack a'
    let c := (@RelativeDmCotangentDescent X S X' S'
      hX hX' hS hS'.isAlgebraicStack f f' g k q A A' locX locX').val
    let d := (@smoothTargetRelativeDifferential Y B p hSmooth hY hB b X S
      hX hS f hf a h F e locY locX).val
    let φ := inducedEtaleRingedToposMorphism pStack hB hY
    let j := inducedEtaleRingedToposMorphism f' hS' hX'
    let G := inducedEtaleRingedToposMorphism F' hY hX'
    let H₀ := inducedEtaleRingedToposMorphism h' hB hS'
    let σ := (ringedToposIsoSymm (etaleRingedToposCompositionIso pStack F' hB hY hX')).trans
      ((etaleRingedToposTwoCellIso hB hX' e').trans
        (etaleRingedToposCompositionIso h' f' hB hS' hX'))
    let V := (modulePullback (EtaleRing (schemeStack Y)) (EtaleRing X') G).obj Ω
    ∀ (hΩ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (EtaleRing (schemeStack Y))) Ω)
      (hs : Sheaf.IsLocallySurjective j.structureMap) (hz : cotangentStructureKernelSquareZero.{1} j.structureMap),
    let s' := cotangentSquareZeroQuotientTruncation.{1} j.structureMap hs hz
    let M := cotangentKernelInQuotientRing.{1} j.structureMap
    let l := RingedToposMorphism.squareBaseRingMap φ j H₀ G σ
    let J₀ := etaleTopology X'.toSchPseudofunctor
    let K := etaleTopology (schemeStack Y).toSchPseudofunctor
    let T := (ringedInverseImage j.geometric).obj (EtaleRing S')
    let O₀ := EtaleRing (schemeStack Y)
    let S₀ := EtaleRing X'
    ∃ (U : SheafOfModules.{1} (ringCatSheaf S₀)) (i' : M ⟶ U) (q' : U ⟶ V)
      (h₁ : i' ≫ q' = 0) (hD : (ShortComplex.mk i' q' h₁).ShortExact),
      γ ≫ J.map β ≫ J.map d ≫ c ≫ (dmCotangentPresentationIso hX' hS' f' A').inv ≫ conormalTruncationMap s' =
        -(β' ≫ hD.singleδ ≫ ((DerivedCategory.singleFunctors (SheafOfModules.{1} (ringCatSheaf (EtaleRing X')))).shiftIso 1 (-1) 0 (by decide)).hom.app M) ∧
    let ψ₀ := j.structureMap
    let B₀ := (ringedInverseImage G.geometric).obj O₀
    ∀ {I : Type (1)} (P : I → (AlgebraicSpaceEtaleObject X'.toSchPseudofunctor))
      [∀ j, HasWeakSheafify (J₀.over (P j)) AddCommGrpCat.{1}]
      [∀ j, (J₀.over (P j)).WEqualsLocallyBijective AddCommGrpCat.{1}]
      [∀ j, (J₀.over (P j)).HasSheafCompose (forget₂ CommRingCat.{1} RingCat.{1})],
    let F := fun j => J₀.overPullback CommRingCat.{1} (P j)
    ∀ (s : ∀ j, (F j).obj B₀ ⟶ (F j).obj T),
    (∀ j, s j ≫ (F j).map ψ₀ = (F j).map G.structureMap) →
    (∀ j, (F j).map ((ringedInverseImage G.geometric).map φ.structureMap) ≫ s j = (F j).map l.1) →
    ∃ t : ∀ j, V.over (P j) ⟶ U.over (P j),
      (∀ j, t j ≫ q'.over (P j) = 𝟙 _) ∧
      ∀ (W : SheafOfModules.{1} (ringCatSheaf S₀)) [ExactPairing W V]
        (h₀ : W ◁ i' ≫ W ◁ q' = 0)
        (_hE : (ShortComplex.mk (W ◁ i') (W ◁ q') h₀).ShortExact)
        (j k : I) (H : (AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)) (a : H ⟶ P j) (b : H ⟶ P k),
      ∃ z : (W ⊗ M).val.obj (op H),
        (W ◁ i').val.app (op H) z =
          @Sub.sub ((W ⊗ U).val.obj (op H)) _
            ((W ⊗ U).val.map a.op ((exists_localHom_sections W V).choose U (P j) (t j)))
            ((W ⊗ U).val.map b.op ((exists_localHom_sections W V).choose U (P k) (t k))) ∧
      ∀ {L : (AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)} (h : L ⟶ H) (Z : (AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor))
        (u₀ : (G.geometric.L.obj ((presheafToSheaf K (Type (1))).obj
          (yoneda.obj Z))).obj.obj (op L)) (x : O₀.obj.obj (op Z)),
        let n := modulePullbackPointValue G Ω u₀ ((sheafDifferentialPair φ.structureMap).2.d x)
        let r := cotangentPulledBackRingSections G.geometric (𝟙 _) u₀ x
        ∀ y : (cotangentKernelInSourceRing ψ₀).val.obj (op L),
          @Sub.sub (T.obj.obj (op L)) _ ((s j).hom.app (op (Over.mk (h ≫ a))) r)
            ((s k).hom.app (op (Over.mk (h ≫ b))) r) = cotangentKernelSectionValue ψ₀ y →
          cotangentKernelSectionClass ψ₀ y =
            ((α_ V W M).inv ≫ ε_ W V ▷ M ≫ (λ_ M).hom).val.app (op L)
              ((μ (SheafOfModules.forget (ringCatSheaf S₀)) V (W ⊗ M)).app (op L)
                (n ⊗ₜ[S₀.obj.obj (op L)] (W ⊗ M).val.map h.op z)) := by
  intro pStack Ω F' h' e' β β' J γ A A' c d φ j G H₀ σ V hΩ hs hz s' M l J₀ K T O₀ S₀
  let := Stacks.CategoryTheory.Sheaf.hasWeakSheafifyCommRingCat.{1,1,1} K
  let := Stacks.CategoryTheory.Sheaf.hasWeakSheafifyCommRingCat.{1,1,1} J₀
  let := Stacks.CategoryTheory.Sheaf.wEqualsLocallyBijective_commRingCat.{1,1,1} J₀
  have hv := traceKernel_contraction_values.{0,1} (J := J₀) (K := K) (e' := s') φ.structureMap
    (isFiniteLocallyFree_flat.{1} O₀ Ω hΩ) (smoothEtale_naiveCotangent_vanish p hY hB)
    j.structureMap hs hz
    (cotangentSquareZeroQuotientTruncation_isCotangentConormalTruncation.{1} j.structureMap hs hz)
    G l.1 l.2
  refine hv.elim fun E aE => aE.elim fun iE aE => aE.elim fun qE aE =>
    aE.elim fun hzero aE => aE.elim fun hD aE => ⟨E,iE,qE,hzero,hD,?_,?_⟩
  have hl := traceKernel_curve_lift_pair p hY hB b hX hS f hf a h F e hX' hS' f' hf' a' k g q
    (conormalTruncationMap s')
    (hD.singleδ ≫ ((DerivedCategory.singleFunctors (SheafOfModules.{1} (ringCatSheaf (EtaleRing X')))).shiftIso 1 (-1) 0 (by decide)).hom.app _)
    ((congrArg (fun m => m ≫ conormalTruncationMap s') (ringedToposCotangentBaseChange_def φ j H₀ G σ)).trans aE.1)
  dsimp only [pStack, Ω, F', β, β', J, γ, A, A', c, d, φ, j, G, V, M, s', S₀] at hl ⊢
  exact hl
  intro ψ₀ B₀ I P hsh hw hc
  have hvv := aE.2 P
  dsimp only [T, J₀, K, M, V, Ω, S₀, O₀, l, φ, ψ₀, B₀] at hvv ⊢
  with_reducible exact hvv

end HodgeAtoms.Stack
