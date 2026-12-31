module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.direct_boundary.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.factored_differential.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.quotient_values.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.point_lift_difference
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.splitting_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.section_contraction
import StacksFrontier.AlgebraicGeometry.Spaces.ShortExactQuasicoherent
public section
open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits Opposite MonoidalCategory
open Functor.LaxMonoidal
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe u v
attribute [-instance] Stacks.CategoryTheory.Sheaf.hasSheafifyType in
set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- The boundary extension admits simultaneous local splittings. Their
differences have coefficients recovered on all pulled differential generators. -/
theorem traceKernel_contraction_values
    {C : Type (u+1)} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{u+1} RingCat.{u+1})]
    [HasWeakSheafify J CommRingCat.{u+1}] [J.WEqualsLocallyBijective CommRingCat.{u+1}]
    [HasSheafify J AddCommGrpCat.{u+1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    [J.HasSheafCompose (forget AddCommGrpCat.{u+1})] [J.HasSheafCompose (forget RingCat.{u+1})]
    [J.HasSheafCompose (forget CommRingCat.{u+1})]
    {D : Type (u+1)} [SmallCategory D] {K : GrothendieckTopology D}
    [K.HasSheafCompose (forget₂ CommRingCat.{u+1} RingCat.{u+1})]
    [HasWeakSheafify K CommRingCat.{u+1}]
    [HasSheafify K AddCommGrpCat.{u+1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    [K.HasSheafCompose (forget AddCommGrpCat.{u+1})] [K.HasSheafCompose (forget RingCat.{u+1})]
    {R O₀ : Sheaf K CommRingCat.{u+1}} (ψ : R ⟶ O₀)
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf O₀))]
    (hflat : _root_.Flat.{u+1} O₀ (sheafDifferentialPair ψ).1)
    (hz : IsZero ((Stacks.SheafOfModules.naiveCotangentComplex.{u+1,u+1,u+1,u+1} K R O₀ ψ).homology (-1)))
    {S : Sheaf J CommRingCat.{u+1}}
      [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf S))]
      {T : Sheaf J CommRingCat.{u+1}} (φ : T ⟶ S)
      (hs : Sheaf.IsLocallySurjective φ) (hq : cotangentStructureKernelSquareZero φ)
      {e' : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ)) ≅
        ((DerivedCategory.singleFunctor _ 0).obj (cotangentKernelInQuotientRing φ))⟦(1 : ℤ)⟧}
      (he' : isCotangentConormalTruncation φ e') :
    ∀ (p : RingedToposMorphism O₀ S)
      (l : (ringedInverseImage p.geometric).obj R ⟶ T)
      (hp : (ringedInverseImage p.geometric).map ψ ≫ p.structureMap = l ≫ φ),
    let M := cotangentKernelInQuotientRing φ
    let Ω := (sheafDifferentialPair ψ).1
    let V := (modulePullback O₀ S p).obj Ω
    let α := DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique ψ).choose
      ∃ (U : SheafOfModules.{u+1} (ringCatSheaf S))
        (i' : M ⟶ U) (q : U ⟶ V) (h₁ : i' ≫ q = 0)
        (hD : (ShortComplex.mk i' q h₁).ShortExact),
      ringedToposCotangentMap ψ φ p l hp ≫ conormalTruncationMap e' =
        -(((ringedToposTotalLeftPullback O₀ S p).map α ≫ ringedToposSinglePullbackComparison p 0 Ω) ≫
          hD.singleδ ≫ ((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by decide)).hom.app M) ∧
    let B₀ := (ringedInverseImage p.geometric).obj O₀
    ∀ {I : Type v} (P : I → C)
      [∀ j, HasWeakSheafify (J.over (P j)) AddCommGrpCat.{u+1}]
      [∀ j, (J.over (P j)).WEqualsLocallyBijective AddCommGrpCat.{u+1}]
      [∀ j, (J.over (P j)).HasSheafCompose (forget₂ CommRingCat.{u+1} RingCat.{u+1})],
    let F := fun j => J.overPullback CommRingCat.{u+1} (P j)
    ∀ (s : ∀ j, (F j).obj B₀ ⟶ (F j).obj T),
    (∀ j, s j ≫ (F j).map φ = (F j).map p.structureMap) →
    (∀ j, (F j).map ((ringedInverseImage p.geometric).map ψ) ≫ s j = (F j).map l) →
    ∃ t : ∀ j, V.over (P j) ⟶ U.over (P j),
      (∀ j, t j ≫ q.over (P j) = 𝟙 _) ∧
      ∀ (W : SheafOfModules.{u+1} (ringCatSheaf S)) [ExactPairing W V]
        (h₀ : W ◁ i' ≫ W ◁ q = 0)
        (_hE : (ShortComplex.mk (W ◁ i') (W ◁ q) h₀).ShortExact)
        (j k : I) (H : C) (a : H ⟶ P j) (b : H ⟶ P k),
      ∃ z : (W ⊗ M).val.obj (op H),
        (W ◁ i').val.app (op H) z =
          @Sub.sub ((W ⊗ U).val.obj (op H)) _
            ((W ⊗ U).val.map a.op ((exists_localHom_sections W V).choose U (P j) (t j)))
            ((W ⊗ U).val.map b.op ((exists_localHom_sections W V).choose U (P k) (t k))) ∧
      ∀ {L : C} (h : L ⟶ H) (Z : D)
        (u₀ : (p.geometric.L.obj ((presheafToSheaf K (Type (u+1))).obj
          (yoneda.obj Z))).obj.obj (op L)) (x : O₀.obj.obj (op Z)),
        let n := modulePullbackPointValue p Ω u₀ ((sheafDifferentialPair ψ).2.d x)
        let r := cotangentPulledBackRingSections p.geometric (𝟙 _) u₀ x
        ∀ y : (cotangentKernelInSourceRing φ).val.obj (op L),
          @Sub.sub (T.obj.obj (op L)) _ ((s j).hom.app (op (Over.mk (h ≫ a))) r)
            ((s k).hom.app (op (Over.mk (h ≫ b))) r) = cotangentKernelSectionValue φ y →
          cotangentKernelSectionClass φ y =
            ((α_ V W M).inv ≫ ε_ W V ▷ M ≫ (λ_ M).hom).val.app (op L)
              ((μ (SheafOfModules.forget (ringCatSheaf S)) V (W ⊗ M)).app (op L)
                (n ⊗ₜ[S.obj.obj (op L)] (W ⊗ M).val.map h.op z)) := by
  refine fun p l hp => ?_
  have hv := traceKernel_quotient_values ψ hflat hz φ hs hq he' p l hp
  refine hv.elim fun U h => h.elim fun i h => h.elim fun q h => h.elim fun h₁ h =>
    h.elim fun hD h => h.2.elim fun e he => he.2.elim fun d hd => ⟨U,i,q,h₁,hD,h.1,?_⟩
  intro B₀ I P h₀ h₂ h₃ F s hr ha
  have ht := fun j => hd (P j) (s j) (hr j) (ha j)
  refine ⟨fun j => (ht j).choose, fun j => (ht j).choose_spec.1,?_⟩
  intro W hw h₀ hE j k H a b
  obtain ⟨z,hz⟩ := traceKernel_splitting_coefficient W _ i q h₀ hE a b
    (ht j).choose (ht k).choose (ht j).choose_spec.1 (ht k).choose_spec.1
  refine ⟨z,hz,?_⟩
  intro L g Z u₀ x n r y hy
  have hj := (ht j).choose_spec.2 (op (Over.mk (g ≫ a))) r
  have hk := (ht k).choose_spec.2 (op (Over.mk (g ≫ b))) r
  have hn : e (op L) r = n := he.1 u₀ x
  have hc := traceKernel_section_contraction W _ i a b (ht j).choose (ht k).choose z hz g n
  apply Stacks.SheafOfModules.injective_f_val_app_of_shortExact hD (op L)
  refine (hk.2 _ _ hy).symm.trans ?_
  refine Eq.trans ?_ hc
  exact congrArg₂ (@Sub.sub (U.val.obj (op L)) _)
    (hj.1.symm.trans (congrArg ((ht j).choose.val.app (op (Over.mk (g ≫ a)))).hom hn))
    (hk.1.symm.trans (congrArg ((ht k).choose.val.app (op (Over.mk (g ≫ b)))).hom hn))

end HodgeAtoms.Stack
