module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.stableMapCotangentComparisonAt
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.stableMapCotangentComparisonAt

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor

open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

set_option quotPrecheck false

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (Et X) RingCat)
local notation "Thickening" =>
  HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

attribute [local instance] HasDerivedCategory.standard

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "Der" X => DerivedCategory (Modules X)
local notation "Pr₂" a:max b:max => TauCeti.Stack.twoFiberProduct.snd a b
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Unfolding characterization of `stableMapCotangentComparisonAt`. -/
theorem stableMapCotangentComparisonAt_iff
    {Y : Scheme.{0}} {M N C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom M N) (q : StackInGroupoids.Hom C N)
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    (S : Scheme.{0}) (y : Y ⟶ S) [Smooth y]
    (hM : IsDeligneMumford M) (hN : IsAlgebraicStack N)
    (hU : IsDeligneMumford (twoFibreProductStack p q)) (hp : HasSeparatedUnramifiedDiagonal p)
    (A : RelativeDmCotangentPresentation p)
    (E : Der M) (φ : E ⟶ A.cotangentObject hM hN)
    (TY : Modules (schemeStack Y))
    {T T' : Scheme.{0}} [IsAffine T] [IsAffine T']
    (i : T ⟶ T') (hi : Thickening i) (b' : T' ⟶ S)
    (g : StackInGroupoids.Hom (schemeStack T) M)
    (h' : StackInGroupoids.Hom (schemeStack T') N)
    (γ : Cell(schemeStack T, N; g.vcomp p, (schemeStackMap i).vcomp h')) :
    let U := twoFibreProductStack p q
    let πU : StackInGroupoids.Hom U M := TauCeti.Stack.twoFiberProduct.fst p q
    let ρU : StackInGroupoids.Hom U C := Pr₂ p q
    let P := twoFibreProductStack πU g
    let πP : StackInGroupoids.Hom P (schemeStack T) := Pr₂ πU g
    let fP : StackInGroupoids.Hom P (schemeStack Y) := (TauCeti.Stack.twoFiberProduct.fst πU g).vcomp F
    let hP := dmStackFibreProduct_isDeligneMumford πU g hU hM (SDM T)
    let Z := twoFibreProductStack p h'
    let z : StackInGroupoids.Hom Z (schemeStack T') := Pr₂ p h'
    let D := twoFibreProductStack z z
    let J := comparisonIdeal i
    ∀ (e₀ : dmExtGroup hM (SDM T) g E J 0 ≃+ dmCohomGroup (SDM Y) (SDM T) hP fP πP TY J 0)
      (e₁ : dmExtGroup hM (SDM T) g E J 1 ≃+ dmCohomGroup (SDM Y) (SDM T) hP fP πP TY J 1),
    stableMapCotangentComparisonAt p q F S y hM hN hU hp A E φ TY i hi b' g h' γ e₀ e₁ ↔
      ∀ (A' : RelativeDmCotangentPresentation (X := Z) (S := schemeStack T') z)
        (B : RelativeDmCotangentPresentation (schemeStackMap i))
        (AΔ : RelativeDmCotangentPresentation (X := Z) (S := D)
          (relativeStackDiagonal.{0, 1} (C := Scheme.{0}) z)),
      let P₀ := squareZeroObstructionAndExtensions hM.isAlgebraicStack hN i hi p hp g h' γ A A' B AΔ
      let ops := bfSquareZeroPulledClasses hM hN i hi p hp g h' γ A A' B AΔ φ
      (P₀.2.2.1 = 0 ↔ Nonempty P₀.2.1) ∧
      (∀ (hne : Nonempty P₀.2.1) (x y : P₀.2.1),
        let action := (P₀.2.2.2.2.1 hne).toAddAction.toAddSemigroupAction.toVAdd
        action.vadd (P₀.2.2.2.1 x y) y = x) ∧
      ∃ (X X' : AlgSpace.{0})
          (j : X ⟶ X') (π : X ⟶ AlgSpace.ofScheme.obj T) (π' : X' ⟶ AlgSpace.ofScheme.obj T')
          (r : StackInGroupoids.Hom (ofAlgSpace X) P)
          (r' : StackInGroupoids.Hom (ofAlgSpace X') (twoFibreProductStack q h'))
          (f : X ⟶ AlgSpace.ofScheme.obj Y)
          (hf : f ≫ AlgSpace.ofScheme.map y = π ≫ AlgSpace.ofScheme.map (i ≫ b'))
          (sq : IsPullback j π π' (AlgSpace.ofScheme.map i))
          (proper : IsProperHom π.hom) (flat : HoldsViaSome @Flat π'.hom),
        (∀ V : Scheme.{0}, (r.app ⟨op V⟩).toFunctor.IsEquivalence) ∧
        (∀ V : Scheme.{0}, (r'.app ⟨op V⟩).toFunctor.IsEquivalence) ∧
        Nonempty (Cell(ofAlgSpace X, schemeStack T; r.vcomp πP, algebraicSpaceStackMap π)) ∧
        Nonempty (Cell(ofAlgSpace X', schemeStack T';
          r'.vcomp (Pr₂ q h'), algebraicSpaceStackMap π')) ∧
        Nonempty (Cell(ofAlgSpace X, schemeStack Y; r.vcomp fP, algebraicSpaceStackMap f)) ∧
        Nonempty (Cell(ofAlgSpace X, C; (algebraicSpaceStackMap j).vcomp
          (r'.vcomp (TauCeti.Stack.twoFiberProduct.fst q h')), r.vcomp ((TauCeti.Stack.twoFiberProduct.fst πU g).vcomp ρU))) ∧
        letI : HasExt.{1} (Sheaf (Et X) AddCommGrpCat.{1}) := hasExt_of_enoughInjectives _
        let FModule := fixedSourceChartCoefficientModule i b' y X π f hf
        let FJ := (SheafOfModules.toSheaf (O X)).obj FModule
        let Lift := {k : X' ⟶ AlgSpace.ofScheme.obj Y //
          j ≫ k = f ∧ k ≫ AlgSpace.ofScheme.map y = π' ≫ AlgSpace.ofScheme.map b'}
        let ob := fixedSourceObstructionClass i hi b' y j π π' sq flat f hf
        let globalLifts := fixedSourceObstructionClass_eq_zero_iff_exists_global_lift
          i hi b' y j π π' sq proper flat f hf
        ∃ (coeffModule : dmTensorCoefficientOnSchemeCharts (SDM Y) (SDM T) hP fP πP X r TY J ≅ FModule)
          (evaluate : P₀.2.1 ≃ Lift),
          let coeff := (SheafOfModules.toSheaf (O X)).mapIso coeffModule
          let toH₀ (x : dmExtGroup hM (SDM T) g E J 0) :=
            dmCohomClassInFixedSource (SDM Y) (SDM T) hP fP πP X r TY J coeff 0 (e₀ x)
          let toH₁ (x : dmExtGroup hM (SDM T) g E J 1) :=
            dmCohomClassInFixedSource (SDM Y) (SDM T) hP fP πP X r TY J coeff 1 (e₁ x)
          let torsor (hne : Nonempty Lift) : AddTorsor (Sheaf.H FJ 0) Lift :=
            (globalLifts.2 hne.some).choose
          (∀ (a : P₀.1.α) (V : Scheme.{0}) (x : X'.obj.obj (op V)),
            let t := (⟨op V⟩ : LocallyDiscrete Scheme.{0}ᵒᵖ)
            let w := (r'.app t).toFunctor.obj (ULift.up (Discrete.mk x))
            let v : V ⟶ T' := w.snd.down.as
            let restrictM := (M.toSchPseudofunctor.map v.op.toLoc).toFunctor
            let restrictN := (N.toSchPseudofunctor.map v.op.toLoc).toFunctor
            let idT' : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩ :=
              ULift.up (Discrete.mk (𝟙 T'))
            let η : (p.app ⟨op T'⟩).toFunctor.obj a.fst ≅ (h'.app ⟨op T'⟩).toFunctor.obj idT' :=
              Functor.mapIso
                (CategoricalPullback.π₂ (F := (p.app ⟨op T⟩).toFunctor)
                  (G := (N.toSchPseudofunctor.map i.op.toLoc).toFunctor)) a.iso
            let e : ((schemeStack T').toSchPseudofunctor.map v.op.toLoc).toFunctor.obj idT' ≅ w.snd :=
              eqToIso (congrArg (fun u : V ⟶ T' => ULift.up (Discrete.mk u)) (Category.comp_id v))
            let cell := (Cat.Hom.toNatIso (p.naturality v.op.toLoc)).app a.fst ≪≫
              restrictN.mapIso η ≪≫
              ((Cat.Hom.toNatIso (h'.naturality v.op.toLoc)).app idT').symm ≪≫
              (h'.app t).toFunctor.mapIso e ≪≫ w.iso.symm
            let point : (TauCeti.Stack.twoFiberProduct p q).obj t := ⟨restrictM.obj a.fst, w.fst, cell⟩
            (F.app t).toFunctor.obj point =
              ULift.up (Discrete.mk ((evaluate (Quotient.mk (isIsomorphicSetoid P₀.1.α) a)).val.hom.app (op V) x))) ∧
          Function.Bijective toH₀ ∧ Function.Bijective toH₁ ∧
          fixedSourceClassComparison ops.1 ops.2 toH₀ toH₁ ob evaluate torsor := by
  intro _ _ _ _ _ _ _ _ _ _ _ e₀ e₁
  rfl

end HodgeAtoms.Stack
