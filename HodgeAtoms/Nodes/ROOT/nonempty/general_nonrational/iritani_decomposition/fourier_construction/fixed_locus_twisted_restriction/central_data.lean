module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation.api.dimension
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.api
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.relativeBehrendFantechiConePresentation
import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api

import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_hypotheses_of_ranks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.singleton_class

public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack


open TauCeti.AlgebraicGeometry
attribute [local instance] smallEtaleHasDerivedCategory
attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
set_option cleanup.letToHave false

/-- A clopen presentation formula for a fixed obstruction arrow gives a single
constant-rank presentation of that same arrow and the stated class. -/
theorem bigJFixed_central_realize
    {moduli : StackOver (Spec (CommRingCat.of ℂ))}
    {B : StackInGroupoids.{0}} {b : StackInGroupoids.Hom B (schemeStack (Spec (CommRingCat.of ℂ)))}
    {baseDim : ℤ} (hM_sep : IsSeparatedDMFiniteType moduli)
    (hBdim : SmoothAlgebraicStackOfDimension (⟨B,b⟩ : StackOver (Spec (CommRingCat.of ℂ))) baseDim)
    (pOver : StackOver.Hom moduli ⟨B,b⟩)
    (relRank : ℤ) (z : RationalChowDegreeFamily moduli.X)
    (I : RelativeDmCotangentPresentation pOver.left)
    {E : DerivedCategory (DifferentialStackModules moduli.X)}
    (φ : E ⟶ I.cotangentObject hM_sep.1 hBdim.1) {tail : Prop} :
    let M := moduli.X
    let p := pOver.left
    let Bover := (⟨B,b⟩ : StackOver (Spec (CommRingCat.of ℂ)))
    let hM := hM_sep.1
    let hB := hBdim.1
        let IsStableMapPOT (pot : RelativePerfectObstructionTheory p hM hB) : Prop :=
          ∃ (hPres : pot.presentation = I)
            (eE : (DerivedCategory.Q.obj pot.resolution : DerivedCategory (DifferentialStackModules moduli.X)) ≅ E),
            eE.hom ≫ φ = pot.morphism ≫
              eqToHom (congrArg (fun P => P.cotangentObject hM hB) hPres)
    ((∃ pot : RelativePerfectObstructionTheory p hM hB, IsStableMapPOT pot) ∧
        ∃ (ι : Type) (_hFin : Fintype ι)
          (partition : ConePresentationPartition moduli ι)
          (hPiece : ∀ i : ι,
            IsSeparatedDMFiniteType ((partition.piece i).toStackOver moduli))
          (_hProper : ∀ i : ι,
            IsProperMorphismDMStacks (hPiece i) hM_sep
              ((partition.piece i).inclusionOver moduli)),
          let pieceMap {κ : Type} (part : ConePresentationPartition moduli κ) (i : κ) :
              StackOver.Hom ((part.piece i).toStackOver moduli) Bover :=
            StackOver.Hom.mk' (((part.piece i).inclusionOver moduli).left.vcomp p) (fun T x => by
              exact (StackOver.Hom.str_app pOver T _).trans
                (StackOver.Hom.str_app ((part.piece i).inclusionOver moduli) T x))
          let pieceSquare {κ : Type} (part : ConePresentationPartition moduli κ) (i : κ) :
              ((((part.piece i).inclusionOver moduli).left ≫ p :
                ((part.piece i).toStackOver moduli).X.toSchPseudofunctor ⟶ B.toSchPseudofunctor)) ≅
              (pieceMap part i).left ≫ (𝟙 B : StackInGroupoids.Hom B B) :=
            (Bicategory.rightUnitor (((part.piece i).inclusionOver moduli).left ≫ p :
              ((part.piece i).toStackOver moduli).X.toSchPseudofunctor ⟶
                B.toSchPseudofunctor)).symm
          let pieceVirtualClass
              {κ : Type} [Fintype κ]
              (part : ConePresentationPartition moduli κ)
              (hP : ∀ i : κ, IsSeparatedDMFiniteType ((part.piece i).toStackOver moduli))
              (hPr : ∀ i : κ,
                IsProperMorphismDMStacks (hP i) hM_sep ((part.piece i).inclusionOver moduli))
              (r₁ r₀ : κ → ℕ)
              (potPiece : ∀ i : κ,
                RelativePerfectObstructionTheory (pieceMap part i).left (hP i).1 hBdim.1)
              (hCone : ∀ i : κ,
                BehrendFantechiConeWitness (E := potPiece i) (hP i) hBdim (pieceMap part i) (r₁ i) (r₀ i))
              (k : ℤ) : rationalChowGroup M k :=
            ∑ i : κ,
              chowProperPushforward ℂ k (hP i) hM_sep
                ((part.piece i).inclusionOver moduli) (hPr i)
                (if hk : baseDim + (r₀ i : ℤ) - (r₁ i : ℤ) = k then
                  cast (congrArg (rationalChowGroup ((part.piece i).toStackOver moduli).X) hk)
                    (behrendFantechiVirtualClass (hP i) hBdim
                      (pieceMap part i) (potPiece i) (hCone i))
                else 0)
          (∀ pot : RelativePerfectObstructionTheory p hM hB,
            IsStableMapPOT pot →
            ∃ (r₁ r₀ : ι → ℕ)
              (potPiece : ∀ i : ι,
                RelativePerfectObstructionTheory (pieceMap partition i).left (hPiece i).1 hBdim.1)
              (_hCone : ∀ i : ι,
                BehrendFantechiConeWitness (E := potPiece i) (hPiece i) hBdim (pieceMap partition i) (r₁ i) (r₀ i)),
              ∀ i : ι,
                Nonempty (pot.Pullback (potPiece i)
                  ((partition.piece i).inclusionOver moduli).left (𝟙 B)
                  (pieceSquare partition i)) ∧
                (Nonempty (GeometricPoint ((partition.piece i).toStackOver moduli).X) →
                  (r₀ i : ℤ) - (r₁ i : ℤ) = relRank)) ∧
          (∀ (κ : Type) [Fintype κ]
            (part : ConePresentationPartition moduli κ)
            (hP : ∀ i : κ, IsSeparatedDMFiniteType ((part.piece i).toStackOver moduli))
            (hPr : ∀ i : κ,
              IsProperMorphismDMStacks (hP i) hM_sep ((part.piece i).inclusionOver moduli))
            (pot : RelativePerfectObstructionTheory p hM hB)
            (_hpot : IsStableMapPOT pot)
            (r₁ r₀ : κ → ℕ)
            (potPiece : ∀ i : κ,
              RelativePerfectObstructionTheory (pieceMap part i).left (hP i).1 hBdim.1)
            (hCone : ∀ i : κ,
              BehrendFantechiConeWitness (E := potPiece i) (hP i) hBdim (pieceMap part i) (r₁ i) (r₀ i))
            (_hPull : ∀ i : κ,
              Nonempty (pot.Pullback (potPiece i)
                ((part.piece i).inclusionOver moduli).left (𝟙 B)
                (pieceSquare part i)))
            (k : ℤ),
            z k = pieceVirtualClass part hP hPr r₁ r₀ potPiece hCone k) ∧
          (∀ k : ℤ, k ≠ relRank + baseDim → z k = 0) ∧ tail) →
    ∃ (r₁ r₀ : ℕ) (G : RelativePerfectObstructionTheory p hM hB)
      (J : BehrendFantechiConeWitness (E := G) hM_sep hBdim pOver r₁ r₀),
      IsStableMapPOT G ∧
      baseDim + (r₀ : ℤ) - r₁ = relRank + baseDim ∧
      z (baseDim + (r₀ : ℤ) - r₁) = behrendFantechiVirtualClass hM_sep hBdim pOver G J ∧
      ∀ l, l ≠ baseDim + (r₀ : ℤ) - r₁ → z l = 0 := by
  intro M p Bover hM hB IsStableMapPOT hExtra
  obtain ⟨A, hPresA, eEA, hCommA⟩ := hExtra.1
  rcases hExtra.2 with ⟨ι, hFin, partition0, hPiece0, hProper0, hProps⟩
  obtain ⟨r₁s, r₀s, potPiece, hCone, hPieceProps⟩ :=
    hProps.1 A ⟨hPresA, eEA, hCommA⟩
  obtain ⟨r₁, r₀, E', hPresE', α, hαcomm, hRanksE', hDiffE'⟩ :=
    pot_hasRanks_stabilization_partition hM_sep hBdim pOver A
      partition0 hPiece0 r₁s r₀s potPiece
      (fun i => ⟨_, (hPieceProps i).1⟩)
      (fun i => (hCone i).geometry.ranks)
      relRank
      (fun i => (hPieceProps i).2)
  have hConeE' := RelativePerfectObstructionTheory.coneHypotheses_of_hasRanks
    hM_sep hBdim pOver E' hRanksE'
  obtain ⟨witness⟩ := relativeBehrendFantechiConePresentation hM_sep hBdim pOver E' hConeE'
  obtain ⟨partS,hPieceS,hjProper,EU,witnessU,hPullEU,hback⟩ :=
    bigJFixed_singleton_class hM_sep hBdim pOver E' hRanksE' witness
  let jS := (partS.piece PUnit.unit.{1}).inclusionOver moduli
  let pieceOver := (partS.piece PUnit.unit.{1}).toStackOver moduli
  let pieceMapT : StackOver.Hom pieceOver ⟨B, b⟩ :=
    StackOver.Hom.mk' (jS.left.vcomp pOver.left) (fun T x =>
      (StackOver.Hom.str_app pOver T _).trans (StackOver.Hom.str_app jS T x))
  have hstable : IsStableMapPOT E' := by
        refine ⟨hPresE'.trans hPresA, α ≪≫ eEA, ?_⟩
        have hcongr : ∀ {P Q R : RelativeDmCotangentPresentation pOver.left}
            {hX1 : IsDeligneMumford moduli.X}
            {hY1 hY2 : IsAlgebraicStack B}
            (h1 : P = Q) (h2 : Q = R),
            eqToHom (congrArg (fun P0 => P0.cotangentObject hX1 hY1) h1) ≫
              eqToHom (congrArg (fun P0 => P0.cotangentObject hX1 hY2) h2) =
            eqToHom (congrArg (fun P0 => P0.cotangentObject hX1 hY1) (h1.trans h2)) := by
          intro P Q R hX1 hY1 hY2 h1 h2
          cases h1
          cases h2
          simp
        refine Eq.trans (Category.assoc α.hom eEA.hom _) ?_
        refine Eq.trans (congrArg (α.hom ≫ ·) hCommA) ?_
        refine Eq.trans (Category.assoc α.hom A.morphism _).symm ?_
        refine Eq.trans
          (congrArg (· ≫ eqToHom (congrArg (fun P => P.cotangentObject hM hBdim.1) hPresA)) hαcomm) ?_
        refine Eq.trans (Category.assoc E'.morphism _ _) ?_
        exact congrArg (E'.morphism ≫ ·) (hcongr hPresE' hPresA)
  have hFormula := hProps.2.1 PUnit.{1} partS (fun _ => hPieceS) (fun _ => hjProper)
    E' hstable
    (fun _ => r₁) (fun _ => r₀) (fun _ => EU) (fun _ => witnessU) (fun _ => hPullEU)
    (baseDim + (r₀ : ℤ) - (r₁ : ℤ))
  have hZ : z (baseDim + (r₀ : ℤ) - (r₁ : ℤ)) =
      chowProperPushforward ℂ _ hPieceS hM_sep jS hjProper
        (behrendFantechiVirtualClass hPieceS hBdim pieceMapT EU witnessU) := by
    rw [hFormula]
    dsimp only
    simp
    rfl
  refine ⟨r₁,r₀,E',witness,hstable,by omega,hZ.trans hback,?_⟩
  intro l hl
  apply hProps.2.2.1 l
  intro heq
  apply hl
  omega

/-- On the given universal square, stabilize the chosen theory without changing
its trace data and compute the virtual family by the singleton partition. -/
theorem bigJFixed_central_slice (Y : SmoothProjectiveComplexVariety) (d : ℕ)
    [SmoothOfRelativeDimension d Y.structureMap] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (M : StackOver (Spec (CommRingCat.of ℂ))) (hm : IsSeparatedDMFiniteType M)
    {B C U : StackInGroupoids.{0}} (p : StackInGroupoids.Hom M.X B)
    (q : StackInGroupoids.Hom C B) (π : StackInGroupoids.Hom U M.X)
    (ρ : StackInGroupoids.Hom U C)
    (e : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := U.toSchPseudofunctor) (G := B.toSchPseudofunctor)) (π.vcomp p) (ρ.vcomp q))
    (lift : StackInGroupoids.Hom C (schemeStack (Spec (CommRingCat.of ℂ))) →
      StackInGroupoids.Hom U (schemeStack Y.scheme) → Prop)
    (z : RationalChowDegreeFamily M.X)
    (hData : IsVirtualFundamentalClassOnSlice Y d n β M p q π ρ e lift z) :
    ∃ D : StableMapRelativePOTData Y.structureMap ((n : ℤ) - 3) M p q π ρ e lift,
      let k : StackOver.Hom M ⟨B,D.b⟩ := StackOver.Hom.mk' p (fun T x =>
        (congrArg (fun f : StackInGroupoids.Hom M.X B =>
          (⟨B,D.b⟩ : StackOver (Spec (CommRingCat.of ℂ))).str ((f.app (.mk (Opposite.op T))).toFunctor.obj x))
          D.hpOver.symm).trans (StackOver.Hom.str_app D.pOver T x))
      ∃ (r₁ r₀ : ℕ) (J : BehrendFantechiConeWitness (E := D.pot) hm D.hB_dim k r₁ r₀),
        gwVirtualDimension Y n β = ((n : ℤ) - 3) + (r₀ : ℤ) - r₁ ∧
        z (((n : ℤ) - 3) + (r₀ : ℤ) - r₁) = behrendFantechiVirtualClass hm D.hB_dim k D.pot J ∧
        ∀ l, l ≠ ((n : ℤ) - 3) + (r₀ : ℤ) - r₁ → z l = 0 := by
  delta IsVirtualFundamentalClassOnSlice at hData
  rcases hData with
    ⟨hM, hSep, hFT, hU, hB, hC, h, b, F, eF, hp, hρ, tr, system, hc, hBdim, pOver, hpOver,
      htgt, hq, hpb, hnorm, htrace, hObs⟩
  let k : StackOver.Hom M ⟨B,b⟩ :=
    StackOver.Hom.mk' p (fun T x =>
      (congrArg (fun f : StackInGroupoids.Hom M.X B =>
        (⟨B,b⟩ : StackOver (Spec (CommRingCat.of ℂ))).str ((f.app (.mk (Opposite.op T))).toFunctor.obj x))
        hpOver.symm).trans (StackOver.Hom.str_app pOver T x))
  rcases hObs.2.2.2 with ⟨a, a', aS, hbc, hproj, hExtra⟩
  obtain ⟨r₁,r₀,E',witness,hstable,hdim,hvalue,hsupp⟩ :=
    bigJFixed_central_realize ⟨hM,hSep,hFT⟩ hBdim k
      ((d : ℤ) + (HodgeAtoms.tangentFirstChernClass Y.over d).2.2 β) z _ _ hExtra
  let D : StableMapRelativePOTData Y.structureMap ((n : ℤ) - 3) M p q π ρ e lift :=
    ⟨hM,hSep,hFT,hU,hB,hC,h,b,F,eF,hp,hρ,tr,system,hc,hBdim,k,rfl,a,a',aS,E',
      htgt,hq,hpb,hnorm,htrace,hObs.1,hObs.2.1,hObs.2.2.1,hbc,hproj,hstable⟩
  refine ⟨D,r₁,r₀,witness,?_,hvalue,hsupp⟩

  rw [gwVirtualDimension_eq Y d n β]
  omega

/-- Keep the stable-map relative theory and trace system on the universal
square when obtaining the single central virtual cycle. The stabilization
and singleton partition follow virtualClass_eq_behrendFantechi. -/
theorem bigJFixed_central_data (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let M := stableMapDMRealization Y n β
    let hM := stableMapDMRealization_dm Y n β
    stableMapUniversalSquareWith Y n β (some (fun {B _C} p q =>
      ∃ (b : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom B (schemeStack (Spec (CommRingCat.of ℂ))))
        (k : StackOver.Hom M ⟨B,b⟩) (_ : k.left = p)
        (D : StableMapRelativePOTData Y.structureMap ((n : ℤ) - 3) M k.left q
          (TauCeti.Stack.twoFiberProduct.fst k.left q) (TauCeti.Stack.twoFiberProduct.snd k.left q)
          (twoFibreProductComm k.left q)
          (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β k.left q h F))
        (_ : D.b = b)
        (hD : SmoothAlgebraicStackOfDimension (⟨B,b⟩ : StackOver (Spec (CommRingCat.of ℂ))) ((n : ℤ) - 3))
        (r₁ r₀ : ℕ) (J : BehrendFantechiConeWitness (E := D.pot) hM hD k r₁ r₀),
        virtualFundamentalClass Y n β (((n : ℤ) - 3) + (r₀ : ℤ) - r₁) =
          behrendFantechiVirtualClass hM hD k D.pot J ∧
        ∀ l, l ≠ ((n : ℤ) - 3) + (r₀ : ℤ) - r₁ → virtualFundamentalClass Y n β l = 0)) := by
  let hd := Smooth.exists_smoothOfRelativeDimension Y.structureMap
  let : SmoothOfRelativeDimension hd.choose Y.structureMap := hd.choose_spec
  have hspec : StableMapVirtualClassWithDegree.{0, 0} Y hd.choose n β
      (virtualFundamentalClass Y n β) :=
    (expectedDimensionAndChowDegree.{0, 0} Y hd.choose n β).choose_spec
  rw [StableMapVirtualClassWithDegree_eq] at hspec
  have pass {P Q : ∀ {B C : TauCeti.AlgebraicGeometry.StackInGroupoids.{0}},
      TauCeti.AlgebraicGeometry.StackInGroupoids.Hom (stableMapDMRealization Y n β).X B →
      TauCeti.AlgebraicGeometry.StackInGroupoids.Hom C B → Prop}
      (hs : stableMapUniversalSquareWith Y n β (some P))
      (hs' : ∀ {B C : TauCeti.AlgebraicGeometry.StackInGroupoids.{0}}
        (p : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
        (q : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom C B), P p q → Q p q) :
      stableMapUniversalSquareWith Y n β (some Q) :=
    (stableMapUniversalSquareWith_exists_extra_of_imp (Q := fun _ : Unit => @Q) hs
      (fun p q h => ⟨(), hs' p q h⟩)).choose_spec
  refine pass hspec fun {B C} p q h => ?_
  obtain ⟨D,r₁,r₀,J,_,hv,hs⟩ := bigJFixed_central_slice Y hd.choose n β _
    (stableMapDMRealization_dm Y n β) p q _ _ _ _ _ h
  let k : StackOver.Hom (stableMapDMRealization Y n β) ⟨B,D.b⟩ :=
    StackOver.Hom.mk' p (fun T x =>
      (congrArg (fun f : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B =>
        (⟨B,D.b⟩ : StackOver (Spec (CommRingCat.of ℂ))).str ((f.app (.mk (Opposite.op T))).toFunctor.obj x))
        D.hpOver.symm).trans (StackOver.Hom.str_app D.pOver T x))
  exact ⟨D.b,k,rfl,D,rfl,D.hB_dim,r₁,r₀,J,hv,hs⟩

end HodgeAtoms.Stack
