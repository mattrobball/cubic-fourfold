module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.kirwanMapX
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.kirwanMapX
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion.api
import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
import TauCeti.AlgebraicTopology.Cohomology.Point

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj DirectSum

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "W[" X "," I "]" => masterBlowup X I

/-- If the restriction of `v ∈ H^*_T(W; ℂ)` to the fixed component `X` is a multiple of `λ_X`,
then the base Kirwan map `κ_X` kills `v`. -/
theorem kirwanMapX_eq_zero_of_restriction_eq_lambda_mul
    (X : Over S) (I : X.left.IdealSheafData)
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : ModObj (Grp.X T) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W[X,I]
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X)
    let κX : BorelCohomologyRing (ComplexPoint W[X,I]) ℂ →ₗ[ℂ]
        OrdinaryCohomologyRing (ComplexPoint X) ℂ :=
      DirectSum.toModule ℂ ℕ _ fun d => (DirectSum.lof ℂ ℕ _ d).comp (kirwanMapX g d).hom
    ∀ (v : BorelCohomologyRing (ComplexPoint W[X,I]) ℂ)
      (a : BorelCohomologyRing (ComplexPoint X) ℂ),
      (masterBorelRestriction (R := ℂ) X I g v).1 = borelLambda (ComplexPoint X) ℂ * a →
      κX v = 0 := by
  dsimp only
  let : ModObj (Grp.X T) W[X,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let := complexPoint_continuousSMul W[X,I]
  let : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  let := trivialTorusAction_continuousSMul (ComplexPoint X)
  let κX : BorelCohomologyRing (ComplexPoint W[X,I]) ℂ →ₗ[ℂ]
      OrdinaryCohomologyRing (ComplexPoint X) ℂ :=
    DirectSum.toModule ℂ ℕ _ fun d => (DirectSum.lof ℂ ℕ _ d).comp (kirwanMapX g d).hom
  let setZero : BorelCohomologyRing (ComplexPoint X) ℂ →ₗ[ℂ]
      OrdinaryCohomologyRing (ComplexPoint X) ℂ :=
    DirectSum.toModule ℂ ℕ _ fun d =>
      (DirectSum.lof ℂ ℕ _ d).comp (setLambdaZero (ComplexPoint X) (fun _ _ => rfl) d).hom
  have hfac : ∀ u, κX u = setZero (masterBorelRestriction (R := ℂ) X I g u).1 := by
    intro u
    induction u using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy =>
      rw [map_add, map_add, Prod.fst_add, map_add, hx, hy]
    | of d x =>
      have hres := congrArg Prod.fst (masterBorelRestriction_apply (R := ℂ) X I g
        (DirectSum.of _ d x))
      dsimp only at hres
      have hpull := borelCohomologyRingPullback_apply_of (R := ℂ)
        (Point.continuousMap g.infinityComponent)
        (masterFixedInclusion_equivariant g (coprod.inl ≫ coprod.inl)
          (iF := g.infinityComponent) (by simp)) d x
      rw [hres, ← DirectSum.lof_eq_of ℂ, hpull]
      dsimp only [κX, setZero]
      rw [DirectSum.toModule_lof, DirectSum.toModule_lof]
      unfold kirwanMapX
      rfl
  have hkill : ∀ a : BorelCohomologyRing (ComplexPoint X) ℂ,
      setZero (borelLambda (ComplexPoint X) ℂ * a) = 0 := by
    let Y := ComplexPoint X
    let A : ℕ → Type := fun k => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)
    have hsetApp : ∀ (n : ℕ) (u : A n),
        setZero (DirectSum.of A n u) =
          DirectSum.lof ℂ ℕ _ n ((setLambdaZero Y (fun _ _ => rfl) n).hom u) := by
      intro n u
      dsimp only [setZero]
      rw [← DirectSum.lof_eq_of ℂ]
      exact DirectSum.toModule_lof ℂ n u
    intro a
    induction a using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => rw [mul_add, map_add, hx, hy, add_zero]
    | of q b =>
      let c1C :=
        (letI := ChartedSpace.secondCountable_of_sigmaCompact (Fin 2 → ℂ)
          (TauCeti.ComplexProjectiveSpace 2)
         letI := weightOneLineBundle_holomorphic 2
         let P2 : TopCat.{0} := TopCat.of (TauCeti.ComplexProjectiveSpace 2)
         let c1Z := (cochainModelComparison ℤ P2 2).hom
           (integralFirstChernClass 2 (TauCeti.ComplexProjectiveSpace 2)
             (weightOneLineBundle 2).Fiber)
         let c1ZLift := (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℤ P2).1 2).inv.hom c1Z
         let c1RLift := ((singularCoefficientChange (Int.castRingHom ℂ) P2).1.2 2).hom c1ZLift
         (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℂ P2).1 2).hom.hom c1RLift)
      let lam : A 2 :=
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (finiteModelProjectiveProjection Y 2)) 2).hom c1C
      have hlam : borelLambda Y ℂ = DirectSum.of A 2 lam := rfl
      rw [hlam, DirectSum.of_mul_of]
      rw [show GradedMonoid.GMul.mul lam b = borelCup ℂ Y 2 q lam b from
        borelCohomologyGRing_mul ℂ Y lam b]
      rw [borelCup_apply ℂ Y 2 q lam b]
      refine (hsetApp (2 + q) _).trans ?_
      let sec : ∀ n : ℕ, TopCat.of Y ⟶ borelApproximation Y n := fun n =>
        TopCat.ofHom
          { toFun := fun x => TauCeti.BalancedProduct.mk ℂˣ
              (E := Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ))
              ⟨Pi.single 0 1, by change Pi.single 0 1 ≠ (0 : Fin (n + 1) → ℂ); simp⟩ x
            continuous_toFun := continuous_quotient_mk'.comp
              (continuous_const.prodMk continuous_id) }
      suffices hzero :
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (sec (2 + q)) (2 + q)).hom
            (((borelApproximation Y (2 + q)).singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv
              (λ_ (ModuleCat.of ℂ ℂ)).hom 2 q (2 + q) rfl
              ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) Y 2 (2 + q) (Nat.le_add_right 2 q)).symm lam)
              ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) Y q (2 + q) (Nat.le_add_left q 2)).symm b))) = 0 by
        exact (congrArg (DirectSum.lof ℂ ℕ _ (2 + q)) hzero).trans (map_zero _)
      rw [← TopCat.singularCup_naturality (sec (2 + q)) ℂ (λ_ _).inv (λ_ _).hom 2 q (2 + q) rfl]
      have hsecComp : sec 2 ≫ finiteModelInclusion Y 2 (2 + q) (Nat.le_add_right 2 q) = sec (2 + q) := by
        ext x
        change finiteModelInclusion Y 2 (2 + q) (Nat.le_add_right 2 q)
            (TauCeti.BalancedProduct.mk ℂˣ _ x) = _
        rw [finiteModelInclusion_mk]
        congr 1
        apply Subtype.ext
        ext j
        dsimp only
        rw [Function.ExtendByZero.continuousLinearMap_apply]
        by_cases hj : j = 0
        · subst hj
          have h0 : (0 : Fin (2 + q + 1)) = Fin.castLE (by omega : 3 ≤ 2 + q + 1) (0 : Fin 3) := rfl
          rw [h0, (Fin.castLE_injective _).extend_apply]
          simp
        · have hj' : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
          by_cases hlt : (j : ℕ) < 3
          · have hcast : j = Fin.castLE (by omega : 3 ≤ 2 + q + 1) ⟨j.1, hlt⟩ := Fin.ext rfl
            rw [hcast, (Fin.castLE_injective _).extend_apply]
            simp [Fin.ext_iff, hj']
          · rw [Function.extend_apply']
            · simp [hj]
            · rintro ⟨i, hi⟩
              have := congrArg Fin.val hi
              dsimp at this
              omega
      have hlamPull :
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (sec (2 + q)) 2)
            ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) Y 2 (2 + q) (Nat.le_add_right 2 q)).symm lam) = 0 := by
        rw [← hsecComp, TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply]
        change (TopCat.singularCohomologyMap (sec 2) 2)
          ((TopCat.singularCohomologyMap (finiteModelInclusion Y 2 (2 + q) _) 2).hom
            ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) Y 2 (2 + q) (Nat.le_add_right 2 q)).symm lam)) = 0
        rw [← borelStabilityEquiv_apply, LinearEquiv.apply_symm_apply]
        let toPt : TopCat.of Y ⟶ TopCat.of PUnit := TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩
        let ptVal : TauCeti.ComplexProjectiveSpace 2 :=
          TauCeti.ComplexProjectiveSpace.mk 2
            ⟨WithLp.toLp 2 (Pi.single 0 (1 : ℂ) : Fin 3 → ℂ), by simp⟩
        let fromPt : TopCat.of PUnit ⟶ TopCat.of (TauCeti.ComplexProjectiveSpace 2) :=
          TopCat.ofHom ⟨fun _ => ptVal, continuous_const⟩
        have hconst : sec 2 ≫ TopCat.ofHom (finiteModelProjectiveProjection Y 2) = toPt ≫ fromPt := by
          ext x
          change TauCeti.ComplexProjectiveSpace.mk 2 _ = TauCeti.ComplexProjectiveSpace.mk 2 _
          congr 1
          apply Subtype.ext
          simp only [TauCeti.coe_normalizeToSphere_apply]
          simp [NormedSpace.normalize]
        change (TopCat.singularCohomologyMap (sec 2) 2)
          ((TopCat.singularCohomologyMap (TopCat.ofHom (finiteModelProjectiveProjection Y 2)) 2) c1C) = 0
        rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp]
        have hmap := congrArg (fun f => (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ)
          (k := ℂ) (M := ModuleCat.of ℂ ℂ) f 2) c1C) hconst
        refine hmap.trans ?_
        rw [TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply]
        have : Subsingleton ((TopCat.of PUnit).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) :=
          ModuleCat.subsingleton_of_isZero
            (TauCeti.isZero_singularCohomology_of_contractibleSpace (ModuleCat.of ℂ ℂ) ℂ
              (ModuleCat.of ℂ ℂ) (TopCat.of PUnit) (by omega : (2 : ℕ) ≠ 0))
        have hpt0 : (TopCat.singularCohomologyMap fromPt 2) c1C = 0 := Subsingleton.elim _ _
        rw [hpt0, map_zero]
      exact (congrArg (fun x =>
        ((TopCat.of Y).singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
          2 q (2 + q) rfl x) _) hlamPull).trans (by simp)
  intro v a hv
  rw [hfac v, hv, hkill a]

/-- The Kirwan map `κ_X` in degree `q` is pullback of singular cohomology along the
composite of the fibre inclusion `x ↦ [e₀, x]` (setting `λ = 0`) with the finite Borel
map induced by the infinity-component inclusion. -/
theorem kirwanMapX_hom_apply {X : Over S} {I : X.left.IdealSheafData}
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (q : ℕ) :
    letI : ModObj (Grp.X T) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W[X,I]
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X)
    ∀ (v : ↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) q))
      (hfix : ∀ (t : ℂˣ) (x : ComplexPoint X),
        Point.continuousMap g.infinityComponent (t • x) =
          t • Point.continuousMap g.infinityComponent x),
      (kirwanMapX g q).hom v =
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ)
          ((TopCat.ofHom
            { toFun := fun x => TauCeti.BalancedProduct.mk ℂˣ
                (E := ((Units.nonZeroSubMul ℂ (Fin (q + 1) → ℂ))))
                ⟨Pi.single 0 1, by
                  change Pi.single 0 1 ≠ (0 : Fin (q + 1) → ℂ); simp⟩ x
              continuous_toFun := continuous_quotient_mk'.comp
                (continuous_const.prodMk continuous_id) } :
              TopCat.of (ComplexPoint X) ⟶ borelApproximation (ComplexPoint X) q) ≫
            borelApproximationMap (Point.continuousMap g.infinityComponent) hfix q) q).hom v := by
  intro v hfix
  letI : ModObj (Grp.X T) W[X,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W[X,I]
  letI : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X)
  have hcomp := TopCat.singularCohomologyMap_comp (R := ModuleCat.of ℂ ℂ) (k := ℂ)
    (M := ModuleCat.of ℂ ℂ)
    (TopCat.ofHom
      { toFun := fun x => TauCeti.BalancedProduct.mk ℂˣ
          (E := ((Units.nonZeroSubMul ℂ (Fin (q + 1) → ℂ))))
          ⟨Pi.single 0 1, by
            change Pi.single 0 1 ≠ (0 : Fin (q + 1) → ℂ); simp⟩ x
        continuous_toFun := continuous_quotient_mk'.comp
          (continuous_const.prodMk continuous_id) } :
        TopCat.of (ComplexPoint X) ⟶ borelApproximation (ComplexPoint X) q)
    (borelApproximationMap (Point.continuousMap g.infinityComponent) hfix q) q
  rw [hcomp]
  unfold kirwanMapX borelRestriction setLambdaZero
  rfl

end HodgeAtoms
