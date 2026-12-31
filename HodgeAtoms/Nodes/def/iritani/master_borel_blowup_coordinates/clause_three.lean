module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_blowup_coordinates.restriction_component
import HodgeAtoms.Nodes.«def».iritani.master_borel_blowup_coordinates.ker_eq_range

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "ρf[" X "," I "," g "]" => masterBorelRestriction (R := ℂ) X I g
local notation "pushXf[" X "," I "," r "," hr "," hcodim "," g "]" =>
  (masterBorelSupportGysin (R := ℂ) X I r hr hcodim g).2.1
local notation "pushZf[" X "," I "," r "," hr "," hcodim "," g "]" =>
  (masterBorelSupportGysin (R := ℂ) X I r hr hcodim g).2.2

/-- Clause 3 assembly: assuming surjectivity onto `X̃`, the degreewise finrank bound
for `W`, and finite-dimensionality of the Borel groups, a class restricting to zero
on `X̃` is a sum of the infinity and strict-transform Gysin images, by a degreewise
dimension count. -/
theorem masterBorelBlowupCoordinatesKernel
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let W := W[X,I]
    let Xt := Bl[X,I]
    let Z := Z[X,I]
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X)
    letI : MulAction ℂˣ (ComplexPoint Xt) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Xt))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Xt)
    letI : MulAction ℂˣ (ComplexPoint Z) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Z)
    let ρ := masterBorelRestriction (R := ℂ) X I g
    let push := masterBorelSupportGysin X I r hr hcodim g
    (Function.Surjective (fun f => (ρ f).2.2)) →
    (∀ k, Module.finrank ℂ (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) k) ≤
        Module.finrank ℂ (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Xt) k) +
        (if 2 ≤ k then
          Module.finrank ℂ (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint X) (k - 2))
         else 0) +
        (if 2 * r ≤ k then
          Module.finrank ℂ (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Z) (k - 2 * r))
         else 0)) →
    (∀ k, FiniteDimensional ℂ (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) k) ∧
        FiniteDimensional ℂ (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Xt) k) ∧
        FiniteDimensional ℂ (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint X) k) ∧
        FiniteDimensional ℂ (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Z) k)) →
    ∀ f, (ρ f).2.2 = 0 → ∃ a c, f = push.2.1 a + push.2.2 c := by
  letI : ModObj (Grp.X T) W[X,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W[X,I]
  letI : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X)
  letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
  letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
  dsimp only
  intro honto hdim hfin f hf
  classical
  have hXt : ∀ (t : ℂˣ) (xt : ComplexPoint Bl[X,I]),
      Point.continuousMap g.special (t • xt) = t • Point.continuousMap g.special xt :=
    masterFixedInclusion_equivariant g (coprod.inr ≫ coprod.inl)
      (iF := g.special) (by simp)
  have hcomp : ∀ (v : BorelCohomologyRing (ComplexPoint W[X,I]) ℂ) (k : ℕ),
      ((ρf[X,I,g] v).2.2) k =
        (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.special) hXt k).hom (v k) :=
    fun v k => masterBorelRestriction_special_component X I g v k
  obtain ⟨-, hs2, hs3, hs4, -, hs6, -, hs8⟩ :=
    masterBorelSupportRestrictions X I r hr hcodim g
  have h2 : ∀ a : BorelCohomologyRing (ComplexPoint X) ℂ, ((ρf[X,I,g] (pushXf[X,I,r,hr,hcodim,g] a)).2.2) = 0 := hs2
  have h3 : ∀ c : BorelCohomologyRing (ComplexPoint Z[X,I]) ℂ, ((ρf[X,I,g] (pushZf[X,I,r,hr,hcodim,g] c)).2.2) = 0 := hs3
  have h4 : ∀ a : BorelCohomologyRing (ComplexPoint X) ℂ, ((ρf[X,I,g] (pushXf[X,I,r,hr,hcodim,g] a)).2.1) = 0 := hs4
  have h6 : ∀ a : BorelCohomologyRing (ComplexPoint X) ℂ,
      ((ρf[X,I,g] (pushXf[X,I,r,hr,hcodim,g] a)).1) = -borelLambda (ComplexPoint X) ℂ * a := hs6
  have hinjlam : Function.Injective
      (fun x : BorelCohomologyRing (ComplexPoint X) ℂ => -borelLambda (ComplexPoint X) ℂ * x) :=
    hs8
  let e : BorelCohomologyRing (ComplexPoint Z[X,I]) ℂ :=
    ∑ a : Fin (r + 1), ordinaryToBorelCohomology (ComplexPoint Z[X,I]) (fun _ _ => rfl)
      ((masterNormalChernClasses_exists_unique X I r hr hcodim g).exists.choose a) *
        (-borelLambda (ComplexPoint Z[X,I]) ℂ) ^ (r - a.val)
  obtain ⟨-, -, -, -, hs5, -, hs7, -⟩ := masterBorelSupportRestrictions X I r hr hcodim g
  have h5 : ∀ c : BorelCohomologyRing (ComplexPoint Z[X,I]) ℂ,
      ((ρf[X,I,g] (pushZf[X,I,r,hr,hcodim,g] c)).2.1) = e * c := hs5
  have hinje : Function.Injective
      (fun x : BorelCohomologyRing (ComplexPoint Z[X,I]) ℂ => e * x) := hs7
  have hcast : ∀ (β : ℕ → Type) [∀ i, AddCommMonoid (β i)] [∀ i, Module ℂ (β i)]
      (m n : ℕ) (h : m = n) (x : β m),
      DirectSum.lof ℂ ℕ β m x = DirectSum.lof ℂ ℕ β n (cast (congrArg β h) x) :=
    fun β _ _ m n h x => by cases h; rfl
  have hcastW : ∀ (m n : ℕ) (h : m = n)
      (x : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) m),
      DirectSum.lof ℂ ℕ (fun i => ↥(borelCohomology (ModuleCat.of ℂ ℂ)
          (ComplexPoint W[X,I]) i)) m x =
        DirectSum.lof ℂ ℕ (fun i => ↥(borelCohomology (ModuleCat.of ℂ ℂ)
          (ComplexPoint W[X,I]) i)) n
        (cast (congrArg (fun i => ↥(borelCohomology (ModuleCat.of ℂ ℂ)
          (ComplexPoint W[X,I]) i)) h) x) :=
    fun m n h x => hcast (fun i => ↥(borelCohomology (ModuleCat.of ℂ ℂ)
      (ComplexPoint W[X,I]) i)) _ _ h x
  have hsurj : ∀ k, Function.Surjective
      (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.special) hXt k).hom := by
    intro k ξ'
    obtain ⟨f0, hf0⟩ := honto (DirectSum.lof ℂ ℕ _ k ξ')
    dsimp only at hf0
    exact ⟨f0 k, by rw [← hcomp f0 k, hf0]; simp [DirectSum.lof_eq_of]⟩
  have hdeg : ∀ (k : ℕ) (ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) k),
      (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.special) hXt k).hom ξ = 0 →
      ∃ a c, DirectSum.lof ℂ ℕ _ k ξ = pushXf[X,I,r,hr,hcodim,g] a + pushZf[X,I,r,hr,hcodim,g] c := by
    intro k ξ hξ0
    haveI := (hfin k).1
    haveI := (hfin k).2.1
    haveI := (hfin (k - 2)).2.2.1
    haveI := (hfin (k - 2 * r)).2.2.2
    by_cases hk2r : 2 * r ≤ k
    · -- product case: both supports contribute in degree k
      let jk : (↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint X) (k - 2)) ×
            ↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Z[X,I]) (k - 2 * r))) →ₗ[ℂ]
          ↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) k) :=
        (DirectSum.component ℂ ℕ _ k).comp
          ((pushXf[X,I,r,hr,hcodim,g].comp ((DirectSum.lof ℂ ℕ _ (k - 2)).comp (LinearMap.fst ℂ _ _))) +
           (pushZf[X,I,r,hr,hcodim,g].comp ((DirectSum.lof ℂ ℕ _ (k - 2 * r)).comp (LinearMap.snd ℂ _ _))))
      have hjkdef : ∀ (a : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint X) (k - 2))
          (c : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Z[X,I]) (k - 2 * r)),
          jk (a, c) = ((pushXf[X,I,r,hr,hcodim,g] (DirectSum.lof ℂ ℕ _ (k - 2) a) +
            pushZf[X,I,r,hr,hcodim,g] (DirectSum.lof ℂ ℕ _ (k - 2 * r) c)) k) := fun a c => rfl
      have hgrad : ∀ (a : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint X) (k - 2))
          (c : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Z[X,I]) (k - 2 * r)),
          ∃ ξ1 ξ2, pushXf[X,I,r,hr,hcodim,g] (DirectSum.lof ℂ ℕ _ (k - 2) a) = DirectSum.lof ℂ ℕ _ k ξ1 ∧
            pushZf[X,I,r,hr,hcodim,g] (DirectSum.lof ℂ ℕ _ (k - 2 * r) c) = DirectSum.lof ℂ ℕ _ k ξ2 := by
        intro a c
        obtain ⟨ξ1, h1⟩ := masterBorelSupportGysin_snd_fst_lof X I r hr hcodim g (k - 2) a
        obtain ⟨ξ2, h2⟩ := masterBorelSupportGysin_snd_snd_lof X I r hr hcodim g (k - 2 * r) c
        refine ⟨cast (congrArg (fun i => ↥(borelCohomology (ModuleCat.of ℂ ℂ)
            (ComplexPoint W[X,I]) i)) (show (k - 2) + 2 = k by omega)) ξ1,
          cast (congrArg (fun i => ↥(borelCohomology (ModuleCat.of ℂ ℂ)
            (ComplexPoint W[X,I]) i)) (show (k - 2 * r) + 2 * r = k by omega)) ξ2, ?_, ?_⟩
        · rw [h1, hcastW _ _ (show (k - 2) + 2 = k by omega) ξ1]
        · rw [h2, hcastW _ _ (show (k - 2 * r) + 2 * r = k by omega) ξ2]
      have hjk : Function.Injective jk := by
        rw [injective_iff_map_eq_zero]
        rintro ⟨a, c⟩ h0
        obtain ⟨ξ1, ξ2, h1, h2⟩ := hgrad a c
        have hsum : pushXf[X,I,r,hr,hcodim,g] (DirectSum.lof ℂ ℕ _ (k - 2) a) +
            pushZf[X,I,r,hr,hcodim,g] (DirectSum.lof ℂ ℕ _ (k - 2 * r) c) = 0 := by
          rw [hjkdef a c, h1, h2, DFinsupp.add_apply, DirectSum.lof_eq_of,
            DirectSum.of_eq_same, DirectSum.lof_eq_of, DirectSum.of_eq_same] at h0
          rw [h1, h2, ← map_add, h0, map_zero]
        have hρ0 : ρf[X,I,g] (pushXf[X,I,r,hr,hcodim,g] (DirectSum.lof ℂ ℕ _ (k - 2) a) +
            pushZf[X,I,r,hr,hcodim,g] (DirectSum.lof ℂ ℕ _ (k - 2 * r) c)) = 0 := by
          rw [hsum]; exact map_zero _
        have hZ := congrArg (fun x => x.2.1) hρ0
        rw [map_add] at hZ
        change ((ρf[X,I,g] (pushXf[X,I,r,hr,hcodim,g] (DirectSum.lof ℂ ℕ _ (k - 2) a))).2.1 +
          (ρf[X,I,g] (pushZf[X,I,r,hr,hcodim,g] (DirectSum.lof ℂ ℕ _ (k - 2 * r) c))).2.1) = 0 at hZ
        rw [h4 _, h5 _] at hZ
        have hc0 : DirectSum.lof ℂ ℕ _ (k - 2 * r) c = 0 := hinje (by simpa using hZ)
        have hX1 := congrArg (fun x => x.1) hρ0
        rw [map_add] at hX1
        change ((ρf[X,I,g] (pushXf[X,I,r,hr,hcodim,g] (DirectSum.lof ℂ ℕ _ (k - 2) a))).1 +
          (ρf[X,I,g] (pushZf[X,I,r,hr,hcodim,g] (DirectSum.lof ℂ ℕ _ (k - 2 * r) c))).1) = 0 at hX1
        rw [h6 _, hc0] at hX1
        simp only [map_zero, Prod.fst_zero, add_zero] at hX1
        have ha0 : DirectSum.lof ℂ ℕ _ (k - 2) a = 0 := hinjlam (by simpa using hX1)
        have ha00 : a = 0 := by
          simpa [DirectSum.lof_eq_of] using
            congrArg (fun v : BorelCohomologyRing (ComplexPoint X) ℂ => v (k - 2)) ha0
        have hc00 : c = 0 := by
          simpa [DirectSum.lof_eq_of] using
            congrArg (fun v : BorelCohomologyRing (ComplexPoint Z[X,I]) ℂ => v (k - 2 * r)) hc0
        exact Prod.ext ha00 hc00
      have hrj : ∀ p, (borelRestriction (ModuleCat.of ℂ ℂ)
          (Point.continuousMap g.special) hXt k).hom (jk p) = 0 := by
        rintro ⟨a, c⟩
        rw [hjkdef a c, ← hcomp _ k, map_add]
        change ((ρf[X,I,g] (pushXf[X,I,r,hr,hcodim,g] (DirectSum.lof ℂ ℕ _ (k - 2) a))).2.2 +
          (ρf[X,I,g] (pushZf[X,I,r,hr,hcodim,g] (DirectSum.lof ℂ ℕ _ (k - 2 * r) c))).2.2) k = 0
        rw [DFinsupp.add_apply, h2 _, h3 _]
        simp
      have hdimk := hdim k
      rw [if_pos (by omega), if_pos hk2r] at hdimk
      have hker := ker_eq_range_of_surjective_injective_finrank_le
        (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.special) hXt k).hom
        (hsurj k) jk hjk hrj
          (hdimk.trans (by rw [Module.finrank_prod, add_assoc]))
      have hmem : ξ ∈ LinearMap.ker
          (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.special) hXt k).hom :=
        LinearMap.mem_ker.mpr hξ0
      rw [hker] at hmem
      obtain ⟨⟨a, c⟩, hac⟩ := hmem
      obtain ⟨ξ1, ξ2, h1, h2⟩ := hgrad a c
      refine ⟨DirectSum.lof ℂ ℕ _ (k - 2) a, DirectSum.lof ℂ ℕ _ (k - 2 * r) c, ?_⟩
      rw [h1, h2, ← map_add, ← hac, hjkdef a c, h1, h2]
      congr 1
      rw [DFinsupp.add_apply, DirectSum.lof_eq_of, DirectSum.of_eq_same,
        DirectSum.lof_eq_of, DirectSum.of_eq_same]
    · by_cases hk1 : 2 ≤ k
      · -- middle case: only the infinity support contributes in degree k
        let jk : ↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint X) (k - 2)) →ₗ[ℂ]
            ↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) k) :=
          (DirectSum.component ℂ ℕ _ k).comp
            (pushXf[X,I,r,hr,hcodim,g].comp (DirectSum.lof ℂ ℕ _ (k - 2)))
        have hjkdef : ∀ (a : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint X) (k - 2)),
            jk a = ((pushXf[X,I,r,hr,hcodim,g] (DirectSum.lof ℂ ℕ _ (k - 2) a)) k) := fun a => rfl
        have hgrad1 : ∀ (a : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint X) (k - 2)),
            ∃ ξ1, pushXf[X,I,r,hr,hcodim,g] (DirectSum.lof ℂ ℕ _ (k - 2) a) =
              DirectSum.lof ℂ ℕ _ k ξ1 := by
          intro a
          obtain ⟨ξ1, h1⟩ := masterBorelSupportGysin_snd_fst_lof X I r hr hcodim g (k - 2) a
          exact ⟨cast (congrArg (fun i => ↥(borelCohomology (ModuleCat.of ℂ ℂ)
              (ComplexPoint W[X,I]) i)) (show (k - 2) + 2 = k by omega)) ξ1,
            by rw [h1, hcastW _ _ (show (k - 2) + 2 = k by omega) ξ1]⟩
        have hjk : Function.Injective jk := by
          rw [injective_iff_map_eq_zero]
          intro a h0
          obtain ⟨ξ1, h1⟩ := hgrad1 a
          have hsum : pushXf[X,I,r,hr,hcodim,g] (DirectSum.lof ℂ ℕ _ (k - 2) a) = 0 := by
            rw [hjkdef a, h1, DirectSum.lof_eq_of, DirectSum.of_eq_same] at h0
            rw [h1, h0, map_zero]
          have hρ1 := congrArg (fun x => (ρf[X,I,g] x).1) hsum
          rw [h6 _] at hρ1
          simp only [map_zero, Prod.fst_zero] at hρ1
          have ha0 : DirectSum.lof ℂ ℕ _ (k - 2) a = 0 := hinjlam (by simpa using hρ1)
          simpa [DirectSum.lof_eq_of] using
            congrArg (fun v : BorelCohomologyRing (ComplexPoint X) ℂ => v (k - 2)) ha0
        have hrj : ∀ a, (borelRestriction (ModuleCat.of ℂ ℂ)
            (Point.continuousMap g.special) hXt k).hom (jk a) = 0 := by
          intro a
          rw [hjkdef a, ← hcomp _ k, h2 _]
          rfl
        have hdimk := hdim k
        rw [if_pos hk1, if_neg hk2r] at hdimk
        have hker := ker_eq_range_of_surjective_injective_finrank_le
          (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.special) hXt k).hom
          (hsurj k) jk hjk hrj (by simpa using hdimk)
        have hmem : ξ ∈ LinearMap.ker
            (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.special) hXt k).hom :=
          LinearMap.mem_ker.mpr hξ0
        rw [hker] at hmem
        obtain ⟨a, hac⟩ := hmem
        obtain ⟨ξ1, h1⟩ := hgrad1 a
        refine ⟨DirectSum.lof ℂ ℕ _ (k - 2) a, 0, ?_⟩
        rw [h1, ← hac, hjkdef a, h1]
        simp only [map_zero, add_zero]
        congr 1
        rw [DirectSum.lof_eq_of, DirectSum.of_eq_same]
      · -- small case: the kernel in degree k is zero by the dimension bound
        let jk : ↥(⊥ : Submodule ℂ
            ↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) k)) →ₗ[ℂ]
            ↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) k) :=
          (⊥ : Submodule ℂ ↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) k)).subtype
        have hjk : Function.Injective jk := by
          rw [injective_iff_map_eq_zero]
          intro b hb
          exact Subtype.ext (Iff.mp (Submodule.mem_bot (R := ℂ)) b.2)
        have hrj : ∀ b, (borelRestriction (ModuleCat.of ℂ ℂ)
            (Point.continuousMap g.special) hXt k).hom (jk b) = 0 := by
          intro b
          have hb0 : jk b = 0 := Iff.mp (Submodule.mem_bot (R := ℂ)) b.2
          rw [hb0]; exact map_zero _
        have hdimk := hdim k
        rw [if_neg hk1, if_neg (by omega : ¬ 2 * r ≤ k)] at hdimk
        have hker := ker_eq_range_of_surjective_injective_finrank_le
          (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.special) hXt k).hom
          (hsurj k) jk hjk hrj (by simpa [finrank_bot] using hdimk)
        have hmem : ξ ∈ LinearMap.ker
            (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.special) hXt k).hom :=
          LinearMap.mem_ker.mpr hξ0
        rw [hker] at hmem
        obtain ⟨b, hb⟩ := hmem
        have hb0 : jk b = 0 := Iff.mp (Submodule.mem_bot (R := ℂ)) b.2
        have hξ00 : ξ = 0 := by rw [← hb, hb0]
        refine ⟨0, 0, ?_⟩
        rw [hξ00]
        simp
  let L : (BorelCohomologyRing (ComplexPoint X) ℂ ×
        BorelCohomologyRing (ComplexPoint Z[X,I]) ℂ) →ₗ[ℂ]
      BorelCohomologyRing (ComplexPoint W[X,I]) ℂ :=
    (pushXf[X,I,r,hr,hcodim,g].comp (LinearMap.fst ℂ _ _)) + (pushZf[X,I,r,hr,hcodim,g].comp (LinearMap.snd ℂ _ _))
  have hfmem : f ∈ LinearMap.range L := by
    rw [← DirectSum.sum_support_of f]
    apply sum_mem
    intro i _
    have hi0 : (borelRestriction (ModuleCat.of ℂ ℂ)
        (Point.continuousMap g.special) hXt i).hom (f i) = 0 := by
      rw [← hcomp f i, hf]
      rfl
    obtain ⟨a, c, hac⟩ := hdeg i (f i) hi0
    refine ⟨(a, c), ?_⟩
    rw [DirectSum.lof_eq_of] at hac
    exact hac.symm
  obtain ⟨⟨a, c⟩, hac⟩ := hfmem
  exact ⟨a, c, hac.symm⟩

end HodgeAtoms
