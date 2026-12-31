module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.unit_stage
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback_comp
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback.section.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.unitTorusBorelMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.ordinary_pullback_id

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

/-- A lift of a one-parameter subgroup through a torus endomorphism computes
restriction on any stage admitting an equivariant map of free loci. -/
theorem torusBorelOneParameterRestriction_stage
    (Y Z : Type) [TopologicalSpace Y] [TopologicalSpace Z]
    [MulAction (Bool → ℂˣ) Y] [ContinuousSMul (Bool → ℂˣ) Y]
    [MulAction (Bool → ℂˣ) Z] [ContinuousSMul (Bool → ℂˣ) Z]
    (a b i j : ℤ) (ψ : (Bool → ℂˣ) →* (Bool → ℂˣ)) (hψ : Continuous ψ)
    (hc : ψ.comp (loopCocharacter i j) = loopCocharacter a b)
    (f : C(Y, Z)) (hf : ∀ t y, f (t • y) = ψ t • f y)
    (l : C(Z, Y)) (hl : ∀ (t : ℂˣ) z, l (loopCocharacter a b t • z) = loopCocharacter i j t • l z)
    (hinv : ∀ z, f (l z) = z)
    (s : ℕ) (e : C(TorusVectors Unit s, TorusVectors Bool s))
    (he : ∀ (t : Unit → ℂˣ) v, e (t • v) = loopCocharacter i j (t ()) • e v)
    (x : torusBorelCohomology Bool Z) :
    letI := loopCocharacterAction a b Z
    letI := loopCocharacterAction_continuousSMul a b Z
    ∀ g : borelApproximation Z s ⟶ torusBorelApproximation Bool Y s,
      (∀ (v : TorusVectors Unit s) (z : Z),
        g.hom (TauCeti.BalancedProduct.mk ℂˣ (v ()) z) =
          TauCeti.BalancedProduct.mk (Bool → ℂˣ) (e v) (l z)) →
      ordinaryCohomologyPullback ℂ g.hom ((torusBorelPullback ψ hψ f hf x).val s) =
        borelStageRestriction Z s (torusBorelOneParameterRestriction a b Z x) := by
  let := loopCocharacterAction a b Z
  let := loopCocharacterAction_continuousSMul a b Z
  let := unitTorusAction Z
  let : ContinuousSMul (Unit → ℂˣ) Z :=
    ⟨((continuous_apply ()).comp continuous_fst).smul continuous_snd⟩
  intro g hg
  let φ := (loopCocharacter i j).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ())
  have hφ : Continuous φ := (loopCocharacter_continuous i j).comp (continuous_apply ())
  have h₁ : ∀ (t : Unit → ℂˣ) z, l (t • z) = φ t • l z := fun t z => hl (t ()) z
  have h₂ : ∀ (t : Unit → ℂˣ) z, f (l (t • z)) = (ψ.comp φ) t • f (l z) :=
    fun t z => by rw [h₁, hf]; rfl
  let F := (unitTorusBorelComparison_existsUnique Z).choose
  have hF : F (torusBorelOneParameterRestriction a b Z x) =
      torusBorelPullback φ hφ l h₁ (torusBorelPullback ψ hψ f hf x) := by
    rw [torusBorelOneParameterRestriction_apply]
    have hcomp := DFunLike.congr_fun (torusBorelPullback_comp φ hφ ψ hψ l h₁ f hf h₂) x
    refine (F.apply_symm_apply _).trans (Eq.trans ?_ hcomp)
    have eqφ : ψ.comp φ = (loopCocharacter a b).comp
        (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()) :=
      DFunLike.ext _ _ fun t => DFunLike.congr_fun hc (t ())
    have eqf : f.comp l = ContinuousMap.id Z := ContinuousMap.ext hinv
    congr 2 <;> first | exact eqφ.symm | exact eqf.symm
  have sq : unitTorusBorelMap Z s ≫ g = torusBorelDescend φ e he l h₁ := by
    ext p
    induction p using TauCeti.BalancedProduct.ind with
    | h v z =>
      change g.hom ((unitTorusBorelMap Z s).hom _) = _
      rw [unitTorusBorelMap_mk]
      exact (hg v z).trans (torusBorelDescend_mk φ e he l h₁ v z).symm
  have h := congrArg (fun u : torusBorelCohomology Unit Z => u.val s) hF.symm
  dsimp only [F] at h
  rw [torusBorelPullback_val_of_vectorMap φ hφ l h₁ s e he, ← sq,
    ordinaryCohomologyPullback_comp_stage, unitTorusBorelComparison_stage] at h
  have cancel (A B : TopCat) (u : A ⟶ B) [IsIso u] (x y : OrdinaryCohomologyRing B ℂ)
      (h : ordinaryCohomologyPullback ℂ u.hom x = ordinaryCohomologyPullback ℂ u.hom y) :
      x = y := by
    have hh := congrArg (ordinaryCohomologyPullback ℂ (inv u).hom) h
    rw [← ordinaryCohomologyPullback_comp_stage, ← ordinaryCohomologyPullback_comp_stage,
      IsIso.inv_hom_id] at hh
    exact (ordinaryCohomologyPullback_id B x).symm.trans (hh.trans (ordinaryCohomologyPullback_id B y))
  let := isIso_unitTorusBorelMap Z s
  exact cancel _ _ (unitTorusBorelMap Z s) _ _ h

end HodgeAtoms
