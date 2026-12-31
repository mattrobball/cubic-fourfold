module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.thom_class
import HodgeAtoms.Nodes.«def».thom_class.oriented_local_generator_neg
import TauCeti.Topology.VectorBundle.Orientation.ThomClass
import HodgeAtoms.Nodes.def.thom_class.api
import TauCeti.CategoryTheory.Linear.Int

public section

open CategoryTheory Bundle Module

attribute [-instance] CategoryTheory.Linear.preadditiveIntLinear

namespace HodgeAtoms

/-- A model class that changes sign under orientation reversal gives both fibre identities. -/
private theorem thomClassOfModel_of_odd {B : Type} [TopologicalSpace B]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {E : B → Type} [TopologicalSpace (TotalSpace F E)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
    [∀ b, FiniteDimensional ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    {K : Type} [CommRing K] {R M : ModuleCat.{0} K} [Module.Projective K R]
    (p' : TauCeti.VectorBundleOrientation F E (Fin (finrank ℝ F)))
    (v' : (TauCeti.thomPair F E).singularCohomology R K M (finrank ℝ F))
    (g : Orientation ℝ F (Fin (finrank ℝ F)) →
      (TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularCohomology
        R K M (finrank ℝ F))
    (hg : ∀ w, g (-w) = -g w)
    (hchart' : ∀ (e : Trivialization F (π F E)) [e.IsLinear ℝ] (b : B) (hb : b ∈ e.baseSet),
      TopPair.singularCohomologyMap (TauCeti.fiberThomPairMap F E b) (finrank ℝ F) v' =
        TopPair.singularCohomologyMap
          ((e.continuousLinearEquivAt ℝ b hb).complZeroPairIso.hom) (finrank ℝ F)
          (g (e.mapOrientation (Fin (finrank ℝ F)) hb (p' b))))
    (w : Orientation ℝ F (Fin (finrank ℝ F)))
    (hn : Fintype.card (Fin (finrank ℝ F)) = finrank ℝ F) :
    v' = p'.thomClassOfModel hn w (g (w.reindex ℝ F (finCongr rfl))) := by
  rw [finCongr_refl, Orientation.reindex_refl, Equiv.refl_apply]
  refine TauCeti.VectorBundleOrientation.eq_thomClassOfModel_of_forall
    (K := K) (R' := R) (M' := M)
    p' (ω := w)
    (g := g w)
    fun e _ b hb => ⟨fun hω => ?_, fun hω => ?_⟩
  · have hf := hchart' e b hb
    rw [hω] at hf
    exact hf
  · have hf := hchart' e b hb
    rw [hω, hg, map_neg] at hf
    exact hf

/-- Orientation reversal in the module-linear structure of the model Thom class. -/
private theorem generator_neg_instLinear {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (c : F ≃L[ℝ] EuclideanSpace ℝ (Fin k)) (ω : Orientation ℝ F (Fin k)) :
    let g : Orientation ℝ F (Fin k) →
        (TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularCohomology
          (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) k := fun w => orientedLocalGenerator F k w c
    g (-ω) = -g ω := by
  let P := TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)
  let H (L : Linear ℤ (ModuleCat.{0} ℤ)) :=
    @TopPair.singularCohomology (ModuleCat.{0} ℤ) _ _ _ P (ModuleCat.of ℤ ℤ) ℤ
      Int.instCommRing.toRing L (ModuleCat.of ℤ ℤ) k
  have transport (L : Linear ℤ (ModuleCat.{0} ℤ))
      (x y : H L) (a b : H ModuleCat.instLinear) (h : x = -y) (hx : HEq x a) (hy : HEq y b) :
      a = -b := by
    obtain rfl : L = ModuleCat.instLinear := Subsingleton.elim _ _
    obtain rfl := eq_of_heq hx
    obtain rfl := eq_of_heq hy
    exact h
  exact transport Linear.preadditiveIntLinear _ _ _ _
    (orientedLocalGenerator_neg F k ω c) HEq.rfl HEq.rfl

/-- The chart formula for an integral class in degree `k` gives the oriented Thom class
after identifying `k` with the rank. Eliminate the degree equality before choosing a chart. -/
theorem exists_isOrientedThomClass_euler_eq_fibre {B : Type} [TopologicalSpace B]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {E : B → Type} [TopologicalSpace (TotalSpace F E)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
    [∀ b, FiniteDimensional ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    {k : ℕ} (q : k = finrank ℝ F)
    (p : TauCeti.VectorBundleOrientation F E (Fin k))
    (o : OrientedRealVectorBundle B F E (Fin (finrank ℝ F)))
    (ho : o.toVectorBundleOrientation = p.reindex (finCongr q))
    (v : (TauCeti.thomPair F E).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) k)
    (hchart : ∀ (e : Trivialization F (π F E)) [e.IsLinear ℝ] (b : B) (hb : b ∈ e.baseSet)
        (c : F ≃L[ℝ] EuclideanSpace ℝ (Fin k)),
      TopPair.singularCohomologyMap (TauCeti.fiberThomPairMap F E b) k v =
        @TopPair.singularCohomologyMap (ModuleCat.{0} ℤ) _ _ _
          (ModuleCat.of ℤ ℤ) ℤ Int.instCommRing.toRing ModuleCat.instLinear (ModuleCat.of ℤ ℤ)
          _ _ (e.continuousLinearEquivAt ℝ b hb).complZeroPairIso.hom k
          (orientedLocalGenerator F k (e.mapOrientation (Fin k) hb (p b)) c)) :
    IsOrientedThomClass o (q ▸ v) := by
  subst k
  simp only [finCongr_refl, TauCeti.VectorBundleOrientation.reindex_refl, Equiv.refl_apply] at ho
  subst p
  let c : F ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ F)) :=
    ContinuousLinearEquiv.ofFinrankEq (finrank_euclideanSpace_fin).symm
  refine IsOrientedThomClass.intro o v fun _ w hn => ?_
  exact thomClassOfModel_of_odd (K := ℤ) (R := ModuleCat.of ℤ ℤ) (M := ModuleCat.of ℤ ℤ)
    o.toVectorBundleOrientation v
    (fun ω => orientedLocalGenerator F (finrank ℝ F) ω c)
    (generator_neg_instLinear (finrank ℝ F) c)
    (fun e _ b hb => hchart e b hb c) w hn

end HodgeAtoms
