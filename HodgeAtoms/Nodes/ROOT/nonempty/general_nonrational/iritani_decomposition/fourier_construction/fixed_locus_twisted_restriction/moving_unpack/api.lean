module

public import HodgeAtoms.Nodes.Concepts.coherent_fixed_component_contribution.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_arrow.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_factor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_sequence
public import HodgeAtoms.Nodes.Concepts.is_moving_euler_correction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_correction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_correction
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_cancel.api
import all HodgeAtoms.Nodes.Concepts.restricted_moving_euler_correction
import all HodgeAtoms.Nodes.Concepts.is_moving_euler_correction
import all HodgeAtoms.Nodes.Concepts.moving_weight_euler_ratio
import all HodgeAtoms.Nodes.Concepts.moving_weight_euler_cap
public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "T(" k "," r ")" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))

/-- For a specified restricted descent the normal sequence identifies the Euler ratio. -/
theorem bigJFixed_presentation_cap
    (F : FppfSliceStack (Spec (CommRingCat.of ℂ))) (hF : IsSeparatedDMFiniteType (OnBase F))
    (D : SmoothProjectiveComplexVariety) {Y : Over (Spec (CommRingCat.of ℂ))} (i : D.over ⟶ Y)
    {Wt : Finset ℤ} (V : Wt → FiniteLocallyFreeSheaf D.scheme)
    (χ : ULift.{0} (Fin 1) →₀ ℤ)
    (f : StackInGroupoids.Hom (OnBase F).X (schemeStack Y.left))
    (K : DerivedCategory (DifferentialStackModules (OnBase F).X))
    (y x : LocalizedEquivariantChow (trivialEquivariantDMStack F hF 1)) :
    let S := Spec (CommRingCat.of ℂ)
    let Z := OnBase F
    let G := splitTorusOver S (ULift.{0} (Fin 1))
    let actF := trivialDmStackGroupAction G F
    let hGZ := groupSchemeActionProduct_isDeligneMumford G Z hF.1
    let hGGZ := groupSchemeActionTriple_isDeligneMumford G Z hF.1
    ∀ desc : EquivariantActionGroupoidDescent S G.X hF.1 actF K
      hGZ (smallEtaleHasDerivedCategory _) hGGZ (smallEtaleHasDerivedCategory _),
    bigJFixedMovingPresentation F hF D i V χ f K desc →
    ∀ (d : _) (hd : IsTorsorQuotientCoconeEvaluation (𝟙 T(ℂ,1)) F F
        (trivialCoherentAction (yonedaGrp.obj T(ℂ,1)) F.val) (𝟙 _) d),
    RestrictedMovingEulerCorrection 1 F hF K desc (trivialEquivariantDMStack F hF 1)
      (trivialActionQuotientProjection T(ℂ,1) F d hd).left y x →
    bigJFixedNormalCap D i V F hF χ x y f := by
  dsimp only
  intro desc he d hd h
  unfold RestrictedMovingEulerCorrection at h
  obtain ⟨P,hP⟩ := h
  unfold IsMovingEulerCorrection at hP
  obtain ⟨hz,hP⟩ := hP
  unfold MovingWeightEulerRatio at hP
  obtain ⟨N₁,N₀,hcap⟩ := hP
  unfold bigJFixedMovingPresentation at he
  obtain ⟨w,hw,hwf,C,hC,hs⟩ := he d hd P hz N₁ N₀
  obtain ⟨-, -, t, hy, hx⟩ := hcap
  refine ⟨w,hw,hwf,d,hd,C,hC,?_⟩
  rw [← hy, ← hx]
  exact bigJFixed_moving_cancel (trivialEquivariantDMStack F hF 1)
    (trivialActionQuotientProjection T(ℂ,1) F d hd).left ((Finset.univ : Finset Wt).sort (· ≤ ·))
    C (fun j => (V j).rank (genericPoint D.scheme)) (fun j => (j : ℤ) • χ)
    N₀.characters N₁.characters N₀.bundle N₁.bundle N₀.rank N₁.rank N₀.hasRank N₁.hasRank hs t

/-- Extract the actual descent and the Euler correction on its two-term
presentation, retaining any property proved for all coherent restrictions. -/
theorem bigJFixed_moving_unpack {k : Type} [Field k] (r : ℕ)
    (F : FppfSliceStack (Spec (CommRingCat.of k))) (hF : IsSeparatedDMFiniteType (OnBase F))
    (X : FppfSliceStack (Spec (CommRingCat.of k)))
    (hX : IsDeligneMumford (OnBase X).X)
    (A_coh : CoherentGroupPresheafAction (yonedaGrp.obj (T(k,r))) X.val)
    (actStrict : StrictSliceGroupAction (T(k,r)) X.val)
    (act : DmStackGroupAction (G := (T(k,r)).X) (OnBase X).X (OnBase X).toBase)
    (hTX : IsDeligneMumford (groupSchemeActionProduct (T(k,r)).X (OnBase X)).X)
    (α : (trivialCoherentAction (yonedaGrp.obj (T(k,r))) F.val).action ⟶ A_coh.action)
    {K : DerivedCategory (DifferentialStackModules (OnBase X).X)}
    (δ : _)
    (pred : ∀ K' : DerivedCategory (DifferentialStackModules (OnBase F).X),
      let S := Spec (CommRingCat.of k)
      let G := splitTorusOver S (ULift.{0} (Fin r))
      EquivariantActionGroupoidDescent S G.X hF.1 (trivialDmStackGroupAction G F) K'
        (groupSchemeActionProduct_isDeligneMumford G (OnBase F) hF.1) (smallEtaleHasDerivedCategory _)
        (groupSchemeActionTriple_isDeligneMumford G (OnBase F) hF.1) (smallEtaleHasDerivedCategory _) → Prop)
    (y x : LocalizedEquivariantChow (trivialEquivariantDMStack F hF r))
    (h : bigJFixedMovingCorrection r F hF X hX A_coh actStrict act hTX α (K := K) δ y x)
    (he : bigJFixedMovingData r F hF X hX A_coh actStrict act hTX α (K := K) δ pred) :
    let S := Spec (CommRingCat.of k)
    let G := splitTorusOver S (ULift.{0} (Fin r))
    let T := T(k,r)
    ∃ (K' : DerivedCategory (DifferentialStackModules (OnBase F).X))
      (desc : EquivariantActionGroupoidDescent S G.X hF.1 (trivialDmStackGroupAction G F) K'
        (groupSchemeActionProduct_isDeligneMumford G (OnBase F) hF.1) (smallEtaleHasDerivedCategory _)
        (groupSchemeActionTriple_isDeligneMumford G (OnBase F) hF.1) (smallEtaleHasDerivedCategory _)),
      pred K' desc ∧ ∃ (d : _) (hd : IsTorsorQuotientCoconeEvaluation (𝟙 T) F F
        (trivialCoherentAction (yonedaGrp.obj T) F.val) (𝟙 _) d),
      RestrictedMovingEulerCorrection r F hF K' desc (trivialEquivariantDMStack F hF r)
        (trivialActionQuotientProjection T F d hd).left y x := by
  obtain ⟨θ,hθ,desc,hdesc,hc⟩ := h
  exact ⟨_,desc,he θ hθ desc hdesc,hc⟩

end HodgeAtoms
