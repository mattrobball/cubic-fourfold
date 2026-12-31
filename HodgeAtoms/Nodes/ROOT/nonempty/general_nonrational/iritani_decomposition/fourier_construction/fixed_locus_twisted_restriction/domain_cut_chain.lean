module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_chain
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_half
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derivedUnitAction
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.reynolds_data.unit_action_shift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract.api
public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)

/-- One cut of the domain term on a Deligne-Mumford test stack extends an
equivariant chain. The fibre is a module placed in degree minus one, the
loop on it is known on the cohomology of degree minus one, the admissible
objects are those with no cohomology below degree minus one, and the
scalar is the action of an endomorphism of the structure sheaf. -/
theorem bigJFixed_domainChain_cut {Q : StackInGroupoids.{0}} (hQ : IsDeligneMumford Q)
    (σ : SheafOfModules.unit (ringCatSheaf (structureSheafCommRing Q.toSchPseudofunctor)) ⟶
      SheafOfModules.unit (ringCatSheaf (structureSheafCommRing Q.toSchPseudofunctor)))
    {Wp Gc Rc B Dp B₁ B₂ G₁ Y₁ Z : D[Q]} {Lm : DifferentialStackModules Q}
    (e : Wp ≅ ((DerivedCategory.singleFunctor _ 0).obj Lm)⟦(1 : ℤ)⟧)
    {k₀ : Wp ⟶ Gc} {tB : Gc ⟶ B} {r : B ⟶ Dp} {δ : Dp ⟶ Wp⟦(1 : ℤ)⟧}
    (W : Triangle.mk (k₀ ≫ tB) r δ ∈ distTriang D[Q])
    (hB : PerfectAmplitudeComplex Q hQ B)
    (w : Wp ⟶ Wp) {l : Gc ⟶ Gc}
    (hw : (DerivedCategory.homologyFunctor _ (-1)).map (w ≫ k₀) =
      (DerivedCategory.homologyFunctor _ (-1)).map (k₀ ≫ l))
    (N : Retract Z Wp)
    (hN : bigJFixed_spectral_retract (w - derivedUnitAction (Z := Q) σ Wp) N)
    (hD : Dp.IsGE (-1)) (hB₂ : B₂.IsGE (-1))
    {tW : Rc ⟶ Wp⟦(1 : ℤ)⟧} {m : Wp⟦(1 : ℤ)⟧ ⟶ Gc⟦(1 : ℤ)⟧} {cb : Gc ⟶ Rc}
    (T : Triangle.mk tW m (-cb⟦(1 : ℤ)⟧') ∈ distTriang D[Q])
    {tD : Rc ⟶ Dp} (hr : tB ≫ r = cb ≫ tD)
    {lR : Rc ⟶ Rc} (hl : l ≫ cb = cb ≫ lR)
    (j : B₁ ⊞ B₂ ≅ Dp) {t₁ : G₁ ⟶ B₁} {c₁ : G₁ ⟶ Rc}
    (h₁ : t₁ ≫ biprod.inl ≫ j.hom = c₁ ≫ tD)
    {l₁ : G₁ ⟶ G₁} (hl₁ : l₁ ≫ c₁ = c₁ ≫ lR)
    {L : List D[Q]} {d₁ : B₁ ⟶ Y₁} {𝒯 : ∀ X : D[Q], (X ⟶ Y₁) → (X ⟶ X) → Prop}
    (ih : BigJFixedDomainChain (fun X : D[Q] => X.IsGE (-1))
      (fun X => derivedUnitAction (Z := Q) σ X) t₁ l₁ L d₁ 𝒯) :
    BigJFixedDomainChain (fun X : D[Q] => X.IsGE (-1))
      (fun X => derivedUnitAction (Z := Q) σ X) tB l (Z :: L)
      (r ≫ j.inv ≫ biprod.map d₁ (𝟙 B₂))
      (fun X τ l' => (∃ τ₁ : X ⟶ Y₁, 𝒯 X τ₁ l' ∧ τ = τ₁ ≫ biprod.inl) ∨
        ∃ (τ₂ : X ⟶ B₂) (c₂ : X ⟶ Rc), τ = τ₂ ≫ biprod.inr ∧
          τ₂ ≫ biprod.inr ≫ j.hom = c₂ ≫ tD ∧ l' ≫ c₂ = c₂ ≫ lR) := by
  have hw' : w ≫ k₀ ≫ tB = k₀ ≫ l ≫ tB := by
    have h := bigJFixed_smoothing_upgrade hQ e hB (w ≫ k₀) (k₀ ≫ l) tB hw
    simpa only [Category.assoc] using h
  obtain ⟨lp, lr, il⟩ := (bigJFixed_spectral_retract_iff _ N).mp hN
  exact bigJFixed_domainChain_step (fun X : D[Q] => X.IsGE (-1))
    (fun X => derivedUnitAction (Z := Q) σ X)
    (fun f => derivedUnitAction_naturality f)
    (fun X => (derivedUnitAction_shift σ X 1).symm)
    (fun X Y hX hY => DerivedCategory.TStructure.t.isGE₂ _
      (binaryBiproductTriangle_distinguished X Y) (-1) hX hY)
    W w hw' N lp lr il
    (fun X hX φ => bigJFixed_smoothing_orthogonal e hX φ) hD hB₂ T hr hl j h₁ hl₁ ih

end HodgeAtoms.Stack
