module

public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_square.cotangent
import HodgeAtoms.Nodes.Concepts.relative_dm_cotangent_change_base_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ambient_first
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_ambient
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.descent_change_presentation
public section
open CategoryTheory CategoryTheory.Bicategory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- Evaluate the two transported composite maps at the fixed test point,
keeping the two ambient first squares on the same presentation. -/
theorem bigJFixed_ambient_composites {M Q B : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hQ : IsDeligneMumford Q) (hB : IsAlgebraicStack B)
    {g : St M ⟶ St B} {a : St M ⟶ St M} {τ : St Q ⟶ St M}
    (b : τ ≫ a ≅ τ) (c : a ≫ g ≅ g ≫ 𝟙 _)
    (A A' : RelativeDmCotangentPresentation g)
    {T T' : DerivedCategory (DifferentialStackModules M)}
    {W V : DerivedCategory (DifferentialStackModules Q)}
    (f : T ⟶ A.cotangentObject hM hB) (f' : T' ⟶ A'.cotangentObject hM hB)
    (r₀ : (dmStackDerivedPullback (Pseudofunctor.StrongTrans.id (St M)) hM hM).obj T ≅ T')
    (r₁ : (dmStackDerivedPullback a hM hM).obj T ≅ T')
    (s : (dmStackDerivedPullback τ hM hQ).obj T' ≅ W)
    (z₀ z₁ : (dmStackDerivedPullback (Pseudofunctor.StrongTrans.id (St Q)) hQ hQ).obj W ≅ V)
    (h₀ : r₀.hom ≫ f' = (dmStackDerivedPullback (Pseudofunctor.StrongTrans.id (St M)) hM hM).map f ≫
      (RelativeDmCotangentDescent hM hM hB hB g g (𝟙 _) (𝟙 _) ((λ_ g) ≪≫ (ρ_ g).symm) A A').val)
    (h₁ : r₁.hom ≫ f' = (dmStackDerivedPullback a hM hM).map f ≫
      (RelativeDmCotangentDescent hM hM hB hB g g a (𝟙 _) c A A').val) :
    let J := 𝟙 (St Q)
    let H := dmStackDerivedPullback τ hM hQ
    let I := dmStackDerivedPullback J hQ hQ
    let α := whiskerLeftIso J b ≪≫ (λ_ τ)
    let β := whiskerLeftIso J (ρ_ τ) ≪≫ (λ_ τ)
    let u := (dmDerivedPullbackCompIso a τ hM hM hQ).hom.app T ≫ H.map r₁.hom ≫ s.hom
    let v := (dmDerivedPullbackCompIso (𝟙 (St M)) τ hM hM hQ).hom.app T ≫ H.map r₀.hom ≫ s.hom
    (dmEtaleDerivedTwoMorphism hM hQ β).inv.app T ≫
      (dmDerivedPullbackCompIso (τ ≫ 𝟙 _) J hM hQ hQ).hom.app T ≫ I.map v ≫ z₀.hom =
    (dmEtaleDerivedTwoMorphism hM hQ α).inv.app T ≫
      (dmDerivedPullbackCompIso (τ ≫ a) J hM hQ hQ).hom.app T ≫ I.map u ≫ z₁.hom →
    let K := A.cotangentObject hM hB
    let L := dmEtaleDerivedTriangleComparison a τ τ b hM hM hQ
    let d := L.inv.app K ≫ H.map (RelativeDmCotangentDescent hM hM hB hB g g a (𝟙 _) c A A).val
    let l := H.mapIso (dmCotangentIdentitySquareIso hM hB g A A')
    let b₀ := (dmEtaleDerivedTriangleComparison (Pseudofunctor.StrongTrans.id (St M)) τ τ
      (ρ_ τ) hM hM hQ).symm.app T ≪≫ H.mapIso r₀
    let b₁ := L.symm.app T ≪≫ H.mapIso r₁
    let s' := s ≪≫ (dmDerivedPullbackIdentityIso Q hQ).symm.app W
    b₀.hom ≫ H.map f' = H.map f ≫ l.hom ∧
    b₁.hom ≫ H.map f' = H.map f ≫ d ≫ l.hom ∧
    b₀.hom ≫ s'.hom ≫ z₀.hom = b₁.hom ≫ s'.hom ≫ z₁.hom := by
  intro J H I α β u v hp K L d l b₀ b₁ s'
  have h := bigJFixed_ambient_first hM hQ hB (ρ_ τ) ((λ_ g) ≪≫ (ρ_ g).symm) A A' f f' r₀.hom h₀
  dsimp only at h
  erw [bigJFixed_ambient_unit hM hQ hB τ A, Category.id_comp] at h
  refine ⟨h,bigJFixed_ambient_first hM hQ hB b c A A' f f' r₁.hom h₁,?_⟩
  have hu := bigJFixed_loop_transport hM hQ b r₁.hom s.hom z₁.hom
  have hv := bigJFixed_loop_transport hM hQ (ρ_ τ) r₀.hom s.hom z₀.hom
  simp only [b₀,b₁,s',L,Iso.trans_hom,Category.assoc]; exact hv.symm.trans (hp.trans hu)

end HodgeAtoms.Stack
