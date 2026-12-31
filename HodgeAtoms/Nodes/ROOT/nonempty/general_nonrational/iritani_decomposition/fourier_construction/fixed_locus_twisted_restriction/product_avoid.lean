module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_refine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.etale_scalar_iso
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.CohenMacaulaySlice.GivenSectionsSlice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_cover
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_point_cover.cover
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)

/-- If the nonvanishing loci for polynomial families on an affine étale
cover still cover at two complementary integers, every derived pencil
on a two-term perfect complex is invertible at some such pair. -/
theorem bigJFixed_product_avoid {Q : StackInGroupoids.{0}} (hq : IsDeligneMumford Q)
    {A : D[Q]} (hA : PerfectAmplitudeComplex Q hq A) (d : A ⟶ A)
    (avoid : ∀ {ι : Type} (V : ι → Scheme.{0})
      (v : ∀ i, StackInGroupoids.Hom (schemeStack (V i)) Q),
      (∀ i, IsAffine (V i)) → (∀ i, IsRepresentableWith (HoldsViaSome @Etale) (v i)) →
      (∀ x : StackPoints Q, ∃ i, ∃ y : V i, StackPoints.ofScheme (v i) y = x) →
      ∀ p : ∀ i, Polynomial Γ(V i,⊤), (∀ i, (p i).eval 0 = 1) →
      ∃ l : ℤ, ∀ m : ℤ, m = l ∨ m = 1-l → ∀ x : StackPoints Q, ∃ i, ∃ y : V i,
        StackPoints.ofScheme (v i) y = x ∧ y ∈ (V i).basicOpen ((p i).eval (m : Γ(V i,⊤)))) :
    ∃ l : ℤ, IsIso (𝟙 A + l • d) ∧ IsIso (𝟙 A + (1-l) • d) := by
  obtain ⟨ι,V,v,aff,et,cov,pres⟩ := bigJFixed_product_refine hq hA
  choose p hp H using fun i =>
    bigJFixed_product_presented hq d (v i) (pres i) bigJFixed_etale_scalar_iso
  obtain ⟨l,hl⟩ := avoid V v aff et cov p hp
  have good (m : ℤ) (hm : m = l ∨ m = 1-l) : IsIso (𝟙 A + m • d) := by
    apply bigJFixed_etale_detect hq
    intro x
    obtain ⟨i,y,hy,hy'⟩ := hl m hm x
    let t := (p i).eval (m : Γ(V i,⊤))
    let U := (V i).basicOpen t
    refine ⟨U,(schemeStackMap U.ι).vcomp (v i),?_,⟨⟨y,hy'⟩,?_⟩,?_⟩
    · rw [schemeStackMap_def]
      exact isRepresentableWith_etale_ofPresheafHom_vcomp U.ι (v i) (et i)
    · exact (ofScheme_schemeStackMap_comp U.ι (v i) ⟨y,hy'⟩).trans hy
    · exact H i m U.ι (schemeStack_isDeligneMumford U)
        (Stacks.AlgebraicGeometry.isUnit_appTop_ι_basicOpen t)
  exact ⟨l,good l (.inl rfl),good (1-l) (.inr rfl)⟩
end HodgeAtoms.Stack
