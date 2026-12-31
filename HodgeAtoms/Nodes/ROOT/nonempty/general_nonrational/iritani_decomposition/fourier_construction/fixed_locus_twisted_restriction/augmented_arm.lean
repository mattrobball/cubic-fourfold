module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prestable_class
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.cycle.connected_ranks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.augmented_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.augmented_resolution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.augmented_arrow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_complement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projected_boundary
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_amplitude
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_comparison
public section
open CategoryTheory CategoryTheory.Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "pt" => (⟨schemeStack S₀, 𝟙 (schemeStack S₀).toSchPseudofunctor⟩ : StackOver S₀)

open CategoryTheory.Limits DerivedCategory
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)

/-- The fixed part of the relative map complex, augmented by the moving
domain complex, gives a relative obstruction theory on a connected arm.
Retain the moving inclusion and its lift for use after matching. -/
theorem bigJFixed_augmented_arm
    {X C : StackOver S₀} {c : ℤ} {r₁ r₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) [ConnectedSpace (StackPoints X.X)]
    (hB : SmoothAlgebraicStackOfDimension pt 0)
    (hC : SmoothAlgebraicStackOfDimension C c)
    (p : StackOver.Hom X pt) (g : StackOver.Hom X C)
    (hf : p.left = g.left.vcomp C.toBase)
    (E : RelativePerfectObstructionTheory (X := X.X) (Y := schemeStack S₀) p.left hX.1 hB.1)
    (HE : BehrendFantechiConeWitness hX hB p E r₁ r₀)
    (P : RelativeDmCotangentPresentation (X := X.X) (S := C.X) g.left)
    (T : StackCotangentTransitivityForComposite (X := X.X) (B := C.X) (S := schemeStack S₀)
      g.left C.toBase hX.1 hC.1 hB.1 P (hf ▸ E.presentation))
    {U V G Z : D[X.X]}
    (A : Retract (DerivedCategory.Q.obj E.resolution) U)
    (L : Retract G V) (N : Retract Z (T.pullback⟦(1 : ℤ)⟧))
    (D : GlobalTwoTermPresentation X.X hX.1 V)
    (hu : PerfectAmplitudeComplex X.X hX.1 U)
    (a : U ⟶ V) (b : V ⟶ T.pullback⟦(1 : ℤ)⟧)
    (d : T.pullback⟦(1 : ℤ)⟧ ⟶ U⟦(1 : ℤ)⟧)
    (full : Triangle.mk a b d ∈ distTriang _)
    (ha : a ≫ L.r ≫ L.i = A.r ≫ A.i ≫ a)
    (hb : b ≫ N.r ≫ N.i = L.r ≫ L.i ≫ b)
    (hd : d ≫ A.r⟦(1 : ℤ)⟧' ≫ A.i⟦(1 : ℤ)⟧' = N.r ≫ N.i ≫ d)
    (f : U ⟶ (hf ▸ E.presentation :
      RelativeDmCotangentPresentation (g.left.vcomp C.toBase)).cotangentObject hX.1 hB.1)
    (α : V ⟶ P.cotangentObject hX.1 hC.1)
    (hfix : A.r ≫ A.i ≫ f = f)
    (h₀ : IsIso ((homologyFunctor _ 0).map (A.i ≫ f)))
    (h₁ : Epi ((homologyFunctor _ (-1)).map (A.i ≫ f)))
    (hi : a ≫ α = f ≫ relativeDmCotangentChangeBaseMap C.toBase _ T.chartComparison hX.1 hC.1 hB.1)
    (hp : α ≫ T.transitivity = b)
    (hc : d ≫ f⟦(1 : ℤ)⟧' = T.middle) :
    ∃ (M : D[X.X]) (j : Z ⊞ M ≅ T.pullback⟦(1 : ℤ)⟧)
      (v : M ⟶ P.cotangentObject hX.1 hC.1)
      (R : RelativePerfectObstructionTheory (X := X.X) (Y := C.X) g.left hX.1 hC.1)
      (k : DerivedCategory.Q.obj R.resolution ≅ G ⊞ M) (s₁ s₀ : ℕ)
      (H : BehrendFantechiConeWitness hX hC g R s₁ s₀)
      (eq : c + (s₀ : ℤ) - s₁ = 0 + (r₀ : ℤ) - r₁),
      biprod.inl ≫ j.hom = N.i ∧ j.inv ≫ biprod.fst = N.r ∧
      v ≫ T.transitivity = biprod.inr ≫ j.hom ∧
      R.presentation = P ∧ HEq R.morphism (k.hom ≫ biprod.desc (L.i ≫ α) v) ∧
      rationalChowReindex (X := X.X) eq (behrendFantechiVirtualClass hX hC g R H) =
        behrendFantechiVirtualClass hX hB p E HE := by
  have split {B C : D[X.X]} (ρ : Retract B C) :
      ∃ (M : D[X.X]) (j : B ⊞ M ≅ C), biprod.inl ≫ j.hom = ρ.i ∧ j.inv ≫ biprod.fst = ρ.r := by
    obtain ⟨M,j,hj,hr,_⟩ := bigJFixed_domain_complement ρ (𝟙 _ - ρ.r ≫ ρ.i)
      (by simp [Preadditive.comp_sub]) (by simp [Preadditive.sub_comp]) (by rw [sub_add_cancel]; infer_instance)
    exact ⟨M,j,hj,hr⟩
  obtain ⟨M,j,hj,hr⟩ := split N
  obtain ⟨W,e,_,he⟩ := split A
  have fixed := bigJFixed_retract_triangle full A L N ha hb hd
  obtain ⟨hproj,hend⟩ := bigJFixed_projected_boundary A N j hr d hd f hfix
  obtain ⟨D'⟩ := bigJFixed_augmented_resolution hX.1 fixed j full e (by rw [he]; exact hproj) L D
    (bigJFixed_domain_amplitude hX.1 hC.1 hB.1 g.left C.toBase P _ T hC.2.1)
    (bigJFixed_summand_isLE hX.1 e hu)
  let q := relativeDmCotangentChangeBaseMap C.toBase _ T.chartComparison hX.1 hC.1 hB.1
  have lower : Triangle.mk q T.transitivity T.middle ∈ distTriang _ := by
    apply (rotate_distinguished_triangle _).mpr
    have ht := T.distinguished
    rw [T.boundary_eq] at ht
    exact ht
  have sq : (A.i ≫ a ≫ L.r) ≫ L.i ≫ α = (A.i ≫ f) ≫ q := by
    simp only [Category.assoc, reassoc_of% ha, A.retract_assoc, hi, q]
  have sq' : (L.i ≫ α) ≫ T.transitivity = (L.i ≫ b ≫ N.r) ≫ biprod.inl ≫ j.hom := by
    rw [Category.assoc, hp, hj, Category.assoc, Category.assoc, hb, L.retract_assoc]
  have hz : IsZero ((homologyFunctor _ 1).obj (DerivedCategory.Q.obj E.resolution)) := by
    have := E.boundedAbove
    exact isZero_of_isLE _ 0 1 (by decide)
  obtain ⟨⟨v,hv⟩,all⟩ := bigJFixed_augmented_arrow fixed j lower (A.i ≫ f) (L.i ≫ α)
    sq sq' (hend.trans hc) h₀ h₁ hz
  obtain ⟨tri,h0,h1⟩ := all v hv
  obtain ⟨R,k,s₁,s₀,H,eq,hR,hm,vc⟩ :=
    bigJFixed_augmented_class hX hB hC p g hf E HE P T D' _ h0 h1 tri
  exact ⟨M,j,v,R,k,s₁,s₀,H,eq,hj,hr,hv,hR,hm,vc⟩

end HodgeAtoms.Stack
