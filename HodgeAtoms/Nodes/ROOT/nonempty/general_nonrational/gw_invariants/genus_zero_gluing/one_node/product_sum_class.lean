module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chow_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_theory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.witness_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_low
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_formula
import HodgeAtoms.Nodes.Concepts.relative_obstruction_pullback_resolution_termwise
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_hypotheses_of_ranks
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.relativeBehrendFantechiConePresentation
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.transport
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.stack_points_empty_of_no_geometric_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_empty

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry DerivedCategory
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts
set_option backward.isDefEq.respectTransparency false

/-- The exterior product of Chow classes is compatible with rewriting the two degrees. -/
private theorem chowProduct_reindex {K : Type} [Field K] {X Y P : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y) (hP : IsSeparatedDMFiniteType P)
    (x : StackOver.Hom P X) (y : StackOver.Hom P Y)
    (xy : IsTwoCartesian x.left y.left X.toBase Y.toBase) {a a' b b' : ℤ} (ha : a = a') (hb : b = b')
    (z : rationalChowGroup X.X a) (w : rationalChowGroup Y.X b) :
    (bigJFixed_chow_product hX hY hP x y xy a' b').exists.choose (rationalChowReindex ha z)
        (rationalChowReindex hb w) =
      rationalChowReindex (congrArg₂ (· + ·) ha hb)
        ((bigJFixed_chow_product hX hY hP x y xy a b).exists.choose z w) := by
  subst ha hb
  simp only [rationalChowReindex_rfl]

/-- The isomorphism of a direct sum of two complexes with a given complex, in the derived category. -/
private theorem exists_sum_iso {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {U V T : DerivedCategory C} {A B L R G : CochainComplex C ℤ} (c : U ⟶ Q.obj A) (d : V ⟶ Q.obj B)
    (hc : IsIso c) (hd : IsIso d)
    (l : A ≅ L) (t : B ≅ R) (ψ : Q.obj (L ⊞ R) ⟶ T) (m : Q.obj G ⟶ T) (hG : G = (L ⊞ R))
    (hm : HEq m ψ) {φ : U ⟶ T} {χ : V ⟶ T}
    (hφ : c ≫ Q.map l.hom ≫ Q.map (biprod.inl : L ⟶ L ⊞ R) ≫ ψ = φ)
    (hχ : d ≫ Q.map t.hom ≫ Q.map (biprod.inr : R ⟶ L ⊞ R) ≫ ψ = χ) :
    ∃ i : U ⊞ V ≅ Q.obj G, i.hom ≫ m = biprod.desc φ χ := by
  subst hG
  obtain rfl := eq_of_heq hm
  have : PreservesBinaryBiproducts (Q : CochainComplex C ℤ ⥤ DerivedCategory C) :=
    preservesBinaryBiproducts_of_preservesBiproducts Q
  refine ⟨biprod.mapIso (asIso c ≪≫ Q.mapIso l) (asIso d ≪≫ Q.mapIso t) ≪≫ (Q.mapBiprod L R).symm, ?_⟩
  have hl : (biprod.inl : Q.obj L ⟶ Q.obj L ⊞ Q.obj R) ≫ (Q.mapBiprod L R).inv = Q.map biprod.inl := by
    rw [Functor.mapBiprod_inv, biprod.inl_desc]
  have hr : (biprod.inr : Q.obj R ⟶ Q.obj L ⊞ Q.obj R) ≫ (Q.mapBiprod L R).inv = Q.map biprod.inr := by
    rw [Functor.mapBiprod_inv, biprod.inr_desc]
  refine biprod.hom_ext' _ _ ?_ ?_
  · rw [biprod.inl_desc, ← hφ]
    simp only [Iso.trans_hom, Iso.symm_hom, biprod.mapIso_hom, Functor.mapIso_hom, asIso_hom,
      Category.assoc, biprod.inl_map_assoc]
    rw [reassoc_of% hl]
  · rw [biprod.inr_desc, ← hχ]
    simp only [Iso.trans_hom, Iso.symm_hom, biprod.mapIso_hom, Functor.mapIso_hom, asIso_hom,
      Category.assoc, biprod.inr_map_assoc]
    rw [reassoc_of% hr]

set_option quotPrecheck false
/-- The structure sheaf of a stack. -/
local notation "ring(" X ")" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "comparison(" X "," P "," x "," hX "," hP "," E ")" =>
  NatTrans.app (Sheaf.ringedToposPullbackCochainComparison ring(X) ring(P)
    (inducedEtaleRingedToposMorphism x hX hP)) (RelativePerfectObstructionTheory.resolution E)
local notation "pulled(" X "," P "," x "," hX "," hP "," E ")" =>
  (letI : (Sheaf.modulePullback ring(X) ring(P) (inducedEtaleRingedToposMorphism x hX hP)).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso ring(X) ring(P)
      (inducedEtaleRingedToposMorphism x hX hP)).choose
  Functor.obj (Functor.mapHomologicalComplex
    (Sheaf.modulePullback ring(X) ring(P) (inducedEtaleRingedToposMorphism x hX hP)) (ComplexShape.up ℤ))
    (RelativePerfectObstructionTheory.resolution E))

/-- The derived pullback of an obstruction complex is computed by its resolution. -/
private theorem comparison_isIso {X B P : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X B}
    {hX : IsDeligneMumford X} {hB : IsAlgebraicStack B} (E : RelativePerfectObstructionTheory p hX hB)
    (hP : IsDeligneMumford P) (x : StackInGroupoids.Hom P X) : IsIso comparison(X,P,x,hX,hP,E) := by
  obtain ⟨_, _, _, _, _, l, i, il, _⟩ := E.exists_pulledBackResolution_termwise (hX' := hP) x
  have : IsIso (comparison(X,P,x,hX,hP,E) ≫ Q.map l.hom) := by
    rw [il]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (Q.map l.hom)

/-- Two obstruction theories have a sum over the product of the bases, with its termwise resolution. -/
private theorem exists_sum_theory {K : Type} [Field K] {X Y P A B D : StackOver (Spec (CommRingCat.of K))}
    {l n : ℤ} {r s r₀ s₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y) (hP : IsSeparatedDMFiniteType P)
    (x : StackOver.Hom P X) (y : StackOver.Hom P Y)
    (xy : IsTwoCartesian x.left y.left X.toBase Y.toBase)
    (hA : SmoothAlgebraicStackOfDimension A l) (hB : SmoothAlgebraicStackOfDimension B n)
    (hD : SmoothAlgebraicStackOfDimension D (l + n))
    (i : StackOver.Hom X A) (j : StackOver.Hom Y B) (k : StackOver.Hom P D)
    (E : RelativePerfectObstructionTheory i.left hX.1 hA.1)
    (F : RelativePerfectObstructionTheory j.left hY.1 hB.1)
    (hE : E.HasRanks r r₀) (hF : F.HasRanks s s₀)
    (u : StackOver.Hom D A) (v : StackOver.Hom D B)
    (uv : IsTwoCartesian u.left v.left A.toBase B.toBase)
    (e : (x.left ≫ i.left : P.X.toSchPseudofunctor ⟶ A.X.toSchPseudofunctor) ≅ k.left ≫ u.left)
    (f : (y.left ≫ j.left : P.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅ k.left ≫ v.left) :
    ∃ (G : RelativePerfectObstructionTheory k.left hP.1 hD.1)
      (L R : CochainComplex (DifferentialStackModules P.X) ℤ)
      (l' : pulled(X.X,P.X,x.left,hX.1,hP.1,E) ≅ L) (t : pulled(Y.X,P.X,y.left,hY.1,hP.1,F) ≅ R)
      (ψ : Q.obj (L ⊞ R) ⟶ G.presentation.cotangentObject hP.1 hD.1),
      (∃ at₀, G.presentation = .ofSmoothAtlas hP.1 hD.1 at₀) ∧
      G.HasRanks (r + s) (r₀ + s₀) ∧ G.resolution = (L ⊞ R) ∧ HEq G.morphism ψ ∧
      comparison(X.X,P.X,x.left,hX.1,hP.1,E) ≫ Q.map l'.hom ≫ Q.map (biprod.inl : L ⟶ L ⊞ R) ≫ ψ =
        (dmStackDerivedPullback x.left hX.1 hP.1).map E.morphism ≫
          (RelativeDmCotangentDescent hX.1 hP.1 hA.1 hD.1 i.left k.left x.left u.left e
            E.presentation G.presentation).val ∧
      comparison(Y.X,P.X,y.left,hY.1,hP.1,F) ≫ Q.map t.hom ≫ Q.map (biprod.inr : R ⟶ L ⊞ R) ≫ ψ =
        (dmStackDerivedPullback y.left hY.1 hP.1).map F.morphism ≫
          (RelativeDmCotangentDescent hY.1 hP.1 hB.1 hD.1 j.left k.left y.left v.left f
            F.presentation G.presentation).val := by
  obtain ⟨at₀⟩ := hD.1.nonempty_smoothAtlas
  obtain ⟨N, hN⟩ : ∃ N : RelativeDmCotangentPresentation k.left, N = .ofSmoothAtlas hP.1 hD.1 at₀ :=
    ⟨_, rfl⟩
  obtain ⟨iso₀, epi₁⟩ := bigJFixed_product_low hP.1 hX.1 hY.1 hA.1 hB.1 hD.1 x y xy u v uv i j k e f
    E.presentation F.presentation N
  obtain ⟨G, L, R, l', t, ψ, ranks, pres, res, morph, left, right⟩ :=
    bigJFixed_product_theory hP.1 hD.1 E F hE hF x.left y.left u.left v.left e f N iso₀ epi₁
  subst pres
  exact ⟨G, L, R, l', t, ψ, ⟨at₀, hN⟩, ranks, res, morph, left, right⟩

/-- The exterior product of the two virtual classes is the class of a sum of the two theories. -/
private theorem chowProduct_virtualClass {K : Type} [Field K] {X Y P A B D : StackOver (Spec (CommRingCat.of K))}
    {l n : ℤ} {r s r₀ s₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y) (hP : IsSeparatedDMFiniteType P)
    (x : StackOver.Hom P X) (y : StackOver.Hom P Y)
    (xy : IsTwoCartesian x.left y.left X.toBase Y.toBase)
    (hA : SmoothAlgebraicStackOfDimension A l) (hB : SmoothAlgebraicStackOfDimension B n)
    (hD : SmoothAlgebraicStackOfDimension D (l + n))
    (i : StackOver.Hom X A) (j : StackOver.Hom Y B) (k : StackOver.Hom P D)
    (E : RelativePerfectObstructionTheory i.left hX.1 hA.1)
    (F : RelativePerfectObstructionTheory j.left hY.1 hB.1)
    (G : RelativePerfectObstructionTheory k.left hP.1 hD.1)
    (H : BehrendFantechiConeWitness hX hA i E r r₀) (I : BehrendFantechiConeWitness hY hB j F s s₀)
    (J : BehrendFantechiConeWitness hP hD k G (r + s) (r₀ + s₀))
    (u : StackOver.Hom D A) (v : StackOver.Hom D B)
    (uv : IsTwoCartesian u.left v.left A.toBase B.toBase)
    (e : (x.left ≫ i.left : P.X.toSchPseudofunctor ⟶ A.X.toSchPseudofunctor) ≅ k.left ≫ u.left)
    (f : (y.left ≫ j.left : P.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅ k.left ≫ v.left)
    (L R : CochainComplex (DifferentialStackModules P.X) ℤ)
    (l' : pulled(X.X,P.X,x.left,hX.1,hP.1,E) ≅ L) (t : pulled(Y.X,P.X,y.left,hY.1,hP.1,F) ≅ R)
    (ψ : Q.obj (L ⊞ R) ⟶ G.presentation.cotangentObject hP.1 hD.1)
    (res : G.resolution = (L ⊞ R)) (morph : HEq G.morphism ψ)
    (left : comparison(X.X,P.X,x.left,hX.1,hP.1,E) ≫ Q.map l'.hom ≫ Q.map (biprod.inl : L ⟶ L ⊞ R) ≫ ψ =
        (dmStackDerivedPullback x.left hX.1 hP.1).map E.morphism ≫
          (RelativeDmCotangentDescent hX.1 hP.1 hA.1 hD.1 i.left k.left x.left u.left e
            E.presentation G.presentation).val)
    (right : comparison(Y.X,P.X,y.left,hY.1,hP.1,F) ≫ Q.map t.hom ≫ Q.map (biprod.inr : R ⟶ L ⊞ R) ≫ ψ =
        (dmStackDerivedPullback y.left hY.1 hP.1).map F.morphism ≫
          (RelativeDmCotangentDescent hY.1 hP.1 hB.1 hD.1 j.left k.left y.left v.left f
            F.presentation G.presentation).val)
    (a b : ℤ) (ha : l + (r₀ : ℤ) - r = a) (hb : n + (s₀ : ℤ) - s = b)
    (hd : l + n + ((r₀ + s₀ : ℕ) : ℤ) - ((r + s : ℕ) : ℤ) = a + b) :
    (bigJFixed_chow_product hX hY hP x y xy a b).exists.choose
        (rationalChowReindex ha (behrendFantechiVirtualClass hX hA i E H))
        (rationalChowReindex hb (behrendFantechiVirtualClass hY hB j F I)) =
      rationalChowReindex hd (behrendFantechiVirtualClass hP hD k G J) := by
  by_cases hne : Nonempty (GeometricPoint P.X)
  · have low := H.dimension_nonneg (nonempty_geometricPoint_of_hom x.left hne)
    have degree : l + (r₀ : ℤ) - r + (n + (s₀ : ℤ) - s) =
        l + n + ((r₀ + s₀ : ℕ) : ℤ) - ((r + s : ℕ) : ℤ) := by omega
    have formula := bigJFixed_product_formula hX hY hP x y xy hA hB hD i j k E F G H I J u v uv e f
      L R l' t ψ res morph left right degree low
    rw [chowProduct_reindex hX hY hP x y xy ha hb, ← formula, rationalChowReindex_trans_apply]
  · have := stackPoints_isEmpty_of_not_nonempty_geometricPoint P.X hne
    have := rationalChowGroup_subsingleton_of_isEmpty P.X (a + b)
    exact Subsingleton.elim _ _

/-- **The sum of two obstruction theories and its virtual class.** Let `P = X × Y` and `D = A × B`. Two
obstruction theories of `X` over `A` and of `Y` over `B` have a sum, an obstruction theory of `P`
over `D`, and the exterior product of their Behrend–Fantechi classes is the class of the sum. -/
theorem exists_sum_virtualClass {K : Type} [Field K]
    {X Y P A B D : StackOver (Spec (CommRingCat.of K))} {l n : ℤ} {r s r₀ s₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y) (hP : IsSeparatedDMFiniteType P)
    (x : StackOver.Hom P X) (y : StackOver.Hom P Y)
    (xy : IsTwoCartesian x.left y.left X.toBase Y.toBase)
    (hA : SmoothAlgebraicStackOfDimension A l) (hB : SmoothAlgebraicStackOfDimension B n)
    (hD : SmoothAlgebraicStackOfDimension D (l + n))
    (i : StackOver.Hom X A) (j : StackOver.Hom Y B) (k : StackOver.Hom P D)
    (E : RelativePerfectObstructionTheory i.left hX.1 hA.1)
    (F : RelativePerfectObstructionTheory j.left hY.1 hB.1)
    (H : BehrendFantechiConeWitness hX hA i E r r₀) (I : BehrendFantechiConeWitness hY hB j F s s₀)
    (u : StackOver.Hom D A) (v : StackOver.Hom D B)
    (uv : IsTwoCartesian u.left v.left A.toBase B.toBase)
    (e : (x.left ≫ i.left : P.X.toSchPseudofunctor ⟶ A.X.toSchPseudofunctor) ≅ k.left ≫ u.left)
    (f : (y.left ≫ j.left : P.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅ k.left ≫ v.left) :
    ∃ (G : RelativePerfectObstructionTheory k.left hP.1 hD.1)
      (_ : ∃ at₀, G.presentation = .ofSmoothAtlas hP.1 hD.1 at₀)
      (J : BehrendFantechiConeWitness hP hD k G (r + s) (r₀ + s₀))
      (sum : (dmStackDerivedPullback x.left hX.1 hP.1).obj (Q.obj E.resolution) ⊞
        (dmStackDerivedPullback y.left hY.1 hP.1).obj (Q.obj F.resolution) ≅ Q.obj G.resolution),
      sum.hom ≫ G.morphism = biprod.desc
        ((dmStackDerivedPullback x.left hX.1 hP.1).map E.morphism ≫
          (RelativeDmCotangentDescent hX.1 hP.1 hA.1 hD.1 i.left k.left x.left u.left e
            E.presentation G.presentation).val)
        ((dmStackDerivedPullback y.left hY.1 hP.1).map F.morphism ≫
          (RelativeDmCotangentDescent hY.1 hP.1 hB.1 hD.1 j.left k.left y.left v.left f
            F.presentation G.presentation).val) ∧
      ∀ (a b : ℤ) (ha : l + (r₀ : ℤ) - r = a) (hb : n + (s₀ : ℤ) - s = b)
        (hd : l + n + ((r₀ + s₀ : ℕ) : ℤ) - ((r + s : ℕ) : ℤ) = a + b),
        (bigJFixed_chow_product hX hY hP x y xy a b).exists.choose
            (rationalChowReindex ha (behrendFantechiVirtualClass hX hA i E H))
            (rationalChowReindex hb (behrendFantechiVirtualClass hY hB j F I)) =
          rationalChowReindex hd (behrendFantechiVirtualClass hP hD k G J) := by
  obtain ⟨G, L, R, l', t, ψ, pres, ranks, res, morph, left, right⟩ := exists_sum_theory hX hY hP x y xy hA hB hD
    i j k E F H.geometry.ranks I.geometry.ranks u v uv e f
  obtain ⟨J⟩ := relativeBehrendFantechiConePresentation hP hD k G
    (RelativePerfectObstructionTheory.coneHypotheses_of_hasRanks hP hD k G ranks)
  obtain ⟨sum, hsum⟩ := exists_sum_iso _ _ (comparison_isIso E hP.1 x.left)
    (comparison_isIso F hP.1 y.left) l' t ψ G.morphism res morph left right
  exact ⟨G, pres, J, sum, hsum, chowProduct_virtualClass hX hY hP x y xy hA hB hD i j k E F G H I J u v uv e f
    L R l' t ψ res morph left right⟩

end HodgeAtoms.Stack
