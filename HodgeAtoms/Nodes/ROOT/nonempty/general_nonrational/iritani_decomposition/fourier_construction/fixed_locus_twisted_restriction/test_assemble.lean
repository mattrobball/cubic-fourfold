module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_theory

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.frame

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.f_side_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.term_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.native_cone_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_pull

import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.split_modules
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.grr_etale_iso_rank
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childA_dualModules
import StacksFrontier.Cotangent.TensorProductTorIndependent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_components
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_projections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_image
public section
namespace HodgeAtoms
open Opposite AlgebraicGeometry CategoryTheory Limits HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts
open DerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false


/-- Compatible dual identifications on two summands give a dual identification for the product differential. -/
theorem bigJFixed_test_blocks {K : Type} [Field K]
    {X Y P A B D : StackOver (Spec (CommRingCat.of K))}
    {l n t : ℤ} {r s r₀ s₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (hP : IsSeparatedDMFiniteType P)
    (x : StackOver.Hom P X) (y : StackOver.Hom P Y)
    (hA : SmoothAlgebraicStackOfDimension A l) (hB : SmoothAlgebraicStackOfDimension B n)
    (hD : SmoothAlgebraicStackOfDimension D t)
    (i : StackOver.Hom X A) (j : StackOver.Hom Y B) (k : StackOver.Hom P D)
    (E : RelativePerfectObstructionTheory i.left hX.1 hA.1)
    (F : RelativePerfectObstructionTheory j.left hY.1 hB.1)
    (G : RelativePerfectObstructionTheory k.left hP.1 hD.1)
    (M : StackFiniteLocallyFreeModule X.X) (N : StackFiniteLocallyFreeModule Y.X)
      (H : BigJFixedConeTest hX hA i E r r₀ M) (I : BigJFixedConeTest hY hB j F s s₀ N) :
    let U := Sheaf.modulePullback (structureSheafCommRing X.X.toSchPseudofunctor)
      (structureSheafCommRing P.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism x.left hX.1 hP.1)
    let V := Sheaf.modulePullback (structureSheafCommRing Y.X.toSchPseudofunctor)
      (structureSheafCommRing P.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism y.left hY.1 hP.1)
    let M' := stackFiniteLocallyFree_pullback x.left M
    let N' := stackFiniteLocallyFree_pullback y.left N
    let A' := stackFiniteLocallyFree_pullback x.left H.M₀
    let B' := stackFiniteLocallyFree_pullback y.left I.M₀
    let f := stackFiniteLocallyFree_pullbackMap x.left H.δ
    let g := stackFiniteLocallyFree_pullbackMap y.left I.δ
    let D' := SheafOfModules.restrictScalars (structureSheafComparison P.X).hom
    let u := SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing P.X.toSchPseudofunctor))
    ∀ (i₁ : U.obj H.P.neg ⟶ G.resolution.X (-1)) (j₁ : V.obj I.P.neg ⟶ G.resolution.X (-1))
      (i₀ : U.obj H.P.zero ⟶ G.resolution.X 0) (j₀ : V.obj I.P.zero ⟶ G.resolution.X 0),
      i₁ ≫ G.resolution.d (-1) 0 = U.map H.P.differential ≫ i₀ →
      j₁ ≫ G.resolution.d (-1) 0 = V.map I.P.differential ≫ j₀ →
      IsIso (biprod.desc i₁ j₁) → IsIso (biprod.desc i₀ j₀) →
      ∀ (δ : (stackFiniteLocallyFree_biprod A' B').carrier ⟶ (stackFiniteLocallyFree_biprod M' N').carrier),
      δ ≫ stackFiniteLocallyFree_biprod_fst M' N' = stackFiniteLocallyFree_biprod_fst A' B' ≫ f →
      δ ≫ stackFiniteLocallyFree_biprod_snd M' N' = stackFiniteLocallyFree_biprod_snd A' B' ≫ g →
      ∃ (e₀ : D'.obj (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_biprod A' B')) ≅
          (G.resolution.X 0).dual)
        (e₁ : D'.obj (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_biprod M' N')) ≅
          (G.resolution.X (-1)).dual),
      D'.map (stackFiniteLocallyFree_toEtaleMap δ) ≫ e₁.hom =
        e₀.hom ≫ (MonoidalClosed.pre (G.resolution.d (-1) 0)).app u ∧
      D'.map (stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_biprod_fst M' N')) ≫
        (dualTermIso hX.1 hP.1 x.left M H.P.neg H.P.neg_locallyFree H.frameIso₁).hom =
        e₁.hom ≫ (MonoidalClosed.pre i₁).app u ∧
      D'.map (stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_biprod_snd M' N')) ≫
        (dualTermIso hY.1 hP.1 y.left N I.P.neg I.P.neg_locallyFree I.frameIso₁).hom =
        e₁.hom ≫ (MonoidalClosed.pre j₁).app u := by
  intro U V M' N' A' B' f g D' u i₁ j₁ i₀ j₀ hi hj hn hz δ hδ hδ'
  have sq {W₁ W₂ W₃ W₄ : StackFiniteLocallyFreeModule P.X}
      {δ : W₁.carrier ⟶ W₂.carrier} {a : W₂.carrier ⟶ W₃.carrier}
      {b : W₁.carrier ⟶ W₄.carrier} {c : W₄.carrier ⟶ W₃.carrier} (h : δ ≫ a = b ≫ c) :
      D'.map (stackFiniteLocallyFree_toEtaleMap δ) ≫ D'.map (stackFiniteLocallyFree_toEtaleMap a) =
      D'.map (stackFiniteLocallyFree_toEtaleMap b) ≫ D'.map (stackFiniteLocallyFree_toEtaleMap c) := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← stackFiniteLocallyFree_toEtaleMap_comp,
      ← stackFiniteLocallyFree_toEtaleMap_comp, h]
  have pre {W₁ W₂ W₃ W₄ : DifferentialStackModules P.X}
      {a : W₁ ⟶ W₂} {b : W₂ ⟶ W₃} {c : W₁ ⟶ W₄} {d : W₄ ⟶ W₃} (h : a ≫ b = c ≫ d) :
      (MonoidalClosed.pre b).app u ≫ (MonoidalClosed.pre a).app u =
        (MonoidalClosed.pre d).app u ≫ (MonoidalClosed.pre c).app u := by
    simpa only [MonoidalClosed.pre_map, NatTrans.comp_app] using
      congrArg (fun t => (MonoidalClosed.pre t).app u) h
  have h₁ := dualTermIso_compatibility hX.1 hP.1 x.left H.δ H.P.zero_locallyFree
    H.P.neg_locallyFree H.P.differential H.frameIso₀ H.frameIso₁ H.frameIsoEq
  have h₂ := dualTermIso_compatibility hY.1 hP.1 y.left I.δ I.P.zero_locallyFree
    I.P.neg_locallyFree I.P.differential I.frameIso₀ I.frameIso₁ I.frameIsoEq
  exact bigJFixed_test_square
    (D'.map (stackFiniteLocallyFree_toEtaleMap δ)) ((MonoidalClosed.pre (G.resolution.d (-1) 0)).app u)
    _ _ _ _ _ _ _ _
    (bigJFixed_test_projections A' B') (bigJFixed_test_projections M' N')
    (bigJFixed_test_dual i₀ j₀ hz) (bigJFixed_test_dual i₁ j₁ hn)
    (dualTermIso hX.1 hP.1 x.left H.M₀ H.P.zero H.P.zero_locallyFree H.frameIso₀)
    (dualTermIso hY.1 hP.1 y.left I.M₀ I.P.zero I.P.zero_locallyFree I.frameIso₀)
    (dualTermIso hX.1 hP.1 x.left M H.P.neg H.P.neg_locallyFree H.frameIso₁)
    (dualTermIso hY.1 hP.1 y.left N I.P.neg I.P.neg_locallyFree I.frameIso₁)
    (sq hδ) (sq hδ') (pre hi) (pre hj) h₁ h₂

/-- Apply the direct sum construction to two fixed pulled presentations. -/
theorem bigJFixed_test_assemble {K : Type} [Field K]
    {X Y P A B D : StackOver (Spec (CommRingCat.of K))}
    {l n t : ℤ} {r s r₀ s₀ t₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (hP : IsSeparatedDMFiniteType P)
    (x : StackOver.Hom P X) (y : StackOver.Hom P Y)
    (hA : SmoothAlgebraicStackOfDimension A l) (hB : SmoothAlgebraicStackOfDimension B n)
    (hD : SmoothAlgebraicStackOfDimension D t)
    (i : StackOver.Hom X A) (j : StackOver.Hom Y B) (k : StackOver.Hom P D)
    (E : RelativePerfectObstructionTheory i.left hX.1 hA.1)
    (F : RelativePerfectObstructionTheory j.left hY.1 hB.1)
    (G : RelativePerfectObstructionTheory k.left hP.1 hD.1)
    (hG : G.ConeHypotheses hP hD k (r+s) t₀)
    (M : StackFiniteLocallyFreeModule X.X) (N : StackFiniteLocallyFreeModule Y.X)
      (H : BigJFixedConeTest hX hA i E r r₀ M) (I : BigJFixedConeTest hY hB j F s s₀ N)
    {L R : CochainComplex (DifferentialStackModules P.X) ℤ}
    (ψ : Q.obj (L ⊞ R) ⟶ G.presentation.cotangentObject hP.1 hD.1)
    (res : G.resolution = (L ⊞ R)) (morph : HEq G.morphism ψ) :
    let U := Sheaf.modulePullback (structureSheafCommRing X.X.toSchPseudofunctor)
      (structureSheafCommRing P.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism x.left hX.1 hP.1)
    let V := Sheaf.modulePullback (structureSheafCommRing Y.X.toSchPseudofunctor)
      (structureSheafCommRing P.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism y.left hY.1 hP.1)
    let T := HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
      (U.map H.P.differential) (by decide)
    let T' := HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
      (V.map I.P.differential) (by decide)
    ∀ (p : T ≅ L) (q : T' ≅ R)
      (α : Q.obj T ⟶ G.presentation.cotangentObject hP.1 hD.1)
      (β : Q.obj T' ⟶ G.presentation.cotangentObject hP.1 hD.1),
      Q.map p.hom ≫ Q.map (biprod.inl : L ⟶ L ⊞ R) ≫ ψ = α →
      Q.map q.hom ≫ Q.map (biprod.inr : R ⟶ L ⊞ R) ≫ ψ = β →
    ∃ (J : BigJFixedConeTest hP hD k G (r+s) t₀ (stackFiniteLocallyFree_biprod
        (stackFiniteLocallyFree_pullback x.left M) (stackFiniteLocallyFree_pullback y.left N))),
    let M' := stackFiniteLocallyFree_pullback x.left M
    let N' := stackFiniteLocallyFree_pullback y.left N
    (∀ (z : P.X.toSchPseudofunctor.CoGrothendieck)
        (m : (stackFiniteLocallyFree_biprod M' N').carrier.val.obj (op z)),
      (∃ d, J.δ.val.app (op z) d = m) ↔
        (∃ d, H.δ.val.app (op ((Pseudofunctor.CoGrothendieck.map x.left).obj z)) d =
          (stackFiniteLocallyFree_biprod_fst M' N').val.app (op z) m) ∧
        (∃ d, I.δ.val.app (op ((Pseudofunctor.CoGrothendieck.map y.left).obj z)) d =
          (stackFiniteLocallyFree_biprod_snd M' N').val.app (op z) m)) ∧
    ∃ (p : BigJFixedTermInclusion (U.map H.P.differential) J.P.differential
          α
          (J.P.iso.hom ≫ G.morphism) (stackFiniteLocallyFree_biprod_fst M' N')
          (dualTermIso hX.1 hP.1 x.left M H.P.neg H.P.neg_locallyFree H.frameIso₁) J.frameIso₁)
      (q : BigJFixedTermInclusion (V.map I.P.differential) J.P.differential
          β
          (J.P.iso.hom ≫ G.morphism) (stackFiniteLocallyFree_biprod_snd M' N')
          (dualTermIso hY.1 hP.1 y.left N I.P.neg I.P.neg_locallyFree I.frameIso₁) J.frameIso₁),
      IsIso (biprod.desc p.neg q.neg) ∧ IsIso (biprod.desc p.zero q.zero) := by
  intro U V T T' p q α β hp hq
  let a := p.hom ≫ (biprod.inl : L ⟶ L ⊞ R) ≫ eqToHom res.symm
  let b := q.hom ≫ (biprod.inr : R ⟶ L ⊞ R) ≫ eqToHom res.symm
  have hab : IsIso (biprod.desc a b) := by
    apply Stacks.CommAlgCat.isIso_biprod_desc_iso_comp p q
    have h : biprod.desc ((biprod.inl : L ⟶ L ⊞ R) ≫ eqToHom res.symm)
        (biprod.inr ≫ eqToHom res.symm) = eqToHom res.symm := by
      apply biprod.hom_ext' <;> simp
    rw [h]
    infer_instance
  have : G.resolution.IsStrictlyGE (-1) := G.boundedBelow
  have : G.resolution.IsStrictlyLE 0 := G.boundedAbove
  obtain ⟨w,i₁,j₁,i₀,j₀,hi,hj,hn,hz,ha,hb⟩ := bigJFixed_test_components a b hab (by
    intro z h₁ h₀
    rcases (show z < -1 ∨ 0 < z by omega) with h | h
    · exact CochainComplex.isZero_of_isStrictlyGE _ _ _ h
    · exact CochainComplex.isZero_of_isStrictlyLE _ _ _ h)
  let M' := stackFiniteLocallyFree_pullback x.left M
  let N' := stackFiniteLocallyFree_pullback y.left N
  let A' := stackFiniteLocallyFree_pullback x.left H.M₀
  let B' := stackFiniteLocallyFree_pullback y.left I.M₀
  let f := stackFiniteLocallyFree_pullbackMap x.left H.δ
  let g := stackFiniteLocallyFree_pullbackMap y.left I.δ
  obtain ⟨δ,hδ,hδ'⟩ := stackFiniteLocallyFree_biprod_exists_lift M' N'
    (stackFiniteLocallyFree_biprod_fst A' B' ≫ f) (stackFiniteLocallyFree_biprod_snd A' B' ≫ g)
  obtain ⟨e₀,e₁,he,he₁,he₂⟩ := bigJFixed_test_blocks hX hY hP x y hA hB hD i j k E F G M N H I
    i₁ j₁ i₀ j₀ hi hj hn hz δ hδ hδ'
  obtain ⟨D₁,D₀,_,d₀,d₁,_,r₁,r₀'⟩ :=
    dualModulesOfEtaleRanks P hP.1 (G.resolution.d (-1) 0) hG.ranks.1 hG.ranks.2
  let Z : GlobalTwoTermPresentation P.X hP.1 (Q.obj G.resolution) :=
    { neg := G.resolution.X (-1)
      zero := G.resolution.X 0
      neg_locallyFree := G.finiteLocallyFreeMinusOne
      zero_locallyFree := G.finiteLocallyFreeZero
      differential := G.resolution.d (-1) 0
      iso := Q.mapIso w }
  let J : BigJFixedConeTest hP hD k G (r+s) t₀ (stackFiniteLocallyFree_biprod M' N') :=
    ⟨stackFiniteLocallyFree_biprod A' B',δ,
      fun z t => (stackFiniteLocallyFree_rank_eq_of_commEtaleIso hP.1 _ D₁
        (e₁ ≪≫ d₁.symm) z t).trans (r₁ z t),
      fun z t => (stackFiniteLocallyFree_rank_eq_of_commEtaleIso hP.1 _ D₀
        (e₀ ≪≫ d₀.symm) z t).trans (r₀' z t),
      e₀,e₁,he,Z,e₀,e₁,he⟩
  have transport {C D : CochainComplex (DifferentialStackModules P.X) ℤ}
      {Y : DerivedCategory (DifferentialStackModules P.X)} (f : Q.obj C ⟶ Y)
      (g : Q.obj D ⟶ Y) (h : C = D) (he : HEq f g) : Q.map (eqToHom h.symm) ≫ f = g := by
    subst D
    simpa using eq_of_heq he
  have hm := transport G.morphism ψ res morph
  refine ⟨J,?_,⟨i₁,i₀,hi,?_,he₁⟩,⟨j₁,j₀,hj,?_,he₂⟩,hn,hz⟩
  · intro z m
    have him := bigJFixed_test_image f g δ hδ hδ' z m
    unfold f g at him
    rw [stackFiniteLocallyFree_pullbackMap_val,stackFiniteLocallyFree_pullbackMap_val] at him
    exact him
  · change Q.map _ ≫ Q.map w.hom ≫ G.morphism = α
    rw [← Category.assoc, ← Functor.map_comp, ha]
    unfold a
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, hm,hp]
  · change Q.map _ ≫ Q.map w.hom ≫ G.morphism = β
    rw [← Category.assoc, ← Functor.map_comp, hb]
    unfold b
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, hm,hq]

end HodgeAtoms
