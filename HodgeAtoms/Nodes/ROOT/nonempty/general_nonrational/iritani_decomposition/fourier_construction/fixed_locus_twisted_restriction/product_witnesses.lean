module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.virtual_exterior
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_theory

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_witness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_frames
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.transport_tests
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.bundle_geometry_total_space_exists
public section
open Opposite
namespace HodgeAtoms
open AlgebraicGeometry CategoryTheory Limits HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts
open DerivedCategory

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- There are cone witnesses and bundle projections identifying the pulled-back marked cone of the
termwise sum with the product of the two pulled-back marked cones. -/
theorem bigJFixed_product_witnesses {K : Type} [Field K]
    {X Y P A B D : StackOver (Spec (CommRingCat.of K))}
    {l n t : ℤ} {r s r₀ s₀ t₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (hP : IsSeparatedDMFiniteType P)
    (x : StackOver.Hom P X) (y : StackOver.Hom P Y)
    (xy : IsTwoCartesian x.left y.left X.toBase Y.toBase)
    (hA : SmoothAlgebraicStackOfDimension A l) (hB : SmoothAlgebraicStackOfDimension B n)
    (hD : SmoothAlgebraicStackOfDimension D t)
    (i : StackOver.Hom X A) (j : StackOver.Hom Y B) (k : StackOver.Hom P D)
    (E : RelativePerfectObstructionTheory i.left hX.1 hA.1)
    (F : RelativePerfectObstructionTheory j.left hY.1 hB.1)
    (G : RelativePerfectObstructionTheory k.left hP.1 hD.1)
    (hE : E.ConeHypotheses hX hA i r r₀)
    (hF : F.ConeHypotheses hY hB j s s₀)
    (hG : G.ConeHypotheses hP hD k (r+s) t₀)
    (u : StackOver.Hom D A) (v : StackOver.Hom D B)
    (uv : IsTwoCartesian u.left v.left A.toBase B.toBase)
    (e : (x.left ≫ i.left : P.X.toSchPseudofunctor ⟶ A.X.toSchPseudofunctor) ≅ k.left ≫ u.left)
    (f : (y.left ≫ j.left : P.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅ k.left ≫ v.left) :
    let α := (RelativeDmCotangentDescent hX.1 hP.1 hA.1 hD.1 i.left k.left x.left u.left e E.presentation G.presentation).val
    let β := (RelativeDmCotangentDescent hY.1 hP.1 hB.1 hD.1 j.left k.left y.left v.left f F.presentation G.presentation).val
    let U := Sheaf.modulePullback (structureSheafCommRing X.X.toSchPseudofunctor)
      (structureSheafCommRing P.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism x.left hX.1 hP.1)
    let V := Sheaf.modulePullback (structureSheafCommRing Y.X.toSchPseudofunctor)
      (structureSheafCommRing P.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism y.left hY.1 hP.1)
    letI : U.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (structureSheafCommRing X.X.toSchPseudofunctor)
      (structureSheafCommRing P.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism x.left hX.1 hP.1)).choose
    letI : V.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (structureSheafCommRing Y.X.toSchPseudofunctor)
      (structureSheafCommRing P.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism y.left hY.1 hP.1)).choose
    ∀ (L R : CochainComplex (DifferentialStackModules P.X) ℤ)
      (ι₁ : (U.mapHomologicalComplex (ComplexShape.up ℤ)).obj E.resolution ≅ L)
      (ι : (V.mapHomologicalComplex (ComplexShape.up ℤ)).obj F.resolution ≅ R)
      (ψ : Q.obj (L ⊞ R) ⟶ G.presentation.cotangentObject hP.1 hD.1),
      G.resolution = (L ⊞ R) → HEq G.morphism ψ →
      (Sheaf.ringedToposPullbackCochainComparison (structureSheafCommRing X.X.toSchPseudofunctor)
      (structureSheafCommRing P.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism x.left hX.1 hP.1)).app E.resolution ≫
        Q.map ι₁.hom ≫ Q.map (biprod.inl : L ⟶ (L ⊞ R)) ≫ ψ = (dmStackDerivedPullback x.left hX.1 hP.1).map E.morphism ≫ α →
      (Sheaf.ringedToposPullbackCochainComparison (structureSheafCommRing Y.X.toSchPseudofunctor)
      (structureSheafCommRing P.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism y.left hY.1 hP.1)).app F.resolution ≫
        Q.map ι.hom ≫ Q.map (biprod.inr : R ⟶ (L ⊞ R)) ≫ ψ = (dmStackDerivedPullback y.left hY.1 hP.1).map F.morphism ≫ β →
    ∃ (H : BehrendFantechiConeWitness hX hA i E r r₀)
    (I : BehrendFantechiConeWitness hY hB j F s s₀)
    (J : BehrendFantechiConeWitness hP hD k G (r+s) t₀),
    let V := H.presentation.bundle
    let W := I.presentation.bundle
    let U := J.presentation.bundle
    let f := H.presentation.projection
    let g := I.presentation.projection
    let m := J.presentation.projection
    ∃ (v' : StackOver.Hom U V) (w : StackOver.Hom U W)
      (_vw : IsTwoCartesian v'.left w.left V.toBase W.toBase)
      (_a : (v'.left ≫ f.left : U.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≅ m.left ≫ x.left)
      (_b : (w.left ≫ g.left : U.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅ m.left ≫ y.left)
      , ∀ T z, (J.presentation.cone.subcone.inverseImage J.presentation.quotient.left).objects.prop T z ↔
        (H.presentation.cone.subcone.inverseImage H.presentation.quotient.left).objects.prop T
          ((v'.left.app T).toFunctor.obj z) ∧
        (I.presentation.cone.subcone.inverseImage I.presentation.quotient.left).objects.prop T
          ((w.left.app T).toFunctor.obj z)
      := by
  intro α β U V L R l' ι ψ res morph left right
  obtain ⟨M, N, A₁, A₂, A₃, split⟩ :=
    bigJFixed_product_frames hX hY hP x y xy hA hB hD i j k E F G hE hF hG u v uv e f
      L R l' ι ψ res morph left right
  obtain ⟨V₁⟩ := bundleGeometry_totalSpaceExists X.X hX.1 r M A₁.rank₁
  obtain ⟨W₁⟩ := bundleGeometry_totalSpaceExists Y.X hY.1 s N A₂.rank₁
  obtain ⟨U₁⟩ := bundleGeometry_totalSpaceExists P.X hP.1 (r+s) _ A₃.rank₁
  obtain ⟨v', w, vw, hv, hw, sec⟩ :=
    bigJFixed_product_bundle_squares hX hY hP x y xy M N V₁ W₁ U₁
  obtain ⟨H, eH, πH, aH⟩ := bigJFixed_test_witness hX hA i E r r₀ M hE A₁ V₁
  obtain ⟨I, eI, πI, aI⟩ := bigJFixed_test_witness hY hB j F s s₀ N hF A₂ W₁
  obtain ⟨J, eJ, πJ, aJ⟩ := bigJFixed_test_witness hP hD k G (r+s) t₀ _ hG A₃ U₁
  have comparison := bigJFixed_transport_tests x y H.presentation.projection I.presentation.projection
    J.presentation.projection (V' := bundleTotalSpace hX.1 V₁) (W' := bundleTotalSpace hY.1 W₁)
    (U' := bundleTotalSpace hP.1 U₁) (Over.homMk V₁.proj rfl) (Over.homMk W₁.proj rfl)
    (Over.homMk U₁.proj rfl) _ _ _ _ _ _ eH eI eJ πH πI πJ aH aI aJ v' w vw hv hw
  have htest : ∀ z : U₁.total.toSchPseudofunctor.CoGrothendieck,
      A₃.holds ((Pseudofunctor.CoGrothendieck.map U₁.proj).obj z) (U₁.universal.1 (op z)) ↔
      A₁.holds ((Pseudofunctor.CoGrothendieck.map V₁.proj).obj
        ((Pseudofunctor.CoGrothendieck.map v'.left).obj z))
        (V₁.universal.1 (op ((Pseudofunctor.CoGrothendieck.map v'.left).obj z))) ∧
      A₂.holds ((Pseudofunctor.CoGrothendieck.map W₁.proj).obj
        ((Pseudofunctor.CoGrothendieck.map w.left).obj z))
        (W₁.universal.1 (op ((Pseudofunctor.CoGrothendieck.map w.left).obj z))) := by
    have congrArg_heq {C : StackInGroupoids.{0}} (M : StackFiniteLocallyFreeModule C)
        (p : ∀ x : C.toSchPseudofunctor.CoGrothendieck, M.carrier.val.obj (op x) → Prop)
        {x y : C.toSchPseudofunctor.CoGrothendieck}
        {a : M.carrier.val.obj (op x)} {b : M.carrier.val.obj (op y)} (h : x = y) (e : HEq a b) : p x a = p y b := by
      subst y
      rw [eq_of_heq e]
    intro z
    refine (split _ (U₁.universal.1 (op z))).trans (and_congr ?_ ?_)
    · have a := congrArg (fun t => (Pseudofunctor.CoGrothendieck.map t).obj z) hv
      exact iff_of_eq (congrArg_heq M A₁.holds a.symm (sec z).1.symm)
    · have a := congrArg (fun t => (Pseudofunctor.CoGrothendieck.map t).obj z) hw
      exact iff_of_eq (congrArg_heq N A₂.holds a.symm (sec z).2.symm)
  obtain ⟨v₂, w₂, sq, c₁, c₂, mem⟩ := comparison htest
  exact ⟨H, I, J, v₂, w₂, sq, c₁, c₂, fun T z => mem ⟨T.as.unop, z⟩⟩

end HodgeAtoms
