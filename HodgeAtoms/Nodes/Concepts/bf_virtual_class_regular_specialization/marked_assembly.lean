module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.marked_chart
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.tensor_chart_evaluation
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.tensor_lift
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.tensor_cut
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped TensorProduct Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map ι)
namespace HodgeAtoms.Stack

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Assemble the tensor cut and the field evaluations into a marked chart. -/
theorem regularSpecialization_markedAssembly {K : Type} [Field K]
    {Y' Y Base : StackOver (Spec (.of K))} {i : StackOver.Hom Y' Y}
    {D₀ : StackDeformationSpace i} {t : StackOver.Hom Base Y}
    {X : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X Base.X}
    {hB : IsAlgebraicStack Base.X} {N N₀ : StackFiniteLocallyFreeModule X}
    (W : SpecializationFrame D₀ t p hB N) (δ : N₀.carrier ⟶ N.carrier)
    {hX : IsDeligneMumford X} {r₁ : ℕ}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X hX r₁ N)
    (Z : StackInGroupoids.{0}) (π : StackInGroupoids.Hom Z V.total)
    (b : StackInGroupoids.Hom Z D₀.total.X)
    (θ : ∀ y : Z.toSchPseudofunctor.CoGrothendieck,
      (map D₀.projection.left).obj ((map b).obj y) ⟶
        (map t.left).obj ((map p).obj ((map V.proj).obj ((map π).obj y))))
    {S₀ : Type} [CommRing S₀] [Algebra (MvPolynomial (Fin W.q) Γ(W.W.P, ⊤)) S₀]
    (F' : S₀ →ₐ[MvPolynomial (Fin W.q) Γ(W.W.P, ⊤)] W.G.AssociatedGraded)
    {U : Scheme.{0}} (v : StackInGroupoids.Hom (schemeStack U) V.total)
    (a : (map V.proj).obj (schemePointObject v) ⟶ W.W.point)
    (r : Spec (.of S₀) ⟶ U)
    (test : SpecializationFrameTest W δ V Z π b θ F' v a r)
    (CE : ClosedSubstack V.total) (sur : Function.Surjective F')
    (cut : ∀ (Y : Scheme.{0}) (y : Y ⟶ Spec (.of S₀)),
      CE.objects.prop ⟨op Y⟩ ((((schemeStackMap r).vcomp v).app ⟨op Y⟩).toFunctor.obj ⟨⟨y⟩⟩) ↔
        ∃ l : Y ⟶ Spec (.of W.G.AssociatedGraded), l ≫ Spec.map (CommRingCat.ofHom F'.toRingHom) = y)
    (d k : ℕ) [IsDomain (MvPolynomial (Fin W.q) Γ(W.W.P, ⊤))]
    [Algebra K (MvPolynomial (Fin W.q) Γ(W.W.P, ⊤))]
    [Algebra.FiniteType K (MvPolynomial (Fin W.q) Γ(W.W.P, ⊤))]
    (dim : TauCeti.IsPureDimensional (d + k) (PrimeSpectrum (MvPolynomial (Fin W.q) Γ(W.W.P, ⊤)))) :
    let A₀ := MvPolynomial (Fin W.q) Γ(W.W.P, ⊤)
    letI : CommRing (W.A.AssociatedGraded ⊗[A₀] S₀) :=
      Algebra.TensorProduct.instCommRing (R := A₀) (A := W.A.AssociatedGraded) (B := S₀)
    letI : CommRing (W.A.AssociatedGraded ⊗[A₀] W.G.AssociatedGraded) :=
      Algebra.TensorProduct.instCommRing (R := A₀) (A := W.A.AssociatedGraded) (B := W.G.AssociatedGraded)
    let V₀ := Spec (.of (W.A.AssociatedGraded ⊗[A₀] S₀))
    let b₀ : V₀ ⟶ Spec (.of S₀) := Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom)
    ∀ (H : Scheme.{0}) (n : StackInGroupoids.Hom (schemeStack H) Z)
      (β : (map π).obj (schemePointObject n) ⟶ schemePointObject v)
      (q : V₀ ⟶ H), IsPullback q b₀ β.base r →
    IsRepresentableWith (HoldsViaSome @Etale) n →
    CompactSpace H → Smooth q → GeometricallyIntegral q → PureRelativeDimension k q →
    letI := W.affT
    let I := W.k.ker.ideal ⟨⊤, isAffineOpen_top W.T.left⟩
    let f := (MvPolynomial.C (σ := Fin W.q)).comp W.r.appTop.hom
    let hf : I ≤ W.A.comap f := Ideal.map_le_iff_le_comap.mp (by
      rw [show I.map f = W.A by unfold f I; rw [← Ideal.map_map, W.centre, W.first]])
    let edge : (map p).obj W.W.point ⟶ schemePointObject W.W.toTarget :=
      (ι Base.X.toSchPseudofunctor W.W.U).map ((W.W.overTarget.inv.as.app ⟨op W.W.U⟩).toNatTrans.app ⟨⟨𝟙 W.W.U⟩⟩) ≫
        (map W.W.toTarget).map (schemeStackHomT W.W.U (𝟙 W.W.U ≫ W.W.i))
    let c := (Scheme.AffineZariskiSite.relativeGluingData
      (Scheme.IdealSheafData.extReesStructureMap_coequifibered W.k.ker)).cover.f ⟨⊤, isAffineOpen_top W.T.left⟩
    let R' := (map t.left).map ((map p).map a) ≫ (map t.left).map edge ≫ W.R
    (∀ (y : Z.toSchPseudofunctor.CoGrothendieck) (f' : y ⟶ schemePointObject n)
      (j : y.base ⟶ V₀), f'.base = j ≫ q →
      (θ y).base = 𝟙 _ ∧ ∃ e : (map b).obj y ⟶ schemePointObject W.aD,
        (map D₀.projection.left).map e ≫ W.l = θ y ≫
          (map t.left).map ((map p).map ((map V.proj).map ((map π).map f' ≫ β))) ≫ R' ∧
      e.base = j ≫ (Spec.map (CommRingCat.ofHom (S := W.A.AssociatedGraded ⊗[A₀] S₀)
        (Algebra.TensorProduct.includeLeftRingHom : W.A.AssociatedGraded →+* W.A.AssociatedGraded ⊗[A₀] S₀)) ≫
        Spec.map (CommRingCat.ofHom (S := W.A.AssociatedGraded) (Ideal.AssociatedGraded.map f hf))) ≫
        Spec.map (CommRingCat.ofHom (S := I.AssociatedGraded) (extendedReesAlgebra.symbol I).toRingHom) ≫ c) →
    let inc := Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.map (AlgHom.id A₀ W.A.AssociatedGraded) F').toRingHom)
    ∃ C : MarkedSpecializationChart δ (π.vcomp V.proj) (CE.inverseImage π)
        (fun y => V.universal.1 (op ((map π).obj y))) (map b).obj θ d W,
      C.U = H ∧ HEq C.τ n ∧ C.V = V₀ ∧ HEq C.q q ∧ HEq C.ι inc := by
  intro A₀ V₀ b₀ H n β q pb hn hH hq hi hp I f hf edge c R' pt inc
  obtain ⟨closed,cut'⟩ := regularSpecialization_tensorLift W.A W.G CE
    ((schemeStackMap r).vcomp v) F' sur cut
  have ev := test H n β q pb pt
  refine ⟨⟨inferInstance, inferInstance, inferInstance, H, hH, V₀, n, hn, q, hq, hi, k, hp, dim,
    inc, closed, (map V.proj).map β ≫ a, regularSpecialization_tensorCut CE π v n β q b₀ r pb.w inc cut',
    ?_⟩, rfl, HEq.rfl, rfl, HEq.rfl, HEq.rfl⟩
  intro y f' hy L hL ν z hz
  have hy' : IsAffine y.base := hy
  have hc : (map (π.vcomp V.proj)).map f' = (map V.proj).map ((map π).map f') := by
    have h := (Pseudofunctor.CoGrothendieck.mapCompIso π V.proj).hom.naturality f'
    change (map (π.vcomp V.proj)).map f' ≫ eqToHom rfl =
      eqToHom rfl ≫ (map V.proj).map ((map π).map f') at h
    simpa only [eqToHom_refl, Category.comp_id, Category.id_comp] using h
  have ev' := ev y f' ν z.hom hz
  rw [Functor.map_comp, Category.assoc, ← hc] at ev'
  exact ev'

end HodgeAtoms.Stack
