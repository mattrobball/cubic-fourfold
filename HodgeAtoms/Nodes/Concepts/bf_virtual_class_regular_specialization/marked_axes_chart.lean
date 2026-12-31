module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.marked_assembly_point
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.marked_axes
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.to_double
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped TensorProduct Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map ι)
namespace HodgeAtoms.Stack
open HodgeAtoms.doubleExtRees

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- A point covered by the two Cartesian axis markings admits a marked double chart. -/
theorem regularSpecialization_markedAxes {K : Type} [Field K]
    {Y' Y Base : StackOver (Spec (.of K))} {i : StackOver.Hom Y' Y}
    {D₀ : StackDeformationSpace i} {t : StackOver.Hom Base Y}
    {X : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X Base.X}
    {hB : IsAlgebraicStack Base.X} {N N₀ : StackFiniteLocallyFreeModule X}
    (W : SpecializationFrame D₀ t p hB N) (δ : N₀.carrier ⟶ N.carrier)
    {hX : IsDeligneMumford X} {r₁ : ℕ}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X hX r₁ N)
    {C Nstack : StackOver (Spec (.of K))} {Z₀ : StackInGroupoids.{0}}
    (proj : StackInGroupoids.Hom Nstack.X Z₀) (w : StackInGroupoids.Hom Z₀ V.total)
    (b : StackInGroupoids.Hom Nstack.X D₀.total.X)
    (θ : ∀ y : Nstack.X.toSchPseudofunctor.CoGrothendieck,
      (map D₀.projection.left).obj ((map b).obj y) ⟶
        (map t.left).obj ((map p).obj ((map V.proj).obj ((map (proj.vcomp w)).obj y))))
    {S₀ : Type} [CommRing S₀] [Algebra (MvPolynomial (Fin W.q) Γ(W.W.P, ⊤)) S₀]
    (F' : S₀ →ₐ[MvPolynomial (Fin W.q) Γ(W.W.P, ⊤)] W.G.AssociatedGraded)
    {U : Scheme.{0}} (v : StackInGroupoids.Hom (schemeStack U) V.total)
    (a : (map V.proj).obj (schemePointObject v) ⟶ W.W.point)
    (r : Spec (.of S₀) ⟶ U)
    (test : SpecializationFrameTest W δ V Nstack.X (proj.vcomp w) b θ F' v a r)
    (CE : ClosedSubstack V.total) (sur : Function.Surjective F')
    (cut : ∀ (Y : Scheme.{0}) (y : Y ⟶ Spec (.of S₀)),
      CE.objects.prop ⟨op Y⟩ ((((schemeStackMap r).vcomp v).app ⟨op Y⟩).toFunctor.obj ⟨⟨y⟩⟩) ↔
        ∃ l : Y ⟶ Spec (.of W.G.AssociatedGraded), l ≫ Spec.map (CommRingCat.ofHom F'.toRingHom) = y)
    (d k : ℕ) [IsDomain (MvPolynomial (Fin W.q) Γ(W.W.P, ⊤))]
    [Algebra K (MvPolynomial (Fin W.q) Γ(W.W.P, ⊤))]
    [Algebra.FiniteType K (MvPolynomial (Fin W.q) Γ(W.W.P, ⊤))]
    (dim : TauCeti.IsPureDimensional (d + k) (PrimeSpectrum (MvPolynomial (Fin W.q) Γ(W.W.P, ⊤)))) :
    let R₀ := MvPolynomial (Fin W.q) Γ(W.W.P, ⊤)
    letI : CommRing (W.A.AssociatedGraded ⊗[R₀] S₀) :=
      Algebra.TensorProduct.instCommRing (R := R₀) (A := W.A.AssociatedGraded) (B := S₀)
    letI : CommRing (W.A.AssociatedGraded ⊗[R₀] W.G.AssociatedGraded) :=
      Algebra.TensorProduct.instCommRing (R := R₀) (A := W.A.AssociatedGraded) (B := W.G.AssociatedGraded)
    let V₀ := Spec (.of (W.A.AssociatedGraded ⊗[R₀] S₀))
    let b₀ : V₀ ⟶ Spec (.of S₀) := Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom)
    ∀ (H : Scheme.{0}) (n : StackInGroupoids.Hom (schemeStack H) Nstack.X)
      (β : (map (proj.vcomp w)).obj (schemePointObject n) ⟶ schemePointObject v)
    (vH : H ⟶ U) (q : V₀ ⟶ H), β.base = vH → IsPullback q b₀ vH r →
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
    let R' := (map (p.vcomp t.left)).map a ≫ (map t.left).map edge ≫ W.R
    (∀ (y : Nstack.X.toSchPseudofunctor.CoGrothendieck) (f' : y ⟶ schemePointObject n)
      (j : y.base ⟶ V₀), f'.base = j ≫ q →
      (θ y).base = 𝟙 _ ∧ ∃ e : (map b).obj y ⟶ schemePointObject W.aD,
        (map D₀.projection.left).map e ≫ W.l = θ y ≫
          (map (V.proj.vcomp (p.vcomp t.left))).map ((map w).map ((map proj).map f') ≫ β) ≫ R' ∧
      e.base = j ≫ (Spec.map (CommRingCat.ofHom (S := W.A.AssociatedGraded ⊗[R₀] S₀)
        (Algebra.TensorProduct.includeLeftRingHom : W.A.AssociatedGraded →+* W.A.AssociatedGraded ⊗[R₀] S₀)) ≫
        Spec.map (CommRingCat.ofHom (S := W.A.AssociatedGraded) (Ideal.AssociatedGraded.map f hf))) ≫
        Spec.map (CommRingCat.ofHom (S := I.AssociatedGraded) (extendedReesAlgebra.symbol I).toRingHom) ≫ c) →
    let inc := Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.map (AlgHom.id R₀ W.A.AssociatedGraded) F').toRingHom)
    ∀ (embed : StackOver.Hom C Nstack) (A₀ : ClosedSubstack C.X) (B₀ : ClosedSubstack Nstack.X)
      (z : StackPoints Nstack.X), z ∈ Set.range (StackPoints.ofScheme n) →
    letI : CommRing W.A.AssociatedGraded := inferInstanceAs (CommRing W.A.AssociatedGraded)
    letI : Algebra R₀ W.A.AssociatedGraded := inferInstanceAs (Algebra R₀ W.A.AssociatedGraded)
    letI : CommRing W.G.AssociatedGraded := inferInstanceAs (CommRing W.G.AssociatedGraded)
    letI : Algebra R₀ W.G.AssociatedGraded := inferInstanceAs (Algebra R₀ W.G.AssociatedGraded)
    let D := Spec (.of (W.A.map (algebraMap R₀ W.G.AssociatedGraded)).AssociatedGraded)
    let E := Spec (.of (W.G.map (algebraMap R₀ W.A.AssociatedGraded)).AssociatedGraded)
    let T := Spec (.of (doubleExtRees W.A W.G ⧸ Ideal.span {u W.A W.G,doubleExtRees.v W.A W.G}))
    let l : D ⟶ T := Spec.map (CommRingCat.ofHom (toRightAssocGradedLift W.A W.G))
    let r₀ : E ⟶ T := Spec.map (CommRingCat.ofHom (toLeftAssocGradedLift W.A W.G))
    (∃ f : StackInGroupoids.Hom (schemeStack D) A₀.toStack,
      IsTwoCartesian f (schemeStackMap (l ≫ (Spec.map (CommRingCat.ofHom (tensorToQuot W.A W.G).toRingHom) ≫ inc)))
        ((A₀.inclusionOver C).left.vcomp embed.left) ((schemeStackMap q).vcomp n)) →
    (∃ f : StackInGroupoids.Hom (schemeStack E) B₀.toStack,
      IsTwoCartesian f (schemeStackMap (r₀ ≫ (Spec.map (CommRingCat.ofHom (tensorToQuot W.A W.G).toRingHom) ≫ inc)))
        (B₀.inclusionOver Nstack).left ((schemeStackMap q).vcomp n)) →
    ∃ A : MarkedSpecializationChart δ ((proj.vcomp w).vcomp V.proj) (CE.inverseImage (proj.vcomp w))
        (fun y => V.universal.1 (op ((map (proj.vcomp w)).obj y))) (map b).obj θ d W,
      z ∈ Set.range (StackPoints.ofScheme A.τ) ∧ HasMarkedAxes embed A₀ B₀ A.toDouble := by
  intro R₀ V₀ b₀ H n β vH q hβ pb hn hH hq hi hp I f hf edge c R' pt inc
  intro embed A₀ B₀ z hz D E T l r₀ hl hr
  let : CommRing W.A.AssociatedGraded := inferInstanceAs (CommRing W.A.AssociatedGraded)
  let : Algebra R₀ W.A.AssociatedGraded := inferInstanceAs (Algebra R₀ W.A.AssociatedGraded)
  let : CommRing W.G.AssociatedGraded := inferInstanceAs (CommRing W.G.AssociatedGraded)
  let : Algebra R₀ W.G.AssociatedGraded := inferInstanceAs (Algebra R₀ W.G.AssociatedGraded)
  let P := fun (H V : Scheme.{0}) (n : StackInGroupoids.Hom (schemeStack H) Nstack.X)
      (q : V ⟶ H) (inc : Spec (SpecializationFrame.tensorRing W.A W.G) ⟶ V) =>
    z ∈ Set.range (StackPoints.ofScheme n) ∧
    (∃ f : StackInGroupoids.Hom (schemeStack D) A₀.toStack,
      IsTwoCartesian f (schemeStackMap (l ≫ (Spec.map (CommRingCat.ofHom (tensorToQuot W.A W.G).toRingHom) ≫ inc)))
        ((A₀.inclusionOver C).left.vcomp embed.left) ((schemeStackMap q).vcomp n)) ∧
    (∃ f : StackInGroupoids.Hom (schemeStack E) B₀.toStack,
      IsTwoCartesian f (schemeStackMap (r₀ ≫ (Spec.map (CommRingCat.ofHom (tensorToQuot W.A W.G).toRingHom) ≫ inc)))
        (B₀.inclusionOver Nstack).left ((schemeStackMap q).vcomp n))
  obtain ⟨A,hA⟩ := regularSpecialization_markedAssemblyOfPoint W δ V Nstack.X proj w b θ F' v a r
    test CE sur cut d k dim H n β vH q hβ pb hn hH hq hi hp pt P ⟨hz,hl,hr⟩
  exact ⟨A,hA⟩

end HodgeAtoms.Stack
