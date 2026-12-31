module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.marked_assembly
import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.scheme_stack_arrows


public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped TensorProduct Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map ι)
namespace HodgeAtoms.Stack

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The point-centre equations give a marked chart preserving any property of its five chart maps and schemes. -/
theorem regularSpecialization_markedAssemblyOfPoint {K : Type} [Field K]
    {Y' Y Base : StackOver (Spec (.of K))} {i : StackOver.Hom Y' Y}
    {D₀ : StackDeformationSpace i} {t : StackOver.Hom Base Y}
    {X : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X Base.X}
    {hB : IsAlgebraicStack Base.X} {N N₀ : StackFiniteLocallyFreeModule X}
    (W : SpecializationFrame D₀ t p hB N) (δ : N₀.carrier ⟶ N.carrier)
    {hX : IsDeligneMumford X} {r₁ : ℕ}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X hX r₁ N)
    (Z : StackInGroupoids.{0}) {Z₀ : StackInGroupoids.{0}}
    (proj : StackInGroupoids.Hom Z Z₀) (w : StackInGroupoids.Hom Z₀ V.total)
    (b : StackInGroupoids.Hom Z D₀.total.X)
    (θ : ∀ y : Z.toSchPseudofunctor.CoGrothendieck,
      (map D₀.projection.left).obj ((map b).obj y) ⟶
        (map t.left).obj ((map p).obj ((map V.proj).obj ((map (proj.vcomp w)).obj y))))
    {S₀ : Type} [CommRing S₀] [Algebra (MvPolynomial (Fin W.q) Γ(W.W.P, ⊤)) S₀]
    (F' : S₀ →ₐ[MvPolynomial (Fin W.q) Γ(W.W.P, ⊤)] W.G.AssociatedGraded)
    {U : Scheme.{0}} (v : StackInGroupoids.Hom (schemeStack U) V.total)
    (a : (map V.proj).obj (schemePointObject v) ⟶ W.W.point)
    (r : Spec (.of S₀) ⟶ U)
    (test : SpecializationFrameTest W δ V Z (proj.vcomp w) b θ F' v a r)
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
    (∀ (y : Z.toSchPseudofunctor.CoGrothendieck) (f' : y ⟶ schemePointObject n)
      (j : y.base ⟶ V₀), f'.base = j ≫ q →
      (θ y).base = 𝟙 _ ∧ ∃ e : (map b).obj y ⟶ schemePointObject W.aD,
        (map D₀.projection.left).map e ≫ W.l = θ y ≫
          (map (V.proj.vcomp (p.vcomp t.left))).map ((map w).map ((map proj).map f') ≫ β) ≫ R' ∧
      e.base = j ≫ (Spec.map (CommRingCat.ofHom (S := W.A.AssociatedGraded ⊗[A₀] S₀)
        (Algebra.TensorProduct.includeLeftRingHom : W.A.AssociatedGraded →+* W.A.AssociatedGraded ⊗[A₀] S₀)) ≫
        Spec.map (CommRingCat.ofHom (S := W.A.AssociatedGraded) (Ideal.AssociatedGraded.map f hf))) ≫
        Spec.map (CommRingCat.ofHom (S := I.AssociatedGraded) (extendedReesAlgebra.symbol I).toRingHom) ≫ c) →
    let inc := Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.map (AlgHom.id A₀ W.A.AssociatedGraded) F').toRingHom)
    ∀ P : ∀ (H V : Scheme.{0}), StackInGroupoids.Hom (schemeStack H) Z → (V ⟶ H) →
        (Spec (SpecializationFrame.tensorRing W.A W.G) ⟶ V) → Prop,
      P H V₀ n q inc →
    ∃ C : MarkedSpecializationChart δ ((proj.vcomp w).vcomp V.proj) (CE.inverseImage (proj.vcomp w))
        (fun y => V.universal.1 (op ((map (proj.vcomp w)).obj y))) (map b).obj θ d W,
      P C.U C.V C.τ C.q C.ι := by
  intro A₀ V₀ b₀ H n β vH q hβ pb hn hH hq hi hp I f hf edge c R' pt inc P hP
  rw [← hβ] at pb
  have aux := regularSpecialization_markedAssembly W δ V Z (proj.vcomp w) b θ F' v a r test
    CE sur cut d k dim H n β q pb hn hH hq hi hp
  obtain ⟨C,hU,hτ,hV,hq',hι⟩ := aux (by
    intro y f' j hj
    obtain ⟨ht,e,he,hb⟩ := pt y f' j hj
    refine ⟨ht,e,?_,hb⟩
    unfold R' at he
    rw [map_vcomp_map V.proj, map_vcomp_map p, map_vcomp_map p] at he
    rw [map_vcomp_map proj w]
    exact he)
  refine ⟨C,?_⟩
  subst H
  cases eq_of_heq hτ
  have transport : ∀ (Y : Scheme.{0}) (u : Y ⟶ C.U)
      (i : Spec (SpecializationFrame.tensorRing W.A W.G) ⟶ Y),
      Y = V₀ → HEq u q → HEq i inc → P C.U Y C.τ u i := by
    rintro _ _ _ rfl hu hi
    cases eq_of_heq hu
    cases eq_of_heq hi
    exact hP
  exact transport _ _ _ hV hq' hι

end HodgeAtoms.Stack
