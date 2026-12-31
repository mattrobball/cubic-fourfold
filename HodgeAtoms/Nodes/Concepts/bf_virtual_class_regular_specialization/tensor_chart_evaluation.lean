module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.evaluation
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.bundle_app_top
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.bundle_arrow
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.stabilized_values
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped TensorProduct Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map ι)
namespace HodgeAtoms.Stack

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The point-centre pullback and deformation equations imply the frame evaluation
on field points. This abbreviates the chart test with all its quantifiers. -/
abbrev SpecializationFrameTest {K : Type} [Field K]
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
    (r : Spec (.of S₀) ⟶ U) : Prop :=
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
    ∀ (y : Z.toSchPseudofunctor.CoGrothendieck) (f' : y ⟶ schemePointObject n)
      [IsAffine y.base] {L : Type} [Field L] (ν : Γ(y.base, ⊤) ≃+* L)
      (z₂ : (W.A.AssociatedGraded ⊗[A₀] W.G.AssociatedGraded) →+* L),
    let j₂ := (y.base.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom ν.symm.toRingHom)) ≫
      Spec.map (CommRingCat.ofHom z₂) ≫ Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.map (AlgHom.id A₀ W.A.AssociatedGraded) F').toRingHom)
    f'.base = j₂ ≫ q → IsIso (θ y).base ∧
      letI : IsAffine ((map V.proj).obj ((map π).obj y)).base := inferInstanceAs (IsAffine y.base)
      SpecializationFrameEvaluation W δ ((map V.proj).map ((map π).map f' ≫ β) ≫ a)
        (V.universal.1 (op ((map π).obj y))) (θ y) ν z₂

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Every field point of a tensor chart above a given bundle point evaluates
the universal section in the chosen specialization frame. -/
theorem regularSpecialization_chartEvaluation {K : Type} [Field K]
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
        (map t.left).obj ((map p).obj ((map V.proj).obj ((map π).obj y)))) :
    letI := W.W.isClosedImmersion
    letI := W.aff
    letI := W.affU
    let z := W.W.point
    let i := W.W.i
    let D := Γ(W.Ω, ⊤)
    ∀ {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [Module Γ(z.base, ⊤) A] [Module Γ(z.base, ⊤) B]
    [Module.Finite Γ(z.base, ⊤) A] [Module.Projective Γ(z.base, ⊤) A]
    [Module.Finite Γ(z.base, ⊤) B] [Module.Projective Γ(z.base, ⊤) B]
    (e : N.carrier.val.obj (op z) ≃ₗ[Γ(z.base, ⊤)] Module.Dual Γ(z.base, ⊤) A)
    (f : N₀.carrier.val.obj (op z) ≃ₗ[Γ(z.base, ⊤)] Module.Dual Γ(z.base, ⊤) B)
    (x : Fin W.n → A) (_ : ∀ a, ∑ i, e (W.s i) a • x i = a),
    let P := W.W.P
    let I := i.ker.ideal ⟨⊤,isAffineOpen_top P⟩
    let R := Γ(P, ⊤) ⧸ I
    letI : CommRing I.AssociatedGraded := inferInstanceAs (CommRing I.AssociatedGraded)
    letI : Algebra R I.AssociatedGraded := Ideal.AssociatedGraded.instAlgebraQuotient (I := I)
    letI : Module R I.AssociatedGraded := Algebra.toModule
    ∀ (k : R ≃+* Γ(z.base, ⊤)) (j : I.Cotangent ≃+ Γ(i.conormal.obj, ⊤)),
      (∀ a, k (Ideal.Quotient.mk I a) = i.appTop a) →
      (∀ y : I, j (I.toCotangent y) =
          Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv ⊤
            (i.pullbackSections i.ker.sheaf ⊤ (i.ker.sectionMk y
              ((Scheme.IdealSheafData.sections_eq_ideal i.ker ⟨⊤,isAffineOpen_top P⟩).ge y.property)))) →
      letI := Module.compHom A k.toRingHom
      letI := Module.compHom B k.toRingHom
      letI := Module.compHom D k.toRingHom
      ∀ (d : A →ₗ[R] B) (u : A →ₗ[R] I.Cotangent) (σ : D →ₗ[R] B × I.Cotangent)
        (g : B × I.Cotangent →ₗ[R] D),
        Function.Surjective ((d.prod u).coprod σ) →
        (∀ b a, e (δ.val.app (op z) b) a = f b (d a)) →
        (∀ a, g (d a, u a) = 0) → g.comp σ = LinearMap.id →
        (∀ y, g (0,y) = -Scheme.Modules.Hom.app W.δ ⊤ (j y)) → (∀ a, W.w a = j (u (x a))) →
    let Y := (MorphismProperty.Over.forget _ _ z.base).obj
      ((totalSpaceScheme z.base).obj (N.pullback z))
    letI := (Y.hom.appTop.hom.comp k.toRingHom).toAlgebra
    letI : IsAffineHom Y.hom := ((totalSpaceScheme z.base).obj (N.pullback z)).prop
    letI := isAffine_of_isAffineHom Y.hom
      ∀ (eqv : SymmetricAlgebra R A ≃ₐ[R] Γ(Y.left, ⊤))
        (F : SymmetricAlgebra R (A × D) →ₐ[R] (SymmetricAlgebra R B ⊗[R] I.AssociatedGraded)),
      (∀ a, F (SymmetricAlgebra.ι R (A × D) (a,0)) =
        SymmetricAlgebra.ι R B (d a) ⊗ₜ[R] (1 : I.AssociatedGraded) +
        (1 : SymmetricAlgebra R B) ⊗ₜ[R] Ideal.AssociatedGraded.ofCotangent I (u a)) →
      let S := Γ(P, ⊤)
      let T := SymmetricAlgebra R B ⊗[R] I.AssociatedGraded
      let A₀ := MvPolynomial (Fin W.q) S
      letI : CommRing W.A.AssociatedGraded := inferInstanceAs (CommRing W.A.AssociatedGraded)
      letI : Algebra A₀ W.A.AssociatedGraded := inferInstanceAs (Algebra A₀ W.A.AssociatedGraded)
      letI : Module A₀ W.A.AssociatedGraded := inferInstanceAs (Module A₀ W.A.AssociatedGraded)
      letI : CommRing W.G.AssociatedGraded := inferInstanceAs (CommRing W.G.AssociatedGraded)
      letI : Algebra A₀ W.G.AssociatedGraded := inferInstanceAs (Algebra A₀ W.G.AssociatedGraded)
      letI : Module A₀ W.G.AssociatedGraded := inferInstanceAs (Module A₀ W.G.AssociatedGraded)
      let _ : Algebra S T :=
        ((algebraMap R T).comp (Ideal.Quotient.mk I)).toAlgebra' (fun a x => Algebra.commutes (Ideal.Quotient.mk I a) x)
      ∀ (h : I ≤ W.G.comap MvPolynomial.C),
    letI : Algebra A₀ (SymmetricAlgebra R (A × D)) :=
      ((algebraMap R (SymmetricAlgebra R (A × D))).comp ((Ideal.Quotient.mk I).comp MvPolynomial.constantCoeff)).toAlgebra
      let aG : Algebra S W.G.AssociatedGraded :=
        ((algebraMap A₀ W.G.AssociatedGraded).comp MvPolynomial.C).toAlgebra' (fun _ x => mul_comm _ x)
      let _ : SMul S W.G.AssociatedGraded := aG.toSMul
      ∀ (E : T ≃ₐ[S] W.G.AssociatedGraded)
        (_ : ∀ z, E ((1 : SymmetricAlgebra R B) ⊗ₜ[R] z) =
          Ideal.AssociatedGraded.map MvPolynomial.C h z)
      (F' : SymmetricAlgebra R (A × D) →ₐ[A₀] W.G.AssociatedGraded)
      (_ : F'.toRingHom = E.toRingEquiv.toRingHom.comp F.toRingHom)
      (v : StackInGroupoids.Hom (schemeStack Y.left) V.total)
      (a : (map V.proj).obj (schemePointObject v) ⟶ z),
      (∀ {y : V.total.toSchPseudofunctor.CoGrothendieck} (f : y ⟶ schemePointObject v),
          ∃ φ : Over.mk ((map V.proj).map f ≫ a).base ⟶ Y, φ.left = f.base ∧
            V.universal.1 (op y) = bundleChartSection N ((map V.proj).map f ≫ a) φ) →
        (∀ {x : X.toSchPseudofunctor.CoGrothendieck} (a : x ⟶ z)
        (φ : Over.mk a.base ⟶ Y),
        letI := (a.base.appTop.hom.comp k.toRingHom).toAlgebra
        ∀ E : N.carrier.val.obj (op x) ≃+ (A →ₗ[R] Γ(x.base, ⊤)),
          (∀ (m : N.carrier.val.obj (op z)) (r : Γ(x.base, ⊤)) b,
            E (r • (show N.carrier.val.obj (op x) from N.carrier.val.map a.op m)) b =
              r * a.base.appTop (e m b)) →
          ∀ b, -(E (bundleChartSection N a φ) b) = φ.left.appTop (eqv (SymmetricAlgebra.ι R A b))) →
        let g₁ := (SymmetricAlgebra.lift ((SymmetricAlgebra.ι R (A × D)).comp
          (LinearMap.inl R A D))).comp eqv.symm.toAlgHom
        let r := Spec.map (CommRingCat.ofHom g₁.toRingHom) ≫ Y.left.isoSpec.inv
    let S₀ := SymmetricAlgebra R (A × D)
    SpecializationFrameTest W δ V Z π b θ F' v a r := by
  let := W.W.isClosedImmersion
  let := W.aff
  let := W.affU
  intro z i D A B _ _ _ _ _ _ _ _ e f x hx P I R k j hk hj
  let := Module.compHom A k.toRingHom
  let := Module.compHom B k.toRingHom
  let := Module.compHom D k.toRingHom
  intro d u σ g sur hd hz hs hg hv Y
  let := (Y.hom.appTop.hom.comp k.toRingHom).toAlgebra
  let : IsAffineHom Y.hom := ((totalSpaceScheme z.base).obj (N.pullback z)).prop
  let := isAffine_of_isAffineHom Y.hom
  intro eqv F hF S T A₀ alg h aG sm E ez F' ef v a ev he g₁ r S₀
  unfold SpecializationFrameTest
  intro A₁ V₀ b₀ H n β q pb
  intro I₀ f₀ hf edge c R' pt y f' hy L _ ν z₂ j₂ hq
  obtain ⟨ht, e₀, h₀, h₁⟩ := pt y f' j₂ hq
  let l := (map π).map f' ≫ β
  let t₀ := (map V.proj).map l ≫ a
  obtain ⟨φ, hφ, hm⟩ := ev l
  have eq : φ.left = j₂ ≫ b₀ ≫ r := by
    rw [hφ]
    change f'.base ≫ β.base = _
    rw [hq, Category.assoc, pb.w]
  let : Algebra A₀ S₀ :=
    ((algebraMap R S₀).comp ((Ideal.Quotient.mk I).comp MvPolynomial.constantCoeff)).toAlgebra
  let : IsAffine ((map V.proj).obj ((map π).obj y)).base := hy
  let : IsAffine z.base := W.affU
  let : CommRing T := Algebra.TensorProduct.instCommRing (R := R) (A := SymmetricAlgebra R B) (B := I.AssociatedGraded)
  have hval := regularSpecialization_bundleAppTop (T := T) (X := y.base) (Y := Y.left) W.A W.G F' E.toRingEquiv.toRingHom
    F.toRingHom ef ν z₂ g₁.toRingHom φ.left eq
  let d₁ : Γ(i.conormal.obj, ⊤) →ₗ[Γ(z.base, ⊤)] D := (W.δ.val.app (op ⊤)).hom
  refine ⟨ht.symm ▸ inferInstanceAs (IsIso (𝟙 y.base)), ?_⟩
  refine regularSpecialization_evaluation W δ t₀ _ (θ y) ν z₂ F' ?_ e₀ ?_ ?_
  · have sv := (regularSpecialization_stabilizedValues (A := A) (B := B) (D := D) (z := z) (P := P) (n := W.n) δ t₀ e f W.s x hx i k j hk hj d u σ g
      sur hd hz hs d₁ W.w (fun y => hg y) hv (V.universal.1 (op ((map π).obj y))) eqv φ F W.q W.A W.G h)
    with_reducible have sv' := sv E ez
    refine (sv'
      (ν.symm.toRingHom.comp z₂) hF hval ?_)
    rw [hm]
    exact he t₀ φ
  · rw [h₀]
    unfold R' t₀ l edge
    simp only [Functor.map_comp, Category.assoc]
  · rw [ht, Category.id_comp]
    exact h₁
end HodgeAtoms.Stack
