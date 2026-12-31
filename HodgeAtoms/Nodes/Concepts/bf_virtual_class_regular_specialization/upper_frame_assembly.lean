module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.upper_frame_lift
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.upper_assembly
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.upper_factor
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chart_dm
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.pulled_frame.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.frame_square
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_chart_eval

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open Pseudofunctor.CoGrothendieck (map)
open scoped TensorProduct AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open HodgeAtoms.doubleExtRees
attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

set_option backward.isDefEq.respectTransparency false in
/-- The strict upper axis inside the product chart. -/
noncomputable def regularSpecialization_upperAxisMap
    {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (I J : Ideal R)
    (F : S →ₐ[R] J.AssociatedGraded) :
    letI : CommRing I.AssociatedGraded := inferInstanceAs (CommRing I.AssociatedGraded)
    letI : Algebra R I.AssociatedGraded := inferInstanceAs (Algebra R I.AssociatedGraded)
    Spec (.of (J.map (algebraMap R I.AssociatedGraded)).AssociatedGraded) ⟶
      Spec (.of (I.AssociatedGraded ⊗[R] S)) := by
  let : CommRing I.AssociatedGraded := inferInstanceAs (CommRing I.AssociatedGraded)
  let : Algebra R I.AssociatedGraded := inferInstanceAs (Algebra R I.AssociatedGraded)
  let : CommRing J.AssociatedGraded := inferInstanceAs (CommRing J.AssociatedGraded)
  let : Algebra R J.AssociatedGraded := inferInstanceAs (Algebra R J.AssociatedGraded)
  let M : Ideal (doubleExtRees I J) := Ideal.span {u I J, v I J}
  let t : Spec (.of (doubleExtRees I J ⧸ M)) ⟶ Spec (.of (I.AssociatedGraded ⊗[R] S)) :=
    Spec.map (CommRingCat.ofHom (tensorToQuot I J).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id R I.AssociatedGraded) F).toRingHom)
  exact Spec.map (CommRingCat.ofHom (toLeftAssocGradedLift I J)) ≫ t

set_option backward.isDefEq.respectTransparency false in
/-- The chart map is the strict-axis inclusion followed by the common
zero fibre map to the stabilized product. -/
theorem regularSpecialization_upperAxisMap_eq
    {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (I J : Ideal R)
    (F : S →ₐ[R] J.AssociatedGraded) :
    letI : CommRing I.AssociatedGraded := inferInstanceAs (CommRing I.AssociatedGraded)
    letI : Algebra R I.AssociatedGraded := inferInstanceAs (Algebra R I.AssociatedGraded)
  letI : CommRing J.AssociatedGraded := inferInstanceAs (CommRing J.AssociatedGraded)
  letI : Algebra R J.AssociatedGraded := inferInstanceAs (Algebra R J.AssociatedGraded)
  let M : Ideal (doubleExtRees I J) := Ideal.span {u I J, v I J}
  let t : Spec (.of (doubleExtRees I J ⧸ M)) ⟶ Spec (.of (I.AssociatedGraded ⊗[R] S)) :=
    Spec.map (CommRingCat.ofHom (tensorToQuot I J).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id R I.AssociatedGraded) F).toRingHom)
  regularSpecialization_upperAxisMap I J F = Spec.map (CommRingCat.ofHom (toLeftAssocGradedLift I J)) ≫ t := by rfl

/-- Restricting the stabilized chart to the centre kills its ambient ideal,
since constant polynomials act by the original scalar map. -/
theorem regularSpecialization_upperCentreFactor {U C P Q Y : Scheme.{0}} [IsAffine P] [IsAffine Y]
    {i : U ⟶ P} {i' : C ⟶ Q} {j : Q ⟶ P} {h : C ⟶ U} [AlgebraicGeometry.IsClosedImmersion j]
    (sq : IsPullback i' h j i) (v : Y ⟶ U) (I : Ideal Γ(P, ⊤))
    {S₀ : Type} [CommRing S₀] [Algebra (Γ(P, ⊤) ⧸ I) S₀]
    (k : (Γ(P, ⊤) ⧸ I) ≃+* Γ(U, ⊤))
    (ha : ∀ x, k (Ideal.Quotient.mk I x) = i.appTop x) (q : ℕ) :
    let R := Γ(P, ⊤) ⧸ I
    let A₀ := MvPolynomial (Fin q) Γ(P, ⊤)
    let I₀ := (j.ker.ideal ⟨⊤, isAffineOpen_top P⟩).map (MvPolynomial.C : Γ(P, ⊤) →+* A₀)
    letI : Algebra A₀ S₀ :=
      ((algebraMap R S₀).comp ((Ideal.Quotient.mk I).comp MvPolynomial.constantCoeff)).toAlgebra
    let L := I₀.map (algebraMap A₀ S₀)
    let σ₀ := Ideal.Quotient.mk L
    letI := (v.appTop.hom.comp k.toRingHom).toAlgebra
    ∀ (g : Γ(Y, ⊤) →ₐ[R] S₀),
      let r := Spec.map (CommRingCat.ofHom g.toRingHom) ≫ Y.isoSpec.inv
      ∀ (Z : Scheme.{0}) [IsAffine Z] (y : Z ⟶ Spec (.of (S₀ ⧸ L))),
        ∃ u : Z ⟶ C, u ≫ h = ((y ≫ Spec.map (CommRingCat.ofHom σ₀)) ≫ r) ≫ v := by
  intro R A₀ I₀
  let : Algebra A₀ S₀ :=
    ((algebraMap R S₀).comp ((Ideal.Quotient.mk I).comp MvPolynomial.constantCoeff)).toAlgebra
  intro L σ₀
  let := (v.appTop.hom.comp k.toRingHom).toAlgebra
  intro g r Z _ y
  refine regularSpecialization_upperFactor sq v k.toRingHom (Ideal.Quotient.mk I) ha g σ₀ ?_ Z y
  intro z hz
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  have hh : algebraMap R S₀ (Ideal.Quotient.mk I z) = algebraMap A₀ S₀ (MvPolynomial.C z) := by
    change _ = algebraMap R S₀ (Ideal.Quotient.mk I (MvPolynomial.constantCoeff (MvPolynomial.C z : A₀)))
    rw [MvPolynomial.constantCoeff_C]
  rw [hh]
  exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem MvPolynomial.C hz)

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Apply the upper marking to the transported split frames, deriving both
the local equation lifting and the factorization through the centre. -/
theorem regularSpecialization_upperFrameAssembly
    {K : Type} [Field K]
    {X X' Base Base' : StackOver (Spec (CommRingCat.of K))} {b b' : ℤ} {r₁ r₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hX' : IsSeparatedDMFiniteType X')
    (hB : SmoothAlgebraicStackOfDimension Base b) (hB' : SmoothAlgebraicStackOfDimension Base' b')
    (p : StackOver.Hom X Base) (p' : StackOver.Hom X' Base')
    (bmap : StackOver.Hom X' X) (j : StackOver.Hom Base' Base)
    (cell : (bmap.left ≫ p.left : X'.X.toSchPseudofunctor ⟶ Base.X.toSchPseudofunctor) ≅ p'.left ≫ j.left)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (hr : E.HasRanks r₁ r₀) (basecart : IsObstructionBaseChangeSquare p p' bmap j cell)
    (cot : RelativeDmCotangentPresentation p'.left)
    (N N₀ : StackFiniteLocallyFreeModule X.X) (g : N₀.carrier ⟶ N.carrier)
    (Q : GlobalTwoTermPresentation X.X hX.1 (DerivedCategory.Q.obj E.resolution))
    (b₀ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
        (stackFiniteLocallyFree_toEtale N₀) ≅ Q.zero.dual)
    (b₁ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
        (stackFiniteLocallyFree_toEtale N) ≅ Q.neg.dual)
    (hb : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).map
          (stackFiniteLocallyFree_toEtaleMap g) ≫ b₁.hom =
        b₀.hom ≫ (MonoidalClosed.pre Q.differential).app
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing X.X.toSchPseudofunctor))))
    (rank : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (N.pullback x).rank t = r₁)
    (a : SmoothAtlas Base.X.toSchPseudofunctor)
    (c : RelativeConeEmbeddingChart p.left) [AlgebraicGeometry.IsClosedImmersion c.i] [IsAffine c.U] [IsAffine c.P]
    (M : c.U.Modules) [M.IsQuasicoherent] (d : c.i.conormal.obj ⟶ M)
    (hd : IsChartCotangentDifferential hB.1 a c M d)
    (hj : IsClosedImmersion j.left) {C : RelativeConeEmbeddingChart p'.left}
    (sq : RelativeChartSquare (g := bmap.left) (i := j.left) cell c C (fun _ => True))
    [IsAffine C.P] [AlgebraicGeometry.IsClosedImmersion sq.r] [AlgebraicGeometry.IsClosedImmersion C.i]
    (cart : IsTwoCartesian C.toTarget (schemeStackMap sq.r) j.left c.toTarget)
    {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module Γ(c.U, ⊤) A] [Module Γ(c.U, ⊤) B]
    [Module.Finite Γ(c.U, ⊤) A] [Module.Projective Γ(c.U, ⊤) A]
    [Module.Finite Γ(c.U, ⊤) B] [Module.Projective Γ(c.U, ⊤) B]
    (l : N.carrier.val.obj (op c.point) ≃ₗ[Γ(c.U, ⊤)] Module.Dual Γ(c.U, ⊤) A)
    (j₀ : N₀.carrier.val.obj (op c.point) ≃ₗ[Γ(c.U, ⊤)] Module.Dual Γ(c.U, ⊤) B)
    {n : ℕ} (s : Fin n → N.carrier.val.obj (op c.point))
    (w : Fin n → Γ(c.i.conormal.obj, ⊤)) (a₀ : Fin n → A)
    (ha : ∀ x, ∑ i, l (s i) x • a₀ i = x)
    [IsIntegral C.P] [IsIntegral c.P]
    (p₀ : c.P ⟶ Spec (.of K)) [Smooth p₀] {m h : ℕ} (x₀ : C.P)
    (hx₀ : TauCeti.topologicalKrullDimAt C.P x₀ = ↑(m : ℕ∞))
    (hy₀ : TauCeti.topologicalKrullDimAt c.P (sq.r x₀) = ↑((m + h : ℕ) : ℕ∞))
    (gen : Fin h → Γ(c.P, ⊤))
    (hgen : ∀ i, gen i ∈ sq.r.ker.ideal ⟨⊤, isAffineOpen_top c.P⟩)
    (span : sq.r.ker.ideal ⟨⊤, isAffineOpen_top c.P⟩ ≤ Ideal.span (Set.range gen))
    {H P₀ : StackOver (Spec (.of K))} (pr : StackOver.Hom H P₀)
    (hg : IsClosedImmersion bmap.left)
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r₁ N)
    (U : AlgebraicVectorBundleTotalSpaceZeroSection X'.X hX'.1 r₁ (stackFiniteLocallyFree_pullback bmap.left N))
    (t : StackInGroupoids.Hom U.total V.total) (f : StackInGroupoids.Hom U.total P₀.X)
    (π : StackInGroupoids.Hom P₀.X V.total) (Z₀ : ClosedSubstack P₀.X)
    (ht : t.vcomp V.proj = U.proj.vcomp bmap.left)
    (hs : ∀ y : U.total.toSchPseudofunctor.CoGrothendieck,
      HEq (V.universal.1 (op ((map t).obj y))) (U.universal.1 (op y)))
    (hf : f.IsFiberwiseEquiv)
    (ei : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (f.vcomp π) t))
    (CE : ClosedSubstack V.total) :
      let split := fun (X : StackInGroupoids.{0}) (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (Y : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) =>
        let R := structureSheafCommRing X.toSchPseudofunctor
        ∃ (k : ℕ)
          (ι : Fin k → (SheafOfModules.unit ((ringCatSheaf R).over Z) ⟶ Y.over Z))
          (π : Fin k → (Y.over Z ⟶ SheafOfModules.unit ((ringCatSheaf R).over Z))),
          ∑ i, π i ≫ ι i = 𝟙 _
      let Good := fun (W : RelativeConeEmbeddingChart p.left) (n : ℕ)
        (w : letI := W.isClosedImmersion; Fin n → Γ(W.i.conormal.obj, ⊤))
        (s : Fin n → N.carrier.val.obj (op W.point)) =>
        IsConormalFrame hX.1 hB.1 E.presentation Q.differential (Q.iso.hom ≫ E.morphism) N b₁ W w s ∧
        IsAffine W.U ∧ IsAffine W.P ∧
        split X.X (normalSheafChartEtaleObject W).object Q.zero
      let Upper := fun (C : RelativeConeEmbeddingChart p'.left) (n : ℕ)
        (v : letI := C.isClosedImmersion; Fin n → Γ(C.i.conormal.obj, ⊤))
        (u : Fin n → (stackFiniteLocallyFree_pullback bmap.left N).carrier.val.obj (op C.point)) =>
        ∃ (W : RelativeConeEmbeddingChart p.left)
          (sq : RelativeChartSquare (g := bmap.left) (i := j.left) cell W C (fun _ => True))
          (w : letI := W.isClosedImmersion; Fin n → Γ(W.i.conormal.obj, ⊤))
          (s : Fin n → N.carrier.val.obj (op W.point)),
          Good W n w s ∧ v = (fun k => sq.conormalSection (w k)) ∧
            u = (fun k => N.carrier.val.map sq.pointMap.op (s k))
      Good c n w s →
      (∀ x : X'.X.toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology x.base,
        ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f →
          ∃ C n v u, Upper C n v u ∧ Nonempty (restrictPoint x f ⟶ C.point)) →
    (∀ y : U.total.toSchPseudofunctor.CoGrothendieck,
      (Z₀.inverseImage f).objects.prop ⟨op y.base⟩ y.fiber ↔
        conePointSieve (stackFiniteLocallyFree_pullbackMap bmap.left g) Upper ((map U.proj).obj y)
          (U.universal.1 (op y)) ∈ Scheme.fppfTopology y.base) →
    let P := Γ(c.P, ⊤)
    let I := c.i.ker.ideal ⟨⊤, isAffineOpen_top c.P⟩
    let R := P ⧸ I
    letI : CommRing I.AssociatedGraded := inferInstanceAs (CommRing I.AssociatedGraded)
    letI : Algebra R I.AssociatedGraded := Ideal.AssociatedGraded.instAlgebraQuotient (I := I)
    letI : Module R I.AssociatedGraded := Algebra.toModule
    let _J := C.i.ker.ideal ⟨⊤, isAffineOpen_top C.P⟩
    let D := Γ(M, ⊤)
    ∀ (κ : R ≃+* Γ(c.U, ⊤)) (_ : ∀ r, κ (Ideal.Quotient.mk I r) = c.i.appTop r),
    letI := Module.compHom D κ.toRingHom
    letI := Module.compHom A κ.toRingHom
    letI := Module.compHom B κ.toRingHom
    ∀
      (δ : A →ₗ[R] B) (u : A →ₗ[R] I.Cotangent) (e : I.Cotangent ≃+ Γ(c.i.conormal.obj, ⊤))
      (σ : D →ₗ[R] B × I.Cotangent)
      (F : SymmetricAlgebra R (A × D) →ₐ[R] (SymmetricAlgebra R B ⊗[R] I.AssociatedGraded))
      (_ : Function.Surjective F)
      (_ : ∀ x, F (SymmetricAlgebra.ι R (A × D) x) =
        SymmetricAlgebra.ι R B ((δ.prod u).coprod σ x).1 ⊗ₜ[R] (1 : I.AssociatedGraded) +
        (1 : SymmetricAlgebra R B) ⊗ₜ[R] Ideal.AssociatedGraded.ofCotangent I
          ((δ.prod u).coprod σ x).2)
      (_ : ∀ x : I, e (I.toCotangent x) =
        Scheme.Modules.Hom.app c.i.conormalObjIsoPullbackKer.inv ⊤
          (c.i.pullbackSections c.i.ker.sheaf ⊤ (c.i.ker.sectionMk x.val
            ((Scheme.IdealSheafData.sections_eq_ideal c.i.ker ⟨⊤, isAffineOpen_top c.P⟩).ge x.property))))
      (_ : Function.Surjective ((δ.prod u).coprod σ))
      (_ : ∀ i, w i = e (u (a₀ i)))
      (_ : ∀ t x, l (g.val.app (op c.point) t) x = j₀ t (δ x))
      (g₀ : B × I.Cotangent →ₗ[R] D) (_ : ∀ x, g₀ (δ x, u x) = 0)
      (_ : g₀.comp σ = LinearMap.id) (_ : ∀ y, g₀ (0, y) = -Scheme.Modules.Hom.app d ⊤ (e y)),
    ∀ {q : ℕ} (_basis : Module.Basis (Fin q) R B),
      letI : CommRing (SymmetricAlgebra R B ⊗[R] I.AssociatedGraded) :=
        Algebra.TensorProduct.instCommRing (R := R) (A := SymmetricAlgebra R B) (B := I.AssociatedGraded)
    let Y := (MorphismProperty.Over.forget _ _ c.point.base).obj
      ((totalSpaceScheme c.point.base).obj (N.pullback c.point))
    letI := (Y.hom.appTop.hom.comp κ.toRingHom).toAlgebra
    letI : IsAffineHom Y.hom := ((totalSpaceScheme c.point.base).obj (N.pullback c.point)).prop
    letI := isAffine_of_isAffineHom Y.hom
    ∀ (v₀ : StackInGroupoids.Hom (schemeStack Y.left) V.total)
      (eqv : SymmetricAlgebra R A ≃ₐ[R] Γ(Y.left, ⊤)),
      (∀ (S : Scheme.{0}) (w : S ⟶ Y.left),
        let y : V.total.toSchPseudofunctor.CoGrothendieck :=
          ⟨S, (v₀.app ⟨op S⟩).toFunctor.obj ⟨⟨w⟩⟩⟩
        ∃ (a : (map V.proj).obj y ⟶ c.point) (φ : Over.mk a.base ⟶ Y),
          φ.left = w ∧ V.universal.1 (op y) = bundleChartSection N a φ) →
        (∀ {x : X.X.toSchPseudofunctor.CoGrothendieck} (a : x ⟶ c.point)
        (φ : Over.mk a.base ⟶ Y),
        letI := (a.base.appTop.hom.comp κ.toRingHom).toAlgebra
        ∀ E : N.carrier.val.obj (op x) ≃+ (A →ₗ[R] Γ(x.base, ⊤)),
          (∀ (m : N.carrier.val.obj (op c.point)) (r : Γ(x.base, ⊤)) b,
            E (r • (show N.carrier.val.obj (op x) from N.carrier.val.map a.op m)) b =
              r * a.base.appTop (l m b)) →
          ∀ b, -(E (bundleChartSection N a φ) b) = φ.left.appTop (eqv (SymmetricAlgebra.ι R A b))) →
        let g₁ := (SymmetricAlgebra.lift ((SymmetricAlgebra.ι R (A × D)).comp
          (LinearMap.inl R A D))).comp eqv.symm.toAlgHom
        let r := Spec.map (CommRingCat.ofHom g₁.toRingHom) ≫ Y.left.isoSpec.inv
    let S₀ := SymmetricAlgebra R (A × D)
    let T := SymmetricAlgebra R B ⊗[R] I.AssociatedGraded
    (∀ (Y₀ : Scheme.{0}) (y : Y₀ ⟶ Spec (.of S₀)),
      CE.objects.prop ⟨op Y₀⟩ ((((schemeStackMap r).vcomp v₀).app ⟨op Y₀⟩).toFunctor.obj ⟨⟨y⟩⟩) ↔
        ∃ z : Y₀ ⟶ Spec (.of T), z ≫ Spec.map (CommRingCat.ofHom F.toRingHom) = y) →
    let A₀ := MvPolynomial (Fin q) P
    let I₀ := (sq.r.ker.ideal ⟨⊤, isAffineOpen_top c.P⟩).map (MvPolynomial.C : P →+* A₀)
    let J₀ := I.map MvPolynomial.C ⊔ MvPolynomial.idealOfVars (Fin q) P
    letI : Algebra A₀ S₀ :=
      ((algebraMap R S₀).comp ((Ideal.Quotient.mk I).comp MvPolynomial.constantCoeff)).toAlgebra
    let _ : Algebra P T :=
      ((algebraMap R T).comp (Ideal.Quotient.mk I)).toAlgebra' (fun a x => Algebra.commutes (Ideal.Quotient.mk I a) x)
    let aJ : Algebra P J₀.AssociatedGraded :=
      ((algebraMap A₀ J₀.AssociatedGraded).comp MvPolynomial.C).toAlgebra' (fun _ x => mul_comm _ x)
    let _ : SMul P J₀.AssociatedGraded := aJ.toSMul
    letI : CommRing I₀.AssociatedGraded := inferInstanceAs (CommRing I₀.AssociatedGraded)
    letI : Algebra A₀ I₀.AssociatedGraded := inferInstanceAs (Algebra A₀ I₀.AssociatedGraded)
    letI : CommRing J₀.AssociatedGraded := inferInstanceAs (CommRing J₀.AssociatedGraded)
    letI : Algebra A₀ J₀.AssociatedGraded := inferInstanceAs (Algebra A₀ J₀.AssociatedGraded)
    ∃ (E : T ≃ₐ[P] J₀.AssociatedGraded) (F' : S₀ →ₐ[A₀] J₀.AssociatedGraded),
      (∀ z : I.AssociatedGraded, E ((1 : SymmetricAlgebra R B) ⊗ₜ[R] z) =
        Ideal.AssociatedGraded.map MvPolynomial.C (show I ≤ J₀.comap MvPolynomial.C from
          Ideal.map_le_iff_le_comap.mp le_sup_left) z) ∧
      Function.Surjective F' ∧ F'.toRingHom = E.toRingEquiv.toRingHom.comp F.toRingHom ∧
      (∀ (Y₀ : Scheme.{0}) (y : Y₀ ⟶ Spec (.of S₀)),
        CE.objects.prop ⟨op Y₀⟩ ((((schemeStackMap r).vcomp v₀).app ⟨op Y₀⟩).toFunctor.obj ⟨⟨y⟩⟩) ↔
          ∃ z : Y₀ ⟶ Spec (.of J₀.AssociatedGraded), z ≫ Spec.map (CommRingCat.ofHom F'.toRingHom) = y) ∧
      let L := I₀.map (algebraMap A₀ S₀)
      let σ₀ := Ideal.Quotient.mk L
      let V₀ := Spec (.of (I₀.AssociatedGraded ⊗[A₀] S₀))
      ∀ (d' : S₀ ⧸ L →+* (I₀.AssociatedGraded ⊗[A₀] S₀))
        (_ : d'.comp σ₀ = Algebra.TensorProduct.includeRight.toRingHom)
        (p₁ : StackInGroupoids.Hom (schemeStack (Spec (.of (S₀ ⧸ L)))) P₀.X),
        Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (p₁.vcomp π)
          ((schemeStackMap (Spec.map (CommRingCat.ofHom σ₀) ≫ r)).vcomp v₀)) →
        ∀ (x : StackInGroupoids.Hom (schemeStack V₀) H.X),
        Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
          (x.vcomp pr.left) ((schemeStackMap (Spec.map (CommRingCat.ofHom d'))).vcomp p₁)) →
        let E₀ := Spec (.of (J₀.map (algebraMap A₀ I₀.AssociatedGraded)).AssociatedGraded)
        let Z' := Z₀.inverseImage pr.left
        ∃ b : StackInGroupoids.Hom (schemeStack E₀) Z'.toStack,
          IsTwoCartesian b (schemeStackMap (regularSpecialization_upperAxisMap I₀ J₀ F')) (Z'.inclusionOver H).left x := by
  intro split Good Upper good cover hz
  let : IsAffine C.U := isAffine_of_isAffineHom C.i
  have hw : Upper C n (fun k => sq.conormalSection (w k))
      (fun k => N.carrier.val.map sq.pointMap.op (s k)) := ⟨c, sq, w, s, good, rfl, rfl⟩
  with_reducible have lift := (regularSpecialization_upperFrameLift (K := K) (X := X) (X' := X')
    (Base := Base) (Base' := Base') (r₁ := r₁) (r₀ := r₀) hX hX' hB hB' p p' bmap j cell E hr basecart cot
    N N₀ g Q b₀ b₁ hb rank C cover n _ _ hw)
  have alg := hB.1
  have dx := hX.1
  have dx₁ := hX'.1
  with_reducible have step := (regularSpecialization_upperAssembly (X := X.X) (X' := X'.X) (S := Base.X) (S' := Base'.X)
    (p := p.left) (p' := p'.left) (b := bmap.left) (j := j.left) (cell := cell)
    (A := A) (B := B) (N := N) (N₀ := N₀) (n := n) (C := C) (ambient := fun _ => True)
    (K := K) (m := m) (h := h) (H := H) (P₀ := P₀) (hX := dx) (hX' := dx₁) (rank := r₁)
    alg a c M d hd hj sq cart g l j₀ s w a₀ ha
    p₀ x₀ hx₀ hy₀ gen hgen span pr Upper hw lift hg V U t f π Z₀ ht hs hf ei hz CE)
  intro P I R J D κ hκ
  let : CommRing I.AssociatedGraded := inferInstanceAs (CommRing I.AssociatedGraded)
  let : Algebra R I.AssociatedGraded := Ideal.AssociatedGraded.instAlgebraQuotient (I := I)
  let : Module R I.AssociatedGraded := Algebra.toModule
  let := Module.compHom D κ.toRingHom
  let := Module.compHom A κ.toRingHom
  let := Module.compHom B κ.toRingHom
  intro δ u e σ F hF hι he hep hw₀ hg₀ g₀ hz₀ hs₀ hd₀ q basis
  let : CommRing (SymmetricAlgebra R B ⊗[R] I.AssociatedGraded) :=
    Algebra.TensorProduct.instCommRing (R := R) (A := SymmetricAlgebra R B) (B := I.AssociatedGraded)
  intro Y
  let := (Y.hom.appTop.hom.comp κ.toRingHom).toAlgebra
  let : IsAffineHom Y.hom := ((totalSpaceScheme c.U).obj (N.pullback c.point)).prop
  let := isAffine_of_isAffineHom Y.hom
  intro v₀ eqv ev htest g₁ r S₀ T lower
  with_reducible have core := step κ hκ δ u e σ F hF hι he hep hw₀ hg₀ g₀ hz₀ hs₀ hd₀ (q := q) basis
  intro A₀ I₀ J₀
  let : Algebra A₀ S₀ :=
    ((algebraMap R S₀).comp ((Ideal.Quotient.mk I).comp MvPolynomial.constantCoeff)).toAlgebra
  intro aT aJ sm
  let : CommRing I₀.AssociatedGraded := inferInstanceAs (CommRing I₀.AssociatedGraded)
  let : Algebra A₀ I₀.AssociatedGraded := inferInstanceAs (Algebra A₀ I₀.AssociatedGraded)
  let : CommRing J₀.AssociatedGraded := inferInstanceAs (CommRing J₀.AssociatedGraded)
  let : Algebra A₀ J₀.AssociatedGraded := inferInstanceAs (Algebra A₀ J₀.AssociatedGraded)
  have res := core v₀ eqv ev htest lower
  refine Exists.imp (fun E' h₁ => Exists.imp (fun F' h₂ => ?_) h₁) res
  refine And.imp_right (And.imp_right (And.imp_right (And.imp_right ?_))) h₂
  intro upper L σ₀ V₀ d' ed p₁ hp x hx
  unfold regularSpecialization_upperAxisMap
  with_reducible refine upper d' ed p₁ hp ?_ x hx
  exact regularSpecialization_upperCentreFactor (P := c.P) (Q := C.P) (S₀ := S₀)
    sq.isPullback Y.hom I κ hκ q g₁
end HodgeAtoms.Stack
