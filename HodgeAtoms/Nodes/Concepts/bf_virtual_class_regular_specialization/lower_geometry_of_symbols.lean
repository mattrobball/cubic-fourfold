module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.left_marking
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.embedding_of_pushout
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.symbol_flat_pushout
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.deformation_data

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped TensorProduct Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open HodgeAtoms.doubleExtRees

set_option backward.isDefEq.respectTransparency false in
/-- The strict lower axis is the specialized closed substack followed by
the refined Gysin embedding. The ambient chart is allowed to be nonflat when
the equations give the expected dimension drop before flat extension. -/
theorem regularSpecialization_lowerGeometryOfSymbols {K : Type} [Field K]
    {Y' Y Z : StackOver (Spec (CommRingCat.of K))}
    {i : StackOver.Hom Y' Y} {g : StackOver.Hom Z Y} {d : ℕ}
    {hW : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g i)}
    (G : RefinedGysinGeometry i g d hW) (hsep : dmFiniteTypeProperStacks.IsSeparatedStack Y')
    {T₀ T : Over (Spec (CommRingCat.of K))}
    {t₀ : StackOver.Hom (schemeOverStack T₀) Y} {t : StackOver.Hom (schemeOverStack T) Z}
    {U₀ U : Scheme.{0}} {k₀ : U₀ ⟶ T₀.left} {k : U ⟶ T.left}
    [AlgebraicGeometry.IsClosedImmersion k₀] [AlgebraicGeometry.IsClosedImmersion k]
    {r : T.left ⟶ T₀.left} {h : U ⟶ U₀} (sq : IsPullback k h r k₀)
    (er : @Iso _ Pseudofunctor.StrongTrans.homCategory
      ((schemeStackMap r).vcomp t₀.left) (t.left.vcomp g.left))
    [IsAffine T.left] [IsAffine T₀.left]
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t.left)
    (ht₀ : IsRepresentableWith (HoldsViaSome @Etale) t₀.left)
    (j : StackInGroupoids.Hom (schemeStack U) (StackOver.twoFibreProduct g i).X)
    (j₀ : StackInGroupoids.Hom (schemeStack U₀) Y'.X)
    (hj : IsTwoCartesian j (schemeStackMap k) (StackOver.twoFibreProductFst g i).left t.left)
    (hj₀ : IsTwoCartesian j₀ (schemeStackMap k₀) i.left t₀.left)
    {H : Scheme.{0}} (n : StackInGroupoids.Hom (schemeStack H) G.bundle.total) (π : H ⟶ U)
    (hn : IsTwoCartesian n (schemeStackMap π) G.bundle.proj j)
    (P : ClosedSubstack G.deformation.total.X)
    (flat : IsFlatMorphismDMStacks ((P.inclusionOver G.deformation.total).left.vcomp G.deformation.parameter))
    (CE : ClosedSubstack Z.X)
    (eq : P.inverseImage (G.deformation.zero.openComplement G.deformation.total).2.left =
      CE.inverseImage G.deformation.openProjection.left)
    {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (I J : Ideal R)
    (a : Γ(T₀.left, ⊤) →+* R) (f : Γ(T.left, ⊤) →+* S)
    {X P₀ : Scheme.{0}} [IsIntegral X] [IsIntegral P₀] [IsAffine X] [IsAffine P₀]
    (ι₀ : X ⟶ P₀) [AlgebraicGeometry.IsClosedImmersion ι₀] (p : P₀ ⟶ Spec (CommRingCat.of K)) [Smooth p]
    {m c : ℕ} (x₀ : X) (hx : TauCeti.topologicalKrullDimAt X x₀ = ↑(m : ℕ∞))
    (hy : TauCeti.topologicalKrullDimAt P₀ (ι₀ x₀) = ↑((m + c : ℕ) : ℕ∞))
    (g₀ : Γ(T₀.left, ⊤) →+* Γ(P₀, ⊤)) (b₀ : Γ(P₀, ⊤) →+* R)
    (fb : b₀.Flat) (ea₀ : a = b₀.comp g₀)
    (eι : ι₀.ker.ideal ⟨⊤, isAffineOpen_top P₀⟩ = (k₀.ker.ideal ⟨⊤, isAffineOpen_top T₀.left⟩).map g₀)
    (z : Fin c → Γ(T₀.left, ⊤)) (hz : ∀ i, z i ∈ (k₀.ker.ideal ⟨⊤, isAffineOpen_top T₀.left⟩)) (gen : (k₀.ker.ideal ⟨⊤, isAffineOpen_top T₀.left⟩) ≤ Ideal.span (Set.range z))
    (ff : f.Flat) (sm : Smooth (Spec.map (CommRingCat.ofHom f)))
    (w : f.comp r.appTop.hom = (algebraMap R S).comp a) :
    letI : CommRing I.AssociatedGraded := inferInstanceAs (CommRing I.AssociatedGraded)
    letI : Algebra R I.AssociatedGraded := inferInstanceAs (Algebra R I.AssociatedGraded)
    letI : CommRing J.AssociatedGraded := inferInstanceAs (CommRing J.AssociatedGraded)
    letI : Algebra R J.AssociatedGraded := inferInstanceAs (Algebra R J.AssociatedGraded)
    let B := doubleExtRees I J
    let M : Ideal B := Ideal.span {u I J, v I J}
    let L := I.map (algebraMap R S)
    let K := I.map (algebraMap R J.AssociatedGraded)
    let V := Spec (.of (I.AssociatedGraded ⊗[R] S))
    let D := Spec (.of K.AssociatedGraded)
    let i : D ⟶ Spec (.of (B ⧸ M)) := Spec.map (CommRingCat.ofHom (toRightAssocGradedLift I J))
    let I₀ := k₀.ker.ideal ⟨⊤, isAffineOpen_top T₀.left⟩
    let J₀ := k.ker.ideal ⟨⊤, isAffineOpen_top T.left⟩
    let u := Spec.map (CommRingCat.ofHom f) ≫ T.left.isoSpec.inv
    let b : V ⟶ Spec (.of S) := Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom)
    let A₀ := P.inverseImage (G.deformation.zero.inclusionOver G.deformation.total).left
    ∀ (_ : I₀ ≤ J₀.comap r.appTop.hom) (_ : I = I₀.map a) (_ : L = J₀.map f)
      (F : S →ₐ[R] J.AssociatedGraded) (_ : Function.Surjective F)
      (_ : ∀ (Y : Scheme.{0}) (y : Y ⟶ Spec (.of S)),
        CE.objects.prop ⟨op Y⟩ ((((schemeStackMap u).vcomp t.left).app ⟨op Y⟩).toFunctor.obj ⟨⟨y⟩⟩) ↔
          ∃ z : Y ⟶ Spec (.of J.AssociatedGraded), z ≫ Spec.map (CommRingCat.ofHom F.toRingHom) = y),
      let t : Spec (.of (B ⧸ M)) ⟶ V := Spec.map (CommRingCat.ofHom (tensorToQuot I J).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id R I.AssociatedGraded) F).toRingHom)
      ∃ (q : V ⟶ H) (m : StackInGroupoids.Hom (schemeStack D) A₀.toStack),
        IsPullback q b (π ≫ k) u ∧
        IsTwoCartesian m (schemeStackMap (i ≫ t))
          ((A₀.inclusionOver (G.deformation.zero.toStackOver G.deformation.total)).left.vcomp
            G.embed.left) ((schemeStackMap q).vcomp n) := by
  intro B M L K' V D ι I₀ J₀ u b A₀ hr ea ef F hF cut t'
  let : CommRing I.AssociatedGraded := inferInstanceAs (CommRing I.AssociatedGraded)
  let : Algebra R I.AssociatedGraded := inferInstanceAs (Algebra R I.AssociatedGraded)
  let : CommRing J.AssociatedGraded := inferInstanceAs (CommRing J.AssociatedGraded)
  let : Algebra R J.AssociatedGraded := inferInstanceAs (Algebra R J.AssociatedGraded)
  have eg : F.toRingHom.comp (algebraMap R S) = algebraMap R J.AssociatedGraded :=
    RingHom.ext F.commutes
  have eF : L.map F.toRingHom = K' := by
    unfold L K'
    rw [Ideal.map_map, eg]
  have hf : J₀ ≤ L.comap f := by rw [ef]; exact Ideal.le_comap_map
  have hfF : L ≤ K'.comap F.toRingHom := Ideal.map_le_iff_le_comap.mp eF.le
  have ha : I₀ ≤ I.comap a := Ideal.map_le_iff_le_comap.mp ea.ge
  have push := regularSpecialization_symbolFlatPushout I₀ I a ι₀ p x₀ hx hy g₀ b₀ fb ea₀ eι z hz gen ea ha
  obtain ⟨s, y, c, hs, hy, py, cj, hc⟩ :=
    regularSpecialization_deformationData G.deformation T t ht U k j hj
  obtain ⟨s₀, y₀, c₀, hs₀, hy₀, py₀, cj₀, ⟨hc₀⟩⟩ :=
    regularSpecialization_deformationData G.baseDeformation T₀ t₀ ht₀ U₀ k₀ j₀ hj₀
  obtain ⟨l, m, hl, hm⟩ := regularSpecialization_deformedChart G.deformation P
    G.deformationFinite flat CE eq k T.hom t.left ht s hs y c hy py hc f sm ff L ef.symm hf
    K' F.toRingHom hF eF hfF cut
  obtain ⟨x, δ, pv, dx, dv, cart⟩ := regularSpecialization_embedChart (t := t) (t₀ := t₀)
    G hsep sq er s s₀ hs hs₀ y y₀ hy py hy₀ py₀ c c₀ hc.some hc₀ j j₀ cj cj₀ n π hn
  obtain ⟨q, pq, eqn⟩ := regularSpecialization_affineEmbeddingOfPushout sq s s₀ hs hs₀ n π x δ pv dx dv
    cart I a f ff w hr ha push ef hf l hl
  exact ⟨q, m, pq, regularSpecialization_leftMarking G.embed A₀ I J F hfF _ _ eqn m hm⟩
end HodgeAtoms.Stack
