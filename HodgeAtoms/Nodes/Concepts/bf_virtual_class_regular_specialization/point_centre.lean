module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.normal_point
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.symbol_embedding

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.centre_lift
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.compatible_centres
import HodgeAtoms.Nodes.«def».chow.bundle_space_rep_bridge
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.codimension_one_open.atlas_base_change
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import StacksFrontier.AlgebraicGeometry.Picard.SymmetricPower.AffineFamilies
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

public section
open CategoryTheory.Pseudofunctor.CoGrothendieck (map)
open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry TensorProduct Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open HodgeAtoms.doubleExtRees

set_option backward.isDefEq.respectTransparency false in
/-- Choose the bundle chart above the specified centre without changing
its equations. Both axis comparisons use the same quotient chart. -/
theorem regularSpecialization_pointCentre {K : Type} [Field K]
    {Y' Y Z : StackOver (Spec (CommRingCat.of K))}
    {i : StackOver.Hom Y' Y} {g : StackOver.Hom Z Y} {d : ℕ}
    {hW : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g i)}
    (G : RefinedGysinGeometry i g d hW) (hsep : dmFiniteTypeProperStacks.IsSeparatedStack Y')
    (hi : IsClosedImmersion i.left) :
    let e := G.embed.left
    let b' := G.toOriginalCone.left
    let proj := G.bundle.proj
    let π := G.baseDeformation.zeroProjection.left
    let t' := (StackOver.twoFibreProductSnd g i).left
    let w' := (StackOver.twoFibreProductFst g i).left
    let v' := (G.baseDeformation.zero.inclusionOver G.baseDeformation.total).left
    let P₀' := G.baseDeformation.projection.left
    ∃ θ : (y : G.bundle.total.toSchPseudofunctor.CoGrothendieck) →
      (map P₀').obj ((map v').obj ((map b').obj y)) ⟶ (map g.left).obj ((map w').obj ((map proj).obj y)),
    ∀ {T₀ T : Over (Spec (CommRingCat.of K))}
    {t₀ : StackOver.Hom (schemeOverStack T₀) Y} {t : StackOver.Hom (schemeOverStack T) Z}
    (hw : IsClosedImmersion (StackOver.twoFibreProductFst g i).left)
    {U₀ : Scheme.{0}} {k₀ : U₀ ⟶ T₀.left} [AlgebraicGeometry.IsClosedImmersion k₀]
    {r : T.left ⟶ T₀.left}
    (er : @Iso _ Pseudofunctor.StrongTrans.homCategory
      ((schemeStackMap r).vcomp t₀.left) (t.left.vcomp g.left))
    [IsAffine T.left] [IsAffine T₀.left]
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t.left)
    (ht₀ : IsRepresentableWith (HoldsViaSome @Etale) t₀.left)
    (j₀ : StackInGroupoids.Hom (schemeStack U₀) Y'.X)
    (hj₀ : IsTwoCartesian j₀ (schemeStackMap k₀) i.left t₀.left)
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
    (w : f.comp r.appTop.hom = (algebraMap R S).comp a),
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
    let ι : D ⟶ Spec (.of (B ⧸ M)) := Spec.map (CommRingCat.ofHom (toRightAssocGradedLift I J))
    let I₀ := k₀.ker.ideal ⟨⊤, isAffineOpen_top T₀.left⟩
    let u := Spec.map (CommRingCat.ofHom f) ≫ T.left.isoSpec.inv
    let b : V ⟶ Spec (.of S) := Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom)
    let A₀ := P.inverseImage (G.deformation.zero.inclusionOver G.deformation.total).left
    ∀ (ea : I = I₀.map a)
      (F : S →ₐ[R] J.AssociatedGraded) (_ : Function.Surjective F)
      (_ : ∀ (Y : Scheme.{0}) (y : Y ⟶ Spec (.of S)),
        CE.objects.prop ⟨op Y⟩ ((((schemeStackMap u).vcomp t.left).app ⟨op Y⟩).toFunctor.obj ⟨⟨y⟩⟩) ↔
          ∃ z : Y ⟶ Spec (.of J.AssociatedGraded), z ≫ Spec.map (CommRingCat.ofHom F.toRingHom) = y),
      let ha : I₀ ≤ I.comap a := Ideal.map_le_iff_le_comap.mp ea.ge
      let τ : Spec (.of (B ⧸ M)) ⟶ V := Spec.map (CommRingCat.ofHom (tensorToQuot I J).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id R I.AssociatedGraded) F).toRingHom)
      let σ := Ideal.Quotient.mk L
      ∀ (R' : (map g.left).obj (schemePointObject t.left) ⟶ schemePointObject t₀.left), R'.base = r →
      ∃ (H : Scheme.{0}) (n : StackInGroupoids.Hom (schemeStack H) G.bundle.total)
        (v : H ⟶ T.left) (q : V ⟶ H) (m : StackInGroupoids.Hom (schemeStack D) A₀.toStack)
        (p' : StackInGroupoids.Hom (schemeStack (Spec (.of (S ⧸ L)))) (StackOver.twoFibreProduct g i).X)
        (d' : S ⧸ L →+* (I.AssociatedGraded ⊗[R] S)),
        IsRepresentableWith (HoldsViaSome @Etale) n ∧
        IsTwoCartesian n (schemeStackMap v) (G.bundle.proj.vcomp (StackOver.twoFibreProductFst g i).left) t.left ∧
        IsPullback q b v u ∧
        d'.comp σ = Algebra.TensorProduct.includeRight.toRingHom ∧
        Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
          (p'.vcomp (StackOver.twoFibreProductFst g i).left)
          ((schemeStackMap (Spec.map (CommRingCat.ofHom σ) ≫ u)).vcomp t.left)) ∧
        Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
          (((schemeStackMap q).vcomp n).vcomp G.bundle.proj)
          ((schemeStackMap (Spec.map (CommRingCat.ofHom d'))).vcomp p')) ∧
        IsTwoCartesian m (schemeStackMap (ι ≫ τ))
          ((A₀.inclusionOver (G.deformation.zero.toStackOver G.deformation.total)).left.vcomp
            G.embed.left) ((schemeStackMap q).vcomp n) ∧
        let defSpace := Scheme.IdealSheafData.deformationSpace k₀.ker
        ∃ (a₀ : StackInGroupoids.Hom (schemeStack defSpace.left) G.baseDeformation.total.X)
          (l₀ : (map P₀').obj (schemePointObject a₀) ⟶ schemePointObject t₀.left)
          (β : (map w').obj ((map proj).obj (schemePointObject n)) ⟶ schemePointObject t.left),
          a₀.vcomp G.baseDeformation.parameter = schemeStackMap (defSpace.hom ≫ AffineSpace.map PUnit.{1} T₀.hom) ∧
          l₀.base = defSpace.hom ≫ (𝔸(PUnit.{1}; T₀.left) ↘ T₀.left) ∧
          Nonempty (IsTerminal (CostructuredArrow.mk l₀)) ∧ β.base = v ∧
          ∀ (y : G.bundle.total.toSchPseudofunctor.CoGrothendieck) (f' : y ⟶ schemePointObject n)
            (j : y.base ⟶ V), f'.base = j ≫ q →
            (θ y).base = 𝟙 _ ∧
            ∃ d : (map v').obj ((map b').obj y) ⟶ schemePointObject a₀,
              (map P₀').map d ≫ l₀ =
                θ y ≫ (map g.left).map ((map w').map ((map proj).map f') ≫ β) ≫ R' ∧
              d.base = j ≫ (Spec.map (CommRingCat.ofHom
                (Algebra.TensorProduct.includeLeftRingHom : I.AssociatedGraded →+* I.AssociatedGraded ⊗[R] S)) ≫
                Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map a ha))) ≫
                Spec.map (CommRingCat.ofHom (extendedReesAlgebra.symbol I₀).toRingHom :
                  CommRingCat.of (extendedReesAlgebra I₀) ⟶ CommRingCat.of I₀.AssociatedGraded) ≫
                (Scheme.AffineZariskiSite.relativeGluingData
                  (Scheme.IdealSheafData.extReesStructureMap_coequifibered k₀.ker)).cover.f
                  ⟨⊤, isAffineOpen_top T₀.left⟩ := by
  intro e b' proj π' t' w' v' P₀'
  obtain ⟨θ,charts⟩ := regularSpecialization_normalPoint G hsep hi
  refine ⟨θ,?_⟩
  intro T₀ T t₀ t hw U₀ k₀ _ r er _ _ ht ht₀ j₀ hj₀ P flat CE eq R S _ _ _ I J a f X P₀ _ _ _ _ ι₀ _ p _ m c x₀ hx hy g₀ b₀ fb ea₀ eι z hz gen ff sm w
  intro B M L K' V D ι I₀ u b A₀ ea F hF cut ha tAxis σ R' hR
  obtain ⟨U, k, j, hk, hj⟩ := exists_scheme_closed_chart (StackOver.twoFibreProductFst g i).left hw t.left
  have pb : IsTwoCartesian (StackOver.twoFibreProductSnd g i).left
      (StackOver.twoFibreProductFst g i).left i.left g.left :=
    isTwoCartesian_swap (stackTwoFibreProductCartesianCell_isTwoCartesian g.left i.left)
  obtain ⟨h, sq, -⟩ := exists_closedChart_centreComparison hi pb hj₀ hj r er.symm
  let J₀ := k.ker.ideal ⟨⊤, isAffineOpen_top T.left⟩
  have eJ : J₀ = I₀.map r.appTop.hom := by
    unfold J₀ I₀
    rw [Scheme.IdealSheafData.ker_eq_comap_of_isPullback k₀ sq, Stacks.Hilbert.comap_ideal_top]
  have hr : I₀ ≤ J₀.comap r.appTop.hom := Ideal.map_le_iff_le_comap.mp eJ.ge
  have ef : L = J₀.map f := by
    unfold L
    rw [eJ, ea, Ideal.map_map, Ideal.map_map, w]
  obtain ⟨C, hC, -⟩ := bundle_spaceRep G.bundle.toBundleTotalGeography U j
  have aux : ∃ (H : Scheme.{0}) (n : StackInGroupoids.Hom (schemeStack H) G.bundle.total)
      (π : H ⟶ U), IsTwoCartesian n (schemeStackMap π) G.bundle.proj j :=
    ⟨_, _, _, spaceRep_isTwoCartesian G.bundle.proj j C (eqToIso hC.symm)⟩
  obtain ⟨H, n, π, hn⟩ := aux
  have cart := isTwoCartesian_paste_top hn hj
  rw [← schemeStackMap_comp_eq] at cart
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
  have push := regularSpecialization_symbolFlatPushout I₀ I a ι₀ p x₀ hx hy g₀ b₀ fb ea₀ eι z hz gen ea ha
  obtain ⟨s, y, c, hs, hy, py, cj, hc⟩ :=
    regularSpecialization_deformationData G.deformation T t ht U k j hj
  obtain ⟨s₀, y₀, c₀, hs₀, hy₀, py₀, cj₀, ⟨hc₀⟩⟩ :=
    regularSpecialization_deformationData G.baseDeformation T₀ t₀ ht₀ U₀ k₀ j₀ hj₀
  obtain ⟨l, m, hl, hm⟩ := regularSpecialization_deformedChart G.deformation P
    G.deformationFinite flat CE eq k T.hom t.left ht s hs y c hy py hc f sm ff L ef.symm hf
    K' F.toRingHom hF eF hfF cut
  obtain ⟨x, δ, pv, dx, dv, cart', β, l₀, X', hβ, hX, hl₀, tl, point⟩ :=
    charts (t := t) (t₀ := t₀) sq er s s₀ hs hs₀ y y₀ hy py hy₀ py₀ c c₀ hc.some hc₀ j j₀ hj hj₀ cj cj₀ n π hn R' hR
  obtain ⟨q, pq, key, eqn⟩ := regularSpecialization_symbolEmbedding sq s s₀ hs hs₀ n π x δ pv dx dv
    cart' I a f ff w hr ha push ef hf l hl
  obtain ⟨p', d', hd, hp, hx'⟩ := regularSpecialization_centreLift hj hn I f ef q pq
  refine ⟨H, n, π ≫ k, q, m, p', d', isRepresentableWith_fst_of_isTwoCartesian cart ht,
    cart, pq, hd, hp, hx', regularSpecialization_leftMarking G.embed A₀ I J F hfF _ _ eqn m hm,
    y₀, l₀, β, py₀, hl₀, tl, hβ, ?_⟩
  intro y' f' j' hj'
  obtain ⟨hb,he⟩ := point y' f'
  refine ⟨hb,(map v').map ((map b').map f') ≫ X',he,?_⟩
  change f'.base ≫ X'.base = _
  rw [hj',hX,Category.assoc,key]
end HodgeAtoms.Stack
