module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.first_centre
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.first_diagram
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open Pseudofunctor.CoGrothendieck (map)
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false in
local notation "S(" Q "," x "," b ")" =>
  ((Scheme.Modules.pullbackId (x).base).hom.app ((Q).pullback x).obj).app ⊤
    (((Q).pullbackIso x).hom.app (op (Over.mk (𝟙 x))) b)
set_option quotPrecheck false in
local notation "K(" j "," s ")" =>
  Scheme.Modules.Hom.app (j).conormalObjIsoPullbackKer.inv ⊤
    (Scheme.Hom.pullbackSections j (j).ker.sheaf ⊤ s)

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal


/-- The first axis for a composite with a zero section. The vertical variables
and the base equations specialize to their respective degree-one classes. -/
theorem coneSpecialization_firstAxis {k₀ : Type} [Field k₀]
    {F M : StackOver (Spec (.of k₀))} {hF : IsSeparatedDMFiniteType F}
    {hM : IsDeligneMumford M.X} {r d : ℕ} {Q : StackFiniteLocallyFreeModule M.X}
    (D : AlgebraicVectorBundleTotalSpaceZeroSection M.X hM r Q)
    {w : StackOver.Hom F M} {z : StackOver.Hom F (bundleTotalSpace (W := M) hM D)}
    (hz : z.left = w.left.vcomp D.zero) {N : StackFiniteLocallyFreeModule F.X}
    (ν : StackConormalSurjection w.left N)
    (ξ : StackConormalSurjection D.zero Q) (hξ : BundleVerticalConormal D ξ) :
    let V := bundleTotalSpace (W := M) hM D
    let E := stackFiniteLocallyFree_pullback w.left Q
    let Y := stackFiniteLocallyFree_pullback (𝟙 F.X.toSchPseudofunctor) N
    let L := stackFiniteLocallyFree_biprod E Y
    ∀ (lam : StackConormalSurjection z.left L)
      (_ : ∀ (A : ClosedBaseChangeChart z.left) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t),
      let e : map z.left = map w.left ⋙ map D.zero :=
        (congrArg map hz).trans (Pseudofunctor.CoGrothendieck.map_comp_eq w.left D.zero)
      let m := eqToHom (Functor.congr_obj e A.u).symm ≫ A.arrow
      let n := eqToHom (Functor.congr_obj ((Pseudofunctor.CoGrothendieck.map_comp_eq D.zero D.proj).symm.trans
        ((congrArg map D.proj_zero).trans (Pseudofunctor.CoGrothendieck.map_id_eq _))) ((map w.left).obj A.u)).symm ≫
        (map D.proj).map m
      let X := (stackFiniteLocallyFree_pullback w.left Q).pullback A.u
      let Y := (stackFiniteLocallyFree_pullback (𝟙 F.X.toSchPseudofunctor) N).pullback A.u
      (∀ (C : ClosedBaseChangeChart D.zero) (hC : IsRepresentableWith (HoldsViaSome @Smooth) C.t)
        (a : (map w.left).obj A.u ⟶ C.u) (b : schemePointObject A.t ⟶ schemePointObject C.t)
        (_ : (map D.zero).map a ≫ C.arrow = m ≫ b)
        (sq : A.immersion ≫ b.base = a.base ≫ C.immersion),
        (dualPullbackIsoOfIso a.base _ _ (stackFiniteLocallyFree_trans Q a)).hom ≫
          (FiniteLocallyFreeSheaf.dualFunctor.map (biprod.fst : X ⊞ Y ⟶ X).op).hom ≫ lam.map A hA =
          (Scheme.Modules.pullback a.base).map (ξ.map C hC) ≫ @conormalSquareMap _ _ _ _ _ _ _ _ (ClosedBaseChangeChart.immersion_closed _) (ClosedBaseChangeChart.immersion_closed A) sq) ∧
      (∀ (B : ClosedBaseChangeChart w.left) (hB : IsRepresentableWith (HoldsViaSome @Smooth) B.t)
        (a : A.u ⟶ B.u) (b : (map D.proj).obj (schemePointObject A.t) ⟶ schemePointObject B.t)
        (_ : (map w.left).map a ≫ B.arrow = n ≫ b)
        (sq : A.immersion ≫ b.base = a.base ≫ B.immersion),
        (dualPullbackIsoOfIso a.base _ _ (stackFiniteLocallyFree_trans N a)).hom ≫
          (FiniteLocallyFreeSheaf.dualFunctor.map (biprod.snd : X ⊞ Y ⟶ Y).op).hom ≫ lam.map A hA =
          (Scheme.Modules.pullback a.base).map (ν.map B hB) ≫ @conormalSquareMap _ _ _ _ _ _ _ _ (ClosedBaseChangeChart.immersion_closed _) (ClosedBaseChangeChart.immersion_closed A) sq))
      (B : ClosedBaseChangeChart w.left) [IsAffine B.T] [IsAffine B.u.base]
      (hB : IsRepresentableWith (HoldsViaSome @Smooth) B.t)

      {R σ ρ : Type} [CommRing R] [Fintype σ] [Fintype ρ] (I J : Ideal R)
      (e₀ : R ⧸ I ≃+* Γ(B.T, ⊤)) (e₁ : R ⧸ J ≃+* Γ(B.u.base, ⊤))
      (_ : ∀ x, B.immersion.appTop (e₀ (Ideal.Quotient.mk I x)) = e₁ (Ideal.Quotient.mk J x))
      (β : ρ → R) (v : σ → Q.carrier.val.obj (op (schemePointObject B.t)))
      (u : ρ → N.carrier.val.obj (op B.u)) (s : σ ⊕ ρ → L.carrier.val.obj (op B.u))
      (_ : ∀ i, (stackFiniteLocallyFree_biprod_fst E Y).val.app (op B.u) (s (.inl i)) =
        Q.carrier.val.map B.arrow.op (v i) ∧
        (stackFiniteLocallyFree_biprod_snd E Y).val.app (op B.u) (s (.inl i)) = 0)
      (_ : ∀ i, (stackFiniteLocallyFree_biprod_fst E Y).val.app (op B.u) (s (.inr i)) = 0 ∧
        (stackFiniteLocallyFree_biprod_snd E Y).val.app (op B.u) (s (.inr i)) = u i)
      (_ : ∀ i, ∃ θ : Γ((Q.pullback (schemePointObject B.t)).dual.obj, ⊤), ∀ l,
        (verticalEvaluation (Q.pullback (schemePointObject B.t)) S(Q,schemePointObject B.t,v l)).app ⊤ θ =
          if i = l then (1 : Γ(B.T, ⊤)) else 0)
      (_ : ∀ i, ∃ θ : Γ((N.pullback B.u).dual.obj, ⊤),
        (∀ l, (verticalEvaluation (N.pullback B.u) S(N,B.u,u l)).app ⊤ θ =
          if i = l then (1 : Γ(B.u.base, ⊤)) else 0) ∧
        ∃ t : Γ(B.immersion.ker.sheaf, ⊤),
          e₀ (Ideal.Quotient.mk I (β i)) = B.immersion.ker.sheafι.app ⊤ t ∧
          (ν.map B hB).app ⊤ θ = -K(B.immersion,t)),
    let P := CommRingCat.of (MvPolynomial σ (R ⧸ I))
    let c₀ := (MvPolynomial.C (σ := σ)).comp (Ideal.Quotient.mk I)
    let r := fun i : σ => (Scheme.ΓSpecIso P).inv (MvPolynomial.X i)
    let y := schemePointObject B.t
    ∀ (τ : StackInGroupoids.Hom (schemeStack (Spec P)) D.total)
      (_ : IsRepresentableWith (HoldsViaSome @Etale) τ)
      (_ : IsRepresentableWith (HoldsViaSome @Smooth) τ)
      (k : (map D.proj).obj (schemePointObject τ) ⟶ y)
      (_ : k.base = Spec.map (CommRingCat.ofHom MvPolynomial.C) ≫
        Spec.map (CommRingCat.ofHom e₀.symm.toRingHom) ≫ B.T.isoSpec.inv)
      (_ : Nonempty (IsTerminal (CostructuredArrow.mk k)))
      (_ : ∀ (x : M.X.toSchPseudofunctor.CoGrothendieck) (a : x ⟶ y) [IsAffine x.base],
        Function.Injective (fun t : σ → Γ(x.base, ⊤) =>
          ∑ i, t i • (show Q.carrier.val.obj (op x) from Q.carrier.val.map a.op (v i))))
      (_ : ∀ {x : M.X.toSchPseudofunctor.CoGrothendieck} [IsAffine x.base]
        (γ : x ⟶ (map D.proj).obj (schemePointObject τ)),
        Q.carrier.val.map γ.op (D.universal.1 (op (schemePointObject τ))) =
          -(∑ i, γ.base.appTop (r i) •
            (show Q.carrier.val.obj (op x) from Q.carrier.val.map (γ ≫ k).op (v i)))),
    let T := MvPolynomial σ (R ⧸ I)
    let U := MvPolynomial (σ ⊕ ρ) (R ⧸ J)
    let K : Ideal T := J.map c₀ ⊔ Ideal.span (Set.range MvPolynomial.X)
    ∀ (G : NormalConeEmbeddingInBundle z hF d L)
      (G' : NormalConeEmbeddingInBundle z hF d (stackFiniteLocallyFree_pullback (𝟙 F.X.toSchPseudofunctor) L))
      (_ : HEq G G')
      (_ : G'.IsInducedBy (𝟙 V.X.toSchPseudofunctor)
        (λ_ (show F.X.toSchPseudofunctor ⟶ V.X.toSchPseudofunctor from z.left) ≪≫
         (ρ_ (show F.X.toSchPseudofunctor ⟶ V.X.toSchPseudofunctor from z.left)).symm) lam)
      (j : StackInGroupoids.Hom (schemeStack B.u.base) F.X)
      (_ : (j.app ⟨op B.u.base⟩).toFunctor.obj ⟨⟨𝟙 B.u.base⟩⟩ = B.u.fiber)
      (τ' : StackInGroupoids.Hom (schemeStack (Spec (.of U))) G.bundle.total)
      (l : (map G.bundle.proj).obj (schemePointObject τ') ⟶ B.u)
      (_ : l.base = Spec.map (CommRingCat.ofHom MvPolynomial.C) ≫
        Spec.map (CommRingCat.ofHom e₁.symm.toRingHom) ≫ B.u.base.isoSpec.inv)
      (_ : Nonempty (IsTerminal (CostructuredArrow.mk l)))
      (_ : ∀ {x : F.X.toSchPseudofunctor.CoGrothendieck} [IsAffine x.base]
        (γ : x ⟶ (map G.bundle.proj).obj (schemePointObject τ')),
        L.carrier.val.map γ.op (G.bundle.universal.1 (op (schemePointObject τ'))) =
          -(∑ i, γ.base.appTop ((Scheme.ΓSpecIso (.of U)).inv (MvPolynomial.X i)) •
            (show L.carrier.val.obj (op x) from L.carrier.val.map (γ ≫ l).op (s i))))
      {A : Type} [CommRing A] (CE : ClosedSubstack D.total) (f : T →+* A)
      (_ : ∀ (Y : Scheme.{0}) (y : Y ⟶ Spec (.of T)),
        CE.objects.prop ⟨op Y⟩ ((τ.app ⟨op Y⟩).toFunctor.obj ⟨⟨y⟩⟩) ↔
          ∃ z : Y ⟶ Spec (.of A), z ≫ Spec.map (CommRingCat.ofHom f) = y),
      let chart := fun {N : StackInGroupoids.{0}} {W V : StackOver (Spec (.of k₀))} {w : StackOver.Hom W V}
        (D : StackDeformationSpace w) (CE : ClosedSubstack V.X)
        {A : Type} [CommRing A] (R : Type) [CommRing R] (J : Ideal R) (f : R →+* A) {Q : Type} [CommRing Q]
        (a : StackInGroupoids.Hom D.zero.toStack N)
        (b : StackInGroupoids.Hom (schemeStack (Spec (.of Q))) N)
        (coord : (Q →+* J.AssociatedGraded) → Prop) =>
      let H := extendedReesAlgebra J
      let t := extendedReesAlgebra.param J
      let π := Spec.map (CommRingCat.ofHom (algebraMap R H))
      let σ : Spec (.of J.AssociatedGraded) ⟶ Spec (.of H) := Spec.map (CommRingCat.ofHom (extendedReesAlgebra.symbol J).toRingHom)
      ∃ (u : StackInGroupoids.Hom (schemeStack (Spec (.of H))) D.total.X)
        (_ : IsRepresentableWith (HoldsViaSome @Smooth) u)
        (r : StackInGroupoids.Hom (schemeStack (Spec (.of R))) V.X)
        (_ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (u.vcomp D.projection.left) ((schemeStackMap π).vcomp r)))
        (p : Spec (.of H) ⟶ 𝔸(PUnit.{1}; (Spec (.of k₀))))
        (_ : u.vcomp D.parameter = schemeStackMap p)
        (_ : p.appTop (AffineSpace.coord (Spec (.of k₀)) PUnit.unit) = (Scheme.ΓSpecIso (.of H)).inv t)
        (_ : ∀ (T : Scheme.{0}) (v : T ⟶ Spec (.of R)),
          CE.objects.prop ⟨op T⟩ ((r.app ⟨op T⟩).toFunctor.obj ⟨⟨v⟩⟩) ↔
            ∃ b : T ⟶ Spec (.of A), b ≫ Spec.map (CommRingCat.ofHom f) = v),
        ∃ (c : Q →+* J.AssociatedGraded)
          (g : StackInGroupoids.Hom (schemeStack (Spec (.of J.AssociatedGraded))) D.zero.toStack)
          (_ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
            (g.vcomp (D.zero.inclusionOver D.total).left) ((schemeStackMap σ).vcomp u)))
          (_ : IsTwoCartesian g (schemeStackMap (Spec.map (CommRingCat.ofHom c))) a b),
            coord c
      chart G.deformation CE T K f G.embed.left τ' (fun c =>
            (∀ a, c (MvPolynomial.C (Ideal.Quotient.mk J a)) = algebraMap T K.AssociatedGraded (c₀ a)) ∧
            (∀ i : σ, ∃ h, c (MvPolynomial.X (.inl i)) =
              Ideal.AssociatedGraded.mk K 1 ⟨MvPolynomial.X i, h⟩) ∧
            (∀ i : ρ, ∃ h, c (MvPolynomial.X (.inr i)) =
              Ideal.AssociatedGraded.mk K 1 ⟨c₀ (β i), h⟩)) := by
  intro V E Y L lam law B _ _ hB R σ ρ _ _ _ I J e₀ e₁ link β v u s hl hr hd hn P c₀ r y τ et hτ k kb kt inj ev
    T U K G G' he hG j hj τ' l lb lt ev' A _ CE f cut
  obtain ⟨δ,hδ,term,ej,base,inputs⟩ := coneSpecialization_firstCentre D hz ν ξ hξ lam law B hB
    I J e₀ e₁ link β v u s hl hr hd hn τ hτ k kb kt inj ev
  obtain ⟨a,ha,t,ht,p,hp,hp',hc,c,g,hg,cart,scalar,symb⟩ :=
    coneSpecialization_firstDiagram lam G G' he hG τ et hτ B.u j hj δ hδ term K s
      (Sum.elim MvPolynomial.X (fun i => c₀ (β i))) e₁ c₀ (Ideal.Quotient.mk J)
      ej base (fun i => by
        obtain ⟨θ,t,ht,ht₁,ht₂⟩ := inputs i
        refine ⟨θ,t,fun m => (ht m).trans ?_,ht₁,ht₂⟩
        by_cases h : i = m
        · rw [ite_eq_left h,ite_eq_left h]
        · rw [ite_eq_right h,ite_eq_right h]) τ' l lb lt ev' CE f cut
  exact ⟨a,ha,t,ht,p,hp,hp',hc,c,g,hg,cart,scalar,fun i => symb (.inl i),fun i => symb (.inr i)⟩
end HodgeAtoms.Stack
