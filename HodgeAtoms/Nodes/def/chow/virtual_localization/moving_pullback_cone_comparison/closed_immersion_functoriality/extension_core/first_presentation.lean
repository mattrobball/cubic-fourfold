module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.first_centre
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.first_diagram
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.first_axis
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.frame_cut
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.frame_dual
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.polynomial_terminal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.regular_flat
public noncomputable section
open Ideal.extendedReesAlgebra TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open Pseudofunctor.CoGrothendieck (map)
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
attribute [local instance] smallEtaleHasDerivedCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

/-- In a conormal frame the prescribed chart of the sum bundle realizes
the first deformation axis for every polynomial presentation of the cone. -/
theorem coneSpecialization_firstPresentation
    {k₀ : Type} [Field k₀]
    {M B₀ : StackOver (Spec (CommRingCat.of k₀))} {b : ℤ}
    (hM : IsSeparatedDMFiniteType M) (hB₀ : SmoothAlgebraicStackOfDimension B₀ b)
    (p : StackOver.Hom M B₀)
    (Ob : RelativePerfectObstructionTheory p.left hM.1 hB₀.1) {r₁ r₀ : ℕ}
    (H : BehrendFantechiConeWitness hM hB₀ p Ob r₁ r₀)
    (ι : DerivedCategory.Q.obj (HomologicalComplex.double (c := ComplexShape.up ℤ)
        (i₀ := -1) (i₁ := 0) (Ob.resolution.d (-1) 0) (by decide)) ≅
      DerivedCategory.Q.obj Ob.resolution)
    (CE : ClosedSubstack H.V₁.total)
    (crit : ∀ (Good : ∀ (c : RelativeConeEmbeddingChart p.left) (n : ℕ)
          (_ : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
          (_ : Fin n → H.M₁.carrier.val.obj (op c.point)), Prop)
        (_ : ∀ c n w s, Good c n w s → IsConormalFrame hM.1 hB₀.1 Ob.presentation (Ob.resolution.d (-1) 0) (ι.hom ≫ Ob.morphism) H.M₁ H.dualIso₁ c w s)
        (_ : ∀ x : M.X.toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology x.base,
          ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f → ∃ c n w s, Good c n w s ∧ Nonempty (restrictPoint x f ⟶ c.point))
        (y : H.V₁.total.toSchPseudofunctor.CoGrothendieck),
        CE.objects.prop ⟨op y.base⟩ y.fiber ↔
          conePointSieve H.δ Good ((Pseudofunctor.CoGrothendieck.map H.V₁.proj).obj y) (H.V₁.universal.1 (op y)) ∈
            Scheme.fppfTopology y.base)
    {F : StackOver (Spec (.of k₀))} {hF : IsSeparatedDMFiniteType F} {d : ℕ}
    {w : StackOver.Hom F M} {z : StackOver.Hom F (bundleTotalSpace (W := M) hM.1 H.V₁)}
    (hz : z.left = w.left.vcomp H.V₁.zero) {N : StackFiniteLocallyFreeModule F.X}
    (ν : StackConormalSurjection w.left N)
    (ξ : StackConormalSurjection H.V₁.zero H.M₁) (hξ : BundleVerticalConormal H.V₁ ξ) :
    let V := bundleTotalSpace (W := M) hM.1 H.V₁
    let E := stackFiniteLocallyFree_pullback w.left H.M₁
    let Y := stackFiniteLocallyFree_pullback (𝟙 F.X.toSchPseudofunctor) N
    let L := stackFiniteLocallyFree_biprod E Y
    ∀ (lam : StackConormalSurjection z.left L)
      (_ : ∀ (A : ClosedBaseChangeChart z.left) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t),
      let e : map z.left = map w.left ⋙ map H.V₁.zero :=
        (congrArg map hz).trans (Pseudofunctor.CoGrothendieck.map_comp_eq w.left H.V₁.zero)
      let m := eqToHom (Functor.congr_obj e A.u).symm ≫ A.arrow
      let n := eqToHom (Functor.congr_obj ((Pseudofunctor.CoGrothendieck.map_comp_eq H.V₁.zero H.V₁.proj).symm.trans
        ((congrArg map H.V₁.proj_zero).trans (Pseudofunctor.CoGrothendieck.map_id_eq _))) ((map w.left).obj A.u)).symm ≫
        (map H.V₁.proj).map m
      let X := (stackFiniteLocallyFree_pullback w.left H.M₁).pullback A.u
      let Y := (stackFiniteLocallyFree_pullback (𝟙 F.X.toSchPseudofunctor) N).pullback A.u
      (∀ (C : ClosedBaseChangeChart H.V₁.zero) (hC : IsRepresentableWith (HoldsViaSome @Smooth) C.t)
        (a : (map w.left).obj A.u ⟶ C.u) (b : schemePointObject A.t ⟶ schemePointObject C.t)
        (_ : (map H.V₁.zero).map a ≫ C.arrow = m ≫ b)
        (sq : A.immersion ≫ b.base = a.base ≫ C.immersion),
        (dualPullbackIsoOfIso a.base _ _ (stackFiniteLocallyFree_trans H.M₁ a)).hom ≫
          (FiniteLocallyFreeSheaf.dualFunctor.map (biprod.fst : X ⊞ Y ⟶ X).op).hom ≫ lam.map A hA =
          (Scheme.Modules.pullback a.base).map (ξ.map C hC) ≫ @conormalSquareMap _ _ _ _ _ _ _ _ (ClosedBaseChangeChart.immersion_closed _) (ClosedBaseChangeChart.immersion_closed A) sq) ∧
      (∀ (B : ClosedBaseChangeChart w.left) (hB : IsRepresentableWith (HoldsViaSome @Smooth) B.t)
        (a : A.u ⟶ B.u) (b : (map H.V₁.proj).obj (schemePointObject A.t) ⟶ schemePointObject B.t)
        (_ : (map w.left).map a ≫ B.arrow = n ≫ b)
        (sq : A.immersion ≫ b.base = a.base ≫ B.immersion),
        (dualPullbackIsoOfIso a.base _ _ (stackFiniteLocallyFree_trans N a)).hom ≫
          (FiniteLocallyFreeSheaf.dualFunctor.map (biprod.snd : X ⊞ Y ⟶ Y).op).hom ≫ lam.map A hA =
          (Scheme.Modules.pullback a.base).map (ν.map B hB) ≫ @conormalSquareMap _ _ _ _ _ _ _ _ (ClosedBaseChangeChart.immersion_closed _) (ClosedBaseChangeChart.immersion_closed A) sq))

      (W : RelativeConeEmbeddingChart p.left) [IsAffine W.P] [IsAffine W.U]
      (y : F.X.toSchPseudofunctor.CoGrothendieck) [IsAffine y.base]
      (a : (map w.left).obj y ⟶ W.point) (hc : AlgebraicGeometry.IsClosedImmersion a.base)
      (ht : Nonempty (IsTerminal (CostructuredArrow.mk a)))
      (sm : IsRepresentableWith (HoldsViaSome @Smooth) W.toSource)
      (n l : ℕ),
    letI := W.isClosedImmersion
    let B : ClosedBaseChangeChart w.left := ⟨W.U,W.toSource,y,a,hc,ht⟩
    let R := Γ(W.P, ⊤)
    let σ := Fin n
    let ρ := Fin l
    ∀ (I J : Ideal R) (α : Fin n → R) (β : Fin l → R)
      (_ : I = RingHom.ker W.i.appTop.hom) (_ : I = Ideal.span (Set.range α))
      (e₀ : R ⧸ I ≃+* Γ(W.U, ⊤)) (e₁ : R ⧸ J ≃+* Γ(y.base, ⊤))
      (_ : ∀ x, e₀ (Ideal.Quotient.mk I x) = W.i.appTop x)
      (_ : ∀ x, a.base.appTop (e₀ (Ideal.Quotient.mk I x)) = e₁ (Ideal.Quotient.mk J x))
      (b₀ : Module.Basis (Fin n) Γ(W.U, ⊤) (H.M₁.carrier.val.obj (op W.point)))
      (b : Fin n → E.carrier.val.obj (op y))
      (c : Module.Basis (Fin l) Γ(y.base, ⊤) (Y.carrier.val.obj (op y)))
      (s : Module.Basis (Fin n ⊕ Fin l) Γ(y.base, ⊤) (L.carrier.val.obj (op y)))
      (a₁ : Fin n → Γ(W.i.ker.sheaf, ⊤)) (a₂ : Fin l → Γ(a.base.ker.sheaf, ⊤))
      (θ : Fin l → Γ((N.pullback y).dual.obj, ⊤))
      (_ : ∀ i, W.i.ker.sheafι.app ⊤ (a₁ i) = α i)
      (_ : ∀ i, a.base.ker.sheafι.app ⊤ (a₂ i) = W.i.appTop (β i))
      (_ : ∀ i, (ν.map B sm).app ⊤ (θ i) = -(Scheme.Modules.Hom.app a.base.conormalObjIsoPullbackKer.inv ⊤
        (a.base.pullbackSections a.base.ker.sheaf ⊤ (a₂ i))))
      (_ : ∀ i, (eqToHom (stackFiniteLocallyFree_pullback_carrier_val w.left H.M₁)).app (op y) (b i) =
        H.M₁.carrier.val.map a.op (b₀ i))
      (_ : ∀ i, (stackFiniteLocallyFree_biprod_fst E Y).val.app (op y) (s (.inl i)) = b i ∧
        (stackFiniteLocallyFree_biprod_snd E Y).val.app (op y) (s (.inl i)) = 0)
      (_ : ∀ i, (stackFiniteLocallyFree_biprod_fst E Y).val.app (op y) (s (.inr i)) = 0 ∧
        (stackFiniteLocallyFree_biprod_snd E Y).val.app (op y) (s (.inr i)) = c i)
      (_ : ∀ i h,
        let t := ((Scheme.Modules.pullbackId y.base).hom.app (N.pullback y).obj).app ⊤
            ((N.pullbackIso y).hom.app (op (Over.mk (𝟙 y))) (c h))
        (verticalEvaluation (N.pullback y) t).app ⊤ (θ i) =
                if i = h then (1 : Γ(y.base, ⊤)) else 0),
    let g := fun i => Scheme.Modules.Hom.app W.i.conormalObjIsoPullbackKer.inv ⊤
      (W.i.pullbackSections W.i.ker.sheaf ⊤ (a₁ i))
    ∀ (_ : IsConormalFrame hM.1 hB₀.1 Ob.presentation (Ob.resolution.d (-1) 0)
      (ι.hom ≫ Ob.morphism) H.M₁ H.dualIso₁ W g b₀) (atB : SmoothAtlas B₀.X.toSchPseudofunctor)
      (A₀ : QuasicoherentSheaf W.U) (d₀ : W.i.conormal.obj ⟶ A₀.obj)
      (_ : IsChartCotangentDifferential hB₀.1 atB W A₀.obj d₀)
      (_ : ∀ (z : M.X.toSchPseudofunctor.CoGrothendieck) (ψ : z ⟶ W.point) [IsAffine z.base],
        let T := Over.mk (W.pointBase ψ)
        let O := (ringCatSheaf (StackBigFlatSite.structureSheaf M.X.toSchPseudofunctor M.X.isGroupoid)).obj.obj (op z)
        let F := fun u : Fin n → Γ(T.left, ⊤) => ∑ i, (show O from u i) •
          (show H.M₁.carrier.val.obj (op z) from H.M₁.carrier.val.map ψ.op (b₀ i))
        ∀ b, ∃ v : (Scheme.Modules.pullback T.hom).obj A₀.obj ⟶ (MonoidalCategory.tensorUnit (C := T.left.Modules)),
          H.δ.val.app (op z) b = F (fun i =>
            ((Scheme.Modules.pullback T.hom).map d₀ ≫ v).app ⊤
              (T.hom.pullbackSections W.i.conormal.obj ⊤ (g i)))),
    let c₀ := (MvPolynomial.C (σ := σ)).comp (Ideal.Quotient.mk I)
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
            (show L.carrier.val.obj (op x) from L.carrier.val.map (γ ≫ l).op (s i)))),
    ∀ {A : Type} [CommRing A] (π : I.extendedReesAlgebra →+* A) (_ : Function.Surjective π)
      (_ : RingHom.ker π = Ideal.span {tInv I}) (f : T →+* A)
      (_ : ∀ x, f (c₀ x) = π (algebraMap R _ x))
      (_ : ∀ i z, tInv I * z = algebraMap R _ (α i) → f (MvPolynomial.X i) = π z),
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
      chart G.deformation CE (A := A) T K f G.embed.left τ' (fun c =>
            (∀ a, c (MvPolynomial.C (Ideal.Quotient.mk J a)) = algebraMap T K.AssociatedGraded (c₀ a)) ∧
            (∀ i : σ, ∃ h, c (MvPolynomial.X (.inl i)) =
              Ideal.AssociatedGraded.mk K 1 ⟨MvPolynomial.X i, h⟩) ∧
            (∀ i : ρ, ∃ h, c (MvPolynomial.X (.inr i)) =
              Ideal.AssociatedGraded.mk K 1 ⟨c₀ (β i), h⟩)) := by

  intro V E Y L lam law W _ _ y _ a hc ht sm n l
  let := W.isClosedImmersion
  let := hc
  intro B R σ ρ I J α β hi ha e₀ e₁ he₀ link b₀ b c s a₁ a₂ θ h₁ h₂ hν hb hl hr hθ g hg
    atB A₀ d₀ hd tan c₀ T U K G G' he hG j hj τ' l' lb lt ev' A _ π sur ker f fc fx
  obtain ⟨_,τ,_,et,inj,k,kb,kt,ev⟩ := coneSpecialization_polynomialTerminal H.V₁ W.toSource W.etale e₀ b₀
  have hi' : W.i.ker.ideal ⟨⊤,isAffineOpen_top W.P⟩ = I :=
    (Scheme.Hom.ker_appTop_eq_ideal_ker W.i).symm.trans hi.symm
  have cut := coneSpecialization_frameCut (G := A) hM hB₀ p Ob H ι CE crit W n g (Equiv.refl _) b₀ hg
    I hi' α ha π sur ker f fc fx τ atB e₀ he₀ k kb inj ev a₁ h₁ (fun _ => rfl) A₀ d₀ hd tan
  have af : IsAffine B.T := ‹IsAffine W.U›
  have ay : IsAffine B.u.base := ‹IsAffine y.base›
  have aw : IsAffine W.point.base := ‹IsAffine W.U›
  refine coneSpecialization_firstAxis H.V₁ hz ν ξ hξ lam law B sm I J e₀ e₁ link β b₀
    (fun i => c i) s ?_ hr ?_ ?_ τ et (isRepresentableWith_smooth_of_etale et) k kb kt inj ev
    G G' he hG j hj τ' l' lb lt ev' CE (A := A) f cut
  · intro i
    exact ⟨(hl i).1.trans (hb i),(hl i).2⟩
  · intro i
    obtain ⟨t,ht⟩ := coneSpecialization_frameDual H.M₁ W.point b₀ i
    refine ⟨t,fun m => (ht m).trans ?_⟩
    by_cases h : i = m
    · rw [ite_eq_left h,ite_eq_left h]
    · rw [ite_eq_right h,ite_eq_right h]
  · intro i
    refine ⟨θ i,fun m => (hθ i m).trans ?_,a₂ i,(he₀ _).trans (h₂ i).symm,hν i⟩
    by_cases h : i = m
    · rw [ite_eq_left h,ite_eq_left h]
    · rw [ite_eq_right h,ite_eq_right h]
end HodgeAtoms.Stack
