module
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.second_bundle
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.frame_dual
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.polynomial_terminal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.regular_flat
public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Limits
open Pseudofunctor.CoGrothendieck (map)
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal


open scoped Classical
-- Instance search for scalar multiplication by sections on the big site needs unfolding the structure sheaf.
set_option backward.isDefEq.respectTransparency false in
/-- The second axis over an affine étale chart, using the adapted bases to
construct both polynomial bundle charts and their terminal arrows. -/
theorem coneSpecialization_secondPolynomial {K : Type} [Field K]
    {W : StackOver (Spec (.of K))} (hW : IsDeligneMumford W.X)
    {d e r : ℕ} (Q U : StackFiniteLocallyFreeModule W.X)
    (G : AlgebraicVectorBundleTotalSpaceZeroSection W.X hW d U)
    {hG : IsSeparatedDMFiniteType (bundleTotalSpace hW G)}
    (L : AlgebraicVectorBundleTotalSpaceZeroSection W.X hW e (stackFiniteLocallyFree_biprod Q U))
    (A : StackFiniteLocallyFreeModule W.X)
    (V : AlgebraicVectorBundleTotalSpaceZeroSection W.X hW e A)
    (D : AlgebraicVectorBundleTotalSpaceZeroSection W.X hW r Q)
    (ξ : StackConormalSurjection D.zero Q) (hξ : BundleVerticalConormal D ξ)
    (ι : U.carrier ⟶ A.carrier) (π : A.carrier ⟶ Q.carrier) (hι : ι ≫ π = 0)
    (w : StackOver.Hom (bundleTotalSpace hW G) (bundleTotalSpace hW V))
    (p : StackInGroupoids.Hom V.total D.total)
    (hw : IsClosedImmersion w.left) (cart : IsTwoCartesian G.proj w.left D.zero p)
    (hwv : w.left.vcomp V.proj = G.proj)
    (hin : ∀ x : G.total.toSchPseudofunctor.CoGrothendieck,
      HEq (V.universal.1 (op ((map w.left).obj x)))
        (ι.val.app (op ((map G.proj).obj x)) (G.universal.1 (op x))))
    (hpd : p.vcomp D.proj = V.proj)
    (hout : ∀ y : V.total.toSchPseudofunctor.CoGrothendieck,
      HEq (D.universal.1 (op ((map p).obj y)))
        (π.val.app (op ((map V.proj).obj y)) (V.universal.1 (op y))))
    (sp : IsRepresentableWith (HoldsViaSome @Smooth) p)
    (h : (G.proj.vcomp D.zero).vcomp D.proj = (w.left.vcomp p).vcomp D.proj)
    (cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := G.total.toSchPseudofunctor) (G := D.total.toSchPseudofunctor))
          (G.proj.vcomp D.zero) (w.left.vcomp p))
    (hc : ∀ (T : Scheme) (y : G.total.toSchPseudofunctor.obj ⟨op T⟩),
        (D.proj.app ⟨op T⟩).toFunctor.map (cellAt cell.hom ⟨op T⟩ y) =
          cellAt (@eqToIso _ (Pseudofunctor.StrongTrans.homCategory
            (F := G.total.toSchPseudofunctor) (G := W.X.toSchPseudofunctor)) _ _ h).hom ⟨op T⟩ y)
    (I : NormalConeEmbeddingInBundle w hG r (stackFiniteLocallyFree_pullback G.proj Q))
    (a : StackInGroupoids.Hom I.bundle.total L.total)
    (he : IsClosedImmersion (I.embed.left.vcomp a))
    (hp : a.vcomp L.proj = I.bundle.proj.vcomp G.proj)
    (pr : ∀ x : I.bundle.total.toSchPseudofunctor.CoGrothendieck,
        let y := (map a).obj x
        let t := op ((map L.proj).obj y)
        HEq (((stackFiniteLocallyFree_biprod_fst Q U).val.app t)
          (L.universal.1 (op y))) (I.bundle.universal.1 (op x)) ∧
        HEq (((stackFiniteLocallyFree_biprod_snd Q U).val.app t)
          (L.universal.1 (op y))) (G.universal.1 (op ((map I.bundle.proj).obj x))))
    (ind : I.IsInducedBy p cell ξ)
    {S σ δ : Type} [CommRing S] [Fintype σ] [Fintype δ]
    {Z : Scheme.{0}} [IsAffine Z] (t₀ : StackInGroupoids.Hom (schemeStack Z) W.X)
    (ht₀ : IsRepresentableWith (HoldsViaSome @Etale) t₀) (e₀ : S ≃+* Γ(Z, ⊤)) :
    let u := schemePointObject t₀
    let h₀ := Spec.map (CommRingCat.ofHom e₀.symm.toRingHom) ≫ Z.isoSpec.inv
    let R := MvPolynomial (σ ⊕ δ) S
    let J : Ideal R := Ideal.span (Set.range (fun j : σ => MvPolynomial.X (.inl j)))
    let T := Spec (.of R)
    let L₀ := stackFiniteLocallyFree_biprod Q U
    let r₀ := fun j : σ ⊕ δ => (Scheme.ΓSpecIso (.of R)).inv (MvPolynomial.X j)
    ∀ (τ : StackInGroupoids.Hom (schemeStack T) L.total)
        (k : (map L.proj).obj (schemePointObject τ) ⟶ u)
        (_ : Nonempty (IsTerminal (CostructuredArrow.mk k)))
        (_ : k.base = Spec.map (CommRingCat.ofHom MvPolynomial.C) ≫ h₀)
        (b : Module.Basis σ Γ(Z, ⊤) (Q.carrier.val.obj (op u)))
        (d' : Module.Basis δ Γ(Z, ⊤) (U.carrier.val.obj (op u)))
        (v : σ ⊕ δ → L₀.carrier.val.obj (op u))
        (a₁ : Module.Basis (σ ⊕ δ) Γ(Z, ⊤) (A.carrier.val.obj (op u)))
        (_ : ∀ {z : W.X.toSchPseudofunctor.CoGrothendieck} (γ : z ⟶ u),
          (∀ i, π.val.app (op z) (A.carrier.val.map γ.op (a₁ (.inl i))) =
            Q.carrier.val.map γ.op (b i)) ∧
          ∀ i, A.carrier.val.map γ.op (a₁ (.inr i)) = ι.val.app (op z) (U.carrier.val.map γ.op (d' i)))
        (_ : ∀ {z : W.X.toSchPseudofunctor.CoGrothendieck} [IsAffine z.base]
          (γ : z ⟶ (map L.proj).obj (schemePointObject τ)),
          L₀.carrier.val.map γ.op (L.universal.1 (op (schemePointObject τ))) =
            -(∑ o, γ.base.appTop (r₀ o) •
              (show L₀.carrier.val.obj (op z) from L₀.carrier.val.map (γ ≫ k).op (v o))))
        (_ : ∀ {z : W.X.toSchPseudofunctor.CoGrothendieck} (γ : z ⟶ u) (r : σ ⊕ δ → Γ(z.base, ⊤)),
          let s := -(∑ o, r o • (show L₀.carrier.val.obj (op z) from L₀.carrier.val.map γ.op (v o)))
          (stackFiniteLocallyFree_biprod_fst Q U).val.app (op z) s =
            -(∑ o, r (.inl o) • (show Q.carrier.val.obj (op z) from Q.carrier.val.map γ.op (b o))) ∧
          (stackFiniteLocallyFree_biprod_snd Q U).val.app (op z) s =
            -(∑ o, r (.inr o) • (show U.carrier.val.obj (op z) from U.carrier.val.map γ.op (d' o))))
        {B : Type} [CommRing B]
      (CE : ClosedSubstack V.total) (f₀ : R →+* B)
      (_ : ∀ (t : StackInGroupoids.Hom (schemeStack T) V.total)
          (k₁ : (map V.proj).obj (schemePointObject t) ⟶ u)
          (_ : k₁.base = Spec.map (CommRingCat.ofHom MvPolynomial.C) ≫ h₀)
        (_ : ∀ (z : W.X.toSchPseudofunctor.CoGrothendieck) (γ : z ⟶ u) [IsAffine z.base],
          Function.Injective (fun t : σ ⊕ δ → Γ(z.base, ⊤) =>
            ∑ o, t o • (show A.carrier.val.obj (op z) from A.carrier.val.map γ.op (a₁ o))))
        (_ : ∀ {z' : W.X.toSchPseudofunctor.CoGrothendieck} [IsAffine z'.base]
          (γ : z' ⟶ (map V.proj).obj (schemePointObject t)), A.carrier.val.map γ.op (V.universal.1 (op (schemePointObject t))) =
            -(∑ o, γ.base.appTop (r₀ o) •
              (show A.carrier.val.obj (op z') from A.carrier.val.map (γ ≫ k₁).op (a₁ o))))
      , ∀ (Y : Scheme.{0}) (y : Y ⟶ T),
        CE.objects.prop ⟨op Y⟩ ((t.app ⟨op Y⟩).toFunctor.obj ⟨⟨y⟩⟩) ↔
          ∃ z : Y ⟶ Spec (.of B), z ≫ Spec.map (CommRingCat.ofHom f₀) = y),
      let D := I.deformation
      let H := extendedReesAlgebra J
      let t := extendedReesAlgebra.param J
      let π := Spec.map (CommRingCat.ofHom (algebraMap R H))
      let ι : Spec (.of J.AssociatedGraded) ⟶ Spec (.of H) := Spec.map (CommRingCat.ofHom (extendedReesAlgebra.symbol J).toRingHom)
      ∃ (u : StackInGroupoids.Hom (schemeStack (Spec (.of H))) D.total.X)
        (_ : IsRepresentableWith (HoldsViaSome @Smooth) u)
        (r : StackInGroupoids.Hom (schemeStack (Spec (.of R))) V.total)
        (_ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (u.vcomp D.projection.left) ((schemeStackMap π).vcomp r)))
        (p : Spec (.of H) ⟶ 𝔸(PUnit.{1}; (Spec (.of K))))
        (_ : u.vcomp D.parameter = schemeStackMap p)
        (_ : p.appTop (AffineSpace.coord (Spec (.of K)) PUnit.unit) = (Scheme.ΓSpecIso (.of H)).inv t)
        (_ : ∀ (T : Scheme.{0}) (v : T ⟶ Spec (.of R)),
          CE.objects.prop ⟨op T⟩ ((r.app ⟨op T⟩).toFunctor.obj ⟨⟨v⟩⟩) ↔
            ∃ b : T ⟶ Spec (.of B), b ≫ Spec.map (CommRingCat.ofHom f₀) = v),
        ∃ (c : R →+* J.AssociatedGraded)
          (g : StackInGroupoids.Hom (schemeStack (Spec (.of J.AssociatedGraded))) D.zero.toStack)
          (_ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
            (g.vcomp (D.zero.inclusionOver D.total).left) ((schemeStackMap ι).vcomp u)))
          (_ : IsTwoCartesian g (schemeStackMap (Spec.map (CommRingCat.ofHom c))) (I.embed.left.vcomp a) τ),
          (∀ a : S, c (MvPolynomial.C a) = algebraMap R J.AssociatedGraded (MvPolynomial.C a)) ∧
          (∀ j : σ, ∃ hj, c (MvPolynomial.X (.inl j)) =
            Ideal.AssociatedGraded.mk J 1 ⟨MvPolynomial.X (.inl j), hj⟩) ∧
          ∀ j : δ, c (MvPolynomial.X (.inr j)) =
            algebraMap R J.AssociatedGraded (MvPolynomial.X (.inr j)) := by
  intro u h₀ R J T L₀ r₀ τ k hk hkb b d' v a₁ basis evL split B _ CE f₀ cut
  obtain ⟨hi,j,_,_,injG,l,hlb,hl,evG⟩ := coneSpecialization_polynomialTerminal G t₀ ht₀ e₀ d'
  obtain ⟨_,t,_,ht,injV,k₁,hkb₁,hk₁,evV⟩ := coneSpecialization_polynomialTerminal V t₀ ht₀ e₀ a₁
  have : IsIso h₀ := hi
  have : IsAffine u.base := ‹IsAffine Z›
  refine coneSpecialization_secondBundle (hG := hG) (S := S) (σ := σ) (δ := δ) (u := u)
    hW Q U G L A V D ξ hξ ι π hι w p hw cart hwv hin hpd hout sp h cell hc I a he hp pr ind
    j t ht (isRepresentableWith_smooth_of_etale ht) τ k₁ hk₁ l hl k hk h₀ hkb b d' v hlb hkb₁
    a₁ ?_ basis injV evV injG evG evL split CE f₀ (cut t k₁ hkb₁ injV evV)
  exact coneSpecialization_frameDual Q u b

end HodgeAtoms.Stack
