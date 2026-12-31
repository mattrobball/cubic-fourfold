module
import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.Tensor
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.second_marked
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.second_package
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.kernel_presentation
public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Limits
open Pseudofunctor.CoGrothendieck (map)
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

open scoped Classical
set_option backward.isDefEq.respectTransparency false in
/-- The second axis in a frame adapted to a vector subbundle. The kernel
chart and its defining immersion are constructed from the bundle charts. -/
theorem coneSpecialization_secondBundle {K : Type} [Field K]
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
    {u : W.X.toSchPseudofunctor.CoGrothendieck} :
    let R := MvPolynomial (σ ⊕ δ) S
    let J : Ideal R := Ideal.span (Set.range (fun j : σ => MvPolynomial.X (.inl j)))
    let T := Spec (.of R)
    let P := Spec (.of (MvPolynomial δ S))
    let L₀ := stackFiniteLocallyFree_biprod Q U
    let r₀ := fun j : σ ⊕ δ => (Scheme.ΓSpecIso (.of R)).inv (MvPolynomial.X j)
    ∀ (j : StackInGroupoids.Hom (schemeStack P) G.total)
      (t : StackInGroupoids.Hom (schemeStack T) V.total)
      (_ : IsRepresentableWith (HoldsViaSome @Etale) t)
      (_ : IsRepresentableWith (HoldsViaSome @Smooth) t)
      (τ : StackInGroupoids.Hom (schemeStack T) L.total),
      let x := schemePointObject j
      let y := schemePointObject t
      let z := (map V.proj).obj y
      let r₁ := fun o : δ => (Scheme.ΓSpecIso (.of (MvPolynomial δ S))).inv (MvPolynomial.X o)
      ∀ (k₁ : z ⟶ u) (_ : Nonempty (IsTerminal (CostructuredArrow.mk k₁)))
        (l : (map G.proj).obj x ⟶ u) (_ : Nonempty (IsTerminal (CostructuredArrow.mk l)))
        (k : (map L.proj).obj (schemePointObject τ) ⟶ u)
        (_ : Nonempty (IsTerminal (CostructuredArrow.mk k)))
        (h₀ : Spec (.of S) ⟶ u.base) [Mono h₀]
        (_ : k.base = Spec.map (CommRingCat.ofHom MvPolynomial.C) ≫ h₀)
        (b : σ → Q.carrier.val.obj (op u)) (d' : δ → U.carrier.val.obj (op u))
        (v : σ ⊕ δ → L₀.carrier.val.obj (op u))
        (_ : l.base = Spec.map (CommRingCat.ofHom MvPolynomial.C) ≫ h₀)
        (_ : k₁.base = Spec.map (CommRingCat.ofHom MvPolynomial.C) ≫ h₀)
        (a₁ : σ ⊕ δ → A.carrier.val.obj (op u))
        (_ : ∀ o, ∃ θ : Γ((Q.pullback u).dual.obj, ⊤), ∀ i,
          let s := ((Scheme.Modules.pullbackId u.base).hom.app (Q.pullback u).obj).app ⊤
            ((Q.pullbackIso u).hom.app (op (Over.mk (𝟙 u))) (b i))
          (verticalEvaluation (Q.pullback u) s).app ⊤ θ =
            if o = i then (1 : Γ(u.base, ⊤)) else 0)
        (_ : ∀ {z : W.X.toSchPseudofunctor.CoGrothendieck} (γ : z ⟶ u),
          (∀ i, π.val.app (op z) (A.carrier.val.map γ.op (a₁ (.inl i))) =
            Q.carrier.val.map γ.op (b i)) ∧
          ∀ i, A.carrier.val.map γ.op (a₁ (.inr i)) = ι.val.app (op z) (U.carrier.val.map γ.op (d' i)))
        (_ : ∀ (z : W.X.toSchPseudofunctor.CoGrothendieck) (γ : z ⟶ u) [IsAffine z.base],
          Function.Injective (fun t : σ ⊕ δ → Γ(z.base, ⊤) =>
            ∑ o, t o • (show A.carrier.val.obj (op z) from A.carrier.val.map γ.op (a₁ o))))
        (_ : ∀ {z' : W.X.toSchPseudofunctor.CoGrothendieck} [IsAffine z'.base]
          (γ : z' ⟶ z), A.carrier.val.map γ.op (V.universal.1 (op y)) =
            -(∑ o, γ.base.appTop (r₀ o) •
              (show A.carrier.val.obj (op z') from A.carrier.val.map (γ ≫ k₁).op (a₁ o))))
        (_ : ∀ (z : W.X.toSchPseudofunctor.CoGrothendieck) (γ : z ⟶ u) [IsAffine z.base],
          Function.Injective (fun t : δ → Γ(z.base, ⊤) =>
            ∑ o, t o • (show U.carrier.val.obj (op z) from U.carrier.val.map γ.op (d' o))))
        (_ : ∀ {z : W.X.toSchPseudofunctor.CoGrothendieck} [IsAffine z.base]
          (γ : z ⟶ (map G.proj).obj x), U.carrier.val.map γ.op (G.universal.1 (op x)) =
            -(∑ o, γ.base.appTop (r₁ o) •
              (show U.carrier.val.obj (op z) from U.carrier.val.map (γ ≫ l).op (d' o))))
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
      (_ : ∀ (Y : Scheme.{0}) (y : Y ⟶ T),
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
  intro R J T P L₀ r₀ j t ht st τ x y z r₁ k₁ hk₁ l hl k hk h₀ mono hkb b d' v hlb hk₁b a₁ hd basis
    injV evV injG evG evL split B _ CE f₀ cut Δ
  have az : IsAffine z.base := inferInstanceAs (IsAffine T)
  have ax : IsAffine ((map G.proj).obj x).base := inferInstanceAs (IsAffine P)
  have vg := evG (𝟙 _)
  have vv := evV (𝟙 _)
  rw [Category.id_comp] at vg vv
  have ug : G.universal.1 (op x) = -(∑ o, r₁ o •
      (show U.carrier.val.obj (op ((map G.proj).obj x)) from U.carrier.val.map l.op (d' o))) := by
    simp only [op_id, Stacks.PresheafOfModules.map_id_apply, Pseudofunctor.CoGrothendieck.categoryStruct_id_base,
      Scheme.Hom.id_appTop, CommRingCat.id_apply] at vg
    exact vg
  have uv : V.universal.1 (op y) = -(∑ o, r₀ o •
      (show A.carrier.val.obj (op z) from A.carrier.val.map k₁.op (a₁ o))) := by
    simp only [op_id, Stacks.PresheafOfModules.map_id_apply, Pseudofunctor.CoGrothendieck.categoryStruct_id_base,
      Scheme.Hom.id_appTop, CommRingCat.id_apply] at vv
    exact vv
  obtain ⟨m,hm,heq,base,cl,ej,sec,right⟩ :=
    coneSpecialization_kernelPresentation (R := S) (σ := σ) (δ := δ) U A V w.left hw G.proj hwv
      j t l hl k₁ hk₁ h₀ hk₁b hlb ι a₁ d' _ (hin x) ug (basis l).2 (injV _ l) (fun γ => evV γ)
  obtain ⟨C,hC,α,β,hab,sq,inputs⟩ :=
    coneSpecialization_secondPackage V D ξ hξ ι π hι G.proj w.left p hw cart hwv hpd sp
      h cell hc j t st m hm k₁ l heq a₁ b r₀ (hout y) uv (basis k₁).1
      (fun o => ⟨_,(basis k₁).2 o⟩) hd sec
  have eq : m.base ≫ k.base = l.base := by rw [hkb, ← hk₁b]; exact base
  have out := coneSpecialization_secondMarked (S := S) (σ := σ) (δ := δ) hW Q U G L I a he hp pr
    D.zero p cell ξ ind j t ht m hm τ ej l hl k hk eq h₀ hkb b d' v
    (fun o => Q.carrier.val.map l.op (b o)) (fun o => HEq.rfl) injG (by intro z' hz γ; simp_rw [right]; exact evG γ) evL split C hC α β hab sq
    (by with_reducible exact inputs) CE f₀ cut
  exact out

end HodgeAtoms.Stack
