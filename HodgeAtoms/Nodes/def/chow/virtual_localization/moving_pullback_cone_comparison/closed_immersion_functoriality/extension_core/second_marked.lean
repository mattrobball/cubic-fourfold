module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.second_chart
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.prescribed_chart
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.subbundle
import HodgeAtoms.Nodes.def.stack_layer.stack_over.of_slice_map.iso.inv.api
public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Limits
open Pseudofunctor.CoGrothendieck (map)
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

open scoped Classical
set_option backward.isDefEq.respectTransparency false in
/-- Evaluate the marked embedding of the normal cone of a subbundle in a
polynomial chart of its total space. -/
theorem coneSpecialization_secondMarked {K : Type} [Field K]
    {W V : StackOver (Spec (.of K))} (hW : IsDeligneMumford W.X)
    {d e r : ℕ} (Q U : StackFiniteLocallyFreeModule W.X)
    (G : AlgebraicVectorBundleTotalSpaceZeroSection W.X hW d U)
    {hG : IsSeparatedDMFiniteType (bundleTotalSpace hW G)}
    (L : AlgebraicVectorBundleTotalSpaceZeroSection W.X hW e (stackFiniteLocallyFree_biprod Q U))
    {w : StackOver.Hom (bundleTotalSpace hW G) V}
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
    {X : StackInGroupoids.{0}} (f : StackInGroupoids.Hom W.X X)
    (p : StackInGroupoids.Hom V.X X)
    (cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := G.total.toSchPseudofunctor) (G := X.toSchPseudofunctor))
          (G.proj.vcomp f) (w.left.vcomp p))
    (ξ : StackConormalSurjection f Q) (ind : I.IsInducedBy p cell ξ)
    {S σ δ : Type} [CommRing S] [Fintype σ] [Fintype δ]
    {u : W.X.toSchPseudofunctor.CoGrothendieck} :
    let R := MvPolynomial (σ ⊕ δ) S
    let J : Ideal R := Ideal.span (Set.range (fun j : σ => MvPolynomial.X (.inl j)))
    let T := Spec (.of R)
    let P := Spec (.of (MvPolynomial δ S))
    let M := stackFiniteLocallyFree_pullback G.proj Q
    let L₀ := stackFiniteLocallyFree_biprod Q U
    let r₀ := fun j : σ ⊕ δ => (Scheme.ΓSpecIso (.of R)).inv (MvPolynomial.X j)
    ∀ (j : StackInGroupoids.Hom (schemeStack P) G.total)
      (t : StackInGroupoids.Hom (schemeStack T) V.X)
      (_ : IsRepresentableWith (HoldsViaSome @Etale) t)
      (m : (map w.left).obj (schemePointObject j) ⟶ schemePointObject t)
      (_ : Nonempty (IsTerminal (CostructuredArrow.mk m)))
      [cl : AlgebraicGeometry.IsClosedImmersion (show P ⟶ T from m.base)]
      (τ : StackInGroupoids.Hom (schemeStack T) L.total),
      let x := schemePointObject j
      let i : P ⟶ T := m.base
      ∀ (_ : (i.ker.ideal ⟨⊤, isAffineOpen_top T⟩).map (Scheme.ΓSpecIso (.of R)).hom.hom = J)
        (l : (map G.proj).obj x ⟶ u) (_ : Nonempty (IsTerminal (CostructuredArrow.mk l)))
        (k : (map L.proj).obj (schemePointObject τ) ⟶ u)
        (_ : Nonempty (IsTerminal (CostructuredArrow.mk k)))
        (_ : i ≫ k.base = l.base)
        (h₀ : Spec (.of S) ⟶ u.base) [Mono h₀]
        (_ : k.base = Spec.map (CommRingCat.ofHom MvPolynomial.C) ≫ h₀)
        (b : σ → Q.carrier.val.obj (op u)) (d' : δ → U.carrier.val.obj (op u))
        (v : σ ⊕ δ → L₀.carrier.val.obj (op u))
        (b' : σ → M.carrier.val.obj (op x)) (_ : ∀ j, HEq (b' j) (Q.carrier.val.map l.op (b j)))
        (_ : ∀ (z : W.X.toSchPseudofunctor.CoGrothendieck) (γ : z ⟶ u) [IsAffine z.base],
          Function.Injective (fun t : δ → Γ(z.base, ⊤) =>
            ∑ o, t o • (show U.carrier.val.obj (op z) from U.carrier.val.map γ.op (d' o))))
        (_ : ∀ {z : W.X.toSchPseudofunctor.CoGrothendieck} [IsAffine z.base]
          (γ : z ⟶ (map G.proj).obj x), U.carrier.val.map γ.op (G.universal.1 (op x)) =
            -(∑ o, γ.base.appTop (i.appTop (r₀ (.inr o))) •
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
        (C : ClosedBaseChangeChart f) (hC : IsRepresentableWith (HoldsViaSome @Smooth) C.t)
        (α : (map G.proj).obj x ⟶ C.u) (β : (map p).obj (schemePointObject t) ⟶ schemePointObject C.t)
        (_ : (map f).map α ≫ C.arrow =
          squareCellComponent G.proj f w.left p cell x ≫ (map p).map m ≫ β)
        (sq : IsPullback i (show P ⟶ C.u.base from α.base)
          (show T ⟶ C.T from β.base) C.immersion),
        let E := M.pullback x
        let ψ : E.dual.obj ⟶ i.conormal.obj :=
          (dualPullbackIsoOfIso α.base _ _ (stackFiniteLocallyFree_trans Q α)).inv ≫
            (Scheme.Modules.pullback α.base).map (ξ.map C hC) ≫
            @conormalCartesianMap _ _ _ _ _ _ _ _ C.closed cl sq
        ∀ (_ : ∀ j : σ, ∃ (θ : Γ((M.pullback x).dual.obj, ⊤)) (s : Γ(i.ker.sheaf, ⊤)),
        (∀ l, let t := ((Scheme.Modules.pullbackId x.base).hom.app (M.pullback x).obj).app ⊤
                  ((M.pullbackIso x).hom.app (op (Over.mk (𝟙 x))) (b' l))
              (verticalEvaluation (M.pullback x) t).app ⊤ θ =
                if j = l then (1 : Γ(x.base, ⊤)) else 0) ∧
        i.ker.sheafι.app ⊤ s = (Scheme.ΓSpecIso (.of R)).inv (MvPolynomial.X (.inl j)) ∧
        ψ.app ⊤ θ = -(Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv ⊤
          (i.pullbackSections i.ker.sheaf ⊤ s)))
        {A : Type} [CommRing A]
      (CE : ClosedSubstack V.X) (f₀ : R →+* A)
      (_ : ∀ (Y : Scheme.{0}) (y : Y ⟶ T),
        CE.objects.prop ⟨op Y⟩ ((t.app ⟨op Y⟩).toFunctor.obj ⟨⟨y⟩⟩) ↔
          ∃ z : Y ⟶ Spec (.of A), z ≫ Spec.map (CommRingCat.ofHom f₀) = y),
      let D := I.deformation
      let H := extendedReesAlgebra J
      let t := extendedReesAlgebra.param J
      let π := Spec.map (CommRingCat.ofHom (algebraMap R H))
      let ι : Spec (.of J.AssociatedGraded) ⟶ Spec (.of H) := Spec.map (CommRingCat.ofHom (extendedReesAlgebra.symbol J).toRingHom)
      ∃ (u : StackInGroupoids.Hom (schemeStack (Spec (.of H))) D.total.X)
        (_ : IsRepresentableWith (HoldsViaSome @Smooth) u)
        (r : StackInGroupoids.Hom (schemeStack (Spec (.of R))) V.X)
        (_ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (u.vcomp D.projection.left) ((schemeStackMap π).vcomp r)))
        (p : Spec (.of H) ⟶ 𝔸(PUnit.{1}; (Spec (.of K))))
        (_ : u.vcomp D.parameter = schemeStackMap p)
        (_ : p.appTop (AffineSpace.coord (Spec (.of K)) PUnit.unit) = (Scheme.ΓSpecIso (.of H)).inv t)
        (_ : ∀ (T : Scheme.{0}) (v : T ⟶ Spec (.of R)),
          CE.objects.prop ⟨op T⟩ ((r.app ⟨op T⟩).toFunctor.obj ⟨⟨v⟩⟩) ↔
            ∃ b : T ⟶ Spec (.of A), b ≫ Spec.map (CommRingCat.ofHom f₀) = v),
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
  intro R J T P M L₀ r₀ j t ht m hm cl τ x i ej l hl k hk hil h₀ mono hkb b d' v b' hb' inj evG evL split
    C hC α β hab sq E ψ inputs A _ CE f₀ cut D
  let B : ClosedBaseChangeChart w.left := ⟨T,t,x,m,cl,hm⟩
  obtain ⟨χ,H⟩ := coneSpecialization_prescribedChart I cell ξ ind
  obtain ⟨s,hs,a₀,cart,par,c,hc,n,hnb,φ,hn,hφ,hu⟩ := H B ht j rfl C hC α β hab sq
  let y := schemePointObject c
  let z := (map G.proj).obj ((map D.zeroProjection.left).obj y)
  let γ := (map G.proj).map n
  have aff : IsAffine z.base :=
    isAffine_of_isAffineHom (show (Over.mk i.normalConeToBase).left ⟶ P from i.normalConeToBase)
  have hb : ((coGrothendieckMapIso χ).inv.app y).base = 𝟙 _ :=
    (congrArg (fun k => k.base) (coGrothendieckMapIso_inv_app χ y)).trans
      (Pseudofunctor.CoGrothendieck.ι_map_base _ _ _)
  have proj := pr ((map I.embed.left).obj y)
  let base : T ⟶ Spec (.of K) := V.str ((t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩)
  have out := @coneSpecialization_secondChart _ _ _ w D W.X I.bundle.total hW d e Q U G L I.embed.left a he
    I.bundle.proj D.zeroProjection.left hp (coGrothendieckMapIso χ) S σ δ _ _ _ u x i cl base t ht s hs a₀ c cart par ⟨hc⟩ ej A _ τ CE f₀ cut
    n hn l hl k hk hnb hil h₀ mono hkb b d' ψ φ hφ hb (proj.1.trans (heq_of_eq hu)) proj.2 b' hb'
    (inj z (γ ≫ l)) (evG γ) v (fun γ' => evL γ') (split (γ ≫ l)) inputs
  with_reducible exact out

end HodgeAtoms.Stack
