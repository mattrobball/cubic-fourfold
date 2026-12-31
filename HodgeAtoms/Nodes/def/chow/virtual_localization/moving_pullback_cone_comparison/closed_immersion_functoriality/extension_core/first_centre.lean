module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.zero_chart
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.axis_inputs
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.first_scalar
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.first_zero
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.first_ideal
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open Pseudofunctor.CoGrothendieck (map)
open scoped MonoidalCategory Pseudofunctor.StrongTrans Classical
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

theorem coneSpecialization_firstCentre {F M : StackInGroupoids.{0}} {hM : IsDeligneMumford M}
    {r : ℕ} {Q : StackFiniteLocallyFreeModule M}
    (D : AlgebraicVectorBundleTotalSpaceZeroSection M hM r Q)
    {w : StackInGroupoids.Hom F M} {z : StackInGroupoids.Hom F D.total}
    (hz : z = w.vcomp D.zero) {N : StackFiniteLocallyFreeModule F}
    (ν : StackConormalSurjection w N)
    (ξ : StackConormalSurjection D.zero Q) (hξ : BundleVerticalConormal D ξ) :
    let E := stackFiniteLocallyFree_pullback w Q
    let Y := stackFiniteLocallyFree_pullback (𝟙 F.toSchPseudofunctor) N
    let L := stackFiniteLocallyFree_biprod E Y
    ∀ (lam : StackConormalSurjection z L)
      (_ : ∀ (A : ClosedBaseChangeChart z) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t),
      let e : map z = map w ⋙ map D.zero :=
        (congrArg map hz).trans (Pseudofunctor.CoGrothendieck.map_comp_eq w D.zero)
      let m := eqToHom (Functor.congr_obj e A.u).symm ≫ A.arrow
      let n := eqToHom (Functor.congr_obj ((Pseudofunctor.CoGrothendieck.map_comp_eq D.zero D.proj).symm.trans
        ((congrArg map D.proj_zero).trans (Pseudofunctor.CoGrothendieck.map_id_eq _))) ((map w).obj A.u)).symm ≫
        (map D.proj).map m
      let X := (stackFiniteLocallyFree_pullback w Q).pullback A.u
      let Y := (stackFiniteLocallyFree_pullback (𝟙 F.toSchPseudofunctor) N).pullback A.u
      (∀ (C : ClosedBaseChangeChart D.zero) (hC : IsRepresentableWith (HoldsViaSome @Smooth) C.t)
        (a : (map w).obj A.u ⟶ C.u) (b : schemePointObject A.t ⟶ schemePointObject C.t)
        (_ : (map D.zero).map a ≫ C.arrow = m ≫ b)
        (sq : A.immersion ≫ b.base = a.base ≫ C.immersion),
        (dualPullbackIsoOfIso a.base _ _ (stackFiniteLocallyFree_trans Q a)).hom ≫
          (FiniteLocallyFreeSheaf.dualFunctor.map (biprod.fst : X ⊞ Y ⟶ X).op).hom ≫ lam.map A hA =
          (Scheme.Modules.pullback a.base).map (ξ.map C hC) ≫ @conormalSquareMap _ _ _ _ _ _ _ _ (ClosedBaseChangeChart.immersion_closed _) (ClosedBaseChangeChart.immersion_closed A) sq) ∧
      (∀ (B : ClosedBaseChangeChart w) (hB : IsRepresentableWith (HoldsViaSome @Smooth) B.t)
        (a : A.u ⟶ B.u) (b : (map D.proj).obj (schemePointObject A.t) ⟶ schemePointObject B.t)
        (_ : (map w).map a ≫ B.arrow = n ≫ b)
        (sq : A.immersion ≫ b.base = a.base ≫ B.immersion),
        (dualPullbackIsoOfIso a.base _ _ (stackFiniteLocallyFree_trans N a)).hom ≫
          (FiniteLocallyFreeSheaf.dualFunctor.map (biprod.snd : X ⊞ Y ⟶ Y).op).hom ≫ lam.map A hA =
          (Scheme.Modules.pullback a.base).map (ν.map B hB) ≫ @conormalSquareMap _ _ _ _ _ _ _ _ (ClosedBaseChangeChart.immersion_closed _) (ClosedBaseChangeChart.immersion_closed A) sq))
      (B : ClosedBaseChangeChart w) [IsAffine B.T] [IsAffine B.u.base]
      (hB : IsRepresentableWith (HoldsViaSome @Smooth) B.t)

      {R σ ρ : Type} [CommRing R] [Fintype σ] (I J : Ideal R)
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
      (hτ : IsRepresentableWith (HoldsViaSome @Smooth) τ)
      (k : (map D.proj).obj (schemePointObject τ) ⟶ y)
      (_ : k.base = Spec.map (CommRingCat.ofHom MvPolynomial.C) ≫
        Spec.map (CommRingCat.ofHom e₀.symm.toRingHom) ≫ B.T.isoSpec.inv)
      (_ : Nonempty (IsTerminal (CostructuredArrow.mk k)))
      (_ : ∀ (x : M.toSchPseudofunctor.CoGrothendieck) (a : x ⟶ y) [IsAffine x.base],
        Function.Injective (fun t : σ → Γ(x.base, ⊤) =>
          ∑ i, t i • (show Q.carrier.val.obj (op x) from Q.carrier.val.map a.op (v i))))
      (_ : ∀ {x : M.toSchPseudofunctor.CoGrothendieck} [IsAffine x.base]
        (γ : x ⟶ (map D.proj).obj (schemePointObject τ)),
        Q.carrier.val.map γ.op (D.universal.1 (op (schemePointObject τ))) =
          -(∑ i, γ.base.appTop (r i) •
            (show Q.carrier.val.obj (op x) from Q.carrier.val.map (γ ≫ k).op (v i)))),
    ∃ (δ : (map z).obj B.u ⟶ schemePointObject τ)
      (hδ : AlgebraicGeometry.IsClosedImmersion (show B.u.base ⟶ Spec P from δ.base))
      (term : Nonempty (IsTerminal (CostructuredArrow.mk δ))),
      let A : ClosedBaseChangeChart z := ⟨Spec P,τ,B.u,δ,hδ,term⟩
      (A.immersion.ker.ideal ⟨⊤,isAffineOpen_top (Spec P)⟩).map (Scheme.ΓSpecIso P).hom.hom =
        J.map c₀ ⊔ Ideal.span (Set.range MvPolynomial.X) ∧
      (∀ x, A.immersion.appTop ((Scheme.ΓSpecIso P).inv (c₀ x)) = e₁ (Ideal.Quotient.mk J x)) ∧
      ∀ i : σ ⊕ ρ, ∃ (θ : Γ((L.pullback B.u).dual.obj, ⊤)) (t : Γ(A.immersion.ker.sheaf, ⊤)),
        (∀ l, (verticalEvaluation (L.pullback B.u) S(L,B.u,s l)).app ⊤ θ =
          if i = l then (1 : Γ(B.u.base, ⊤)) else 0) ∧
        A.immersion.ker.sheafι.app ⊤ t =
          (Scheme.ΓSpecIso P).inv (Sum.elim MvPolynomial.X (fun i => c₀ (β i)) i) ∧
        (lam.map A hτ).app ⊤ θ = -K(A.immersion,t) := by
  intro E Y L lam law B _ _ hB R σ ρ _ _ I J e₀ e₁ link β v u s hl hr hd hn P c₀ r y τ hτ k kb kt inj ev
  have : IsAffine ((map D.proj).obj ((map D.zero).obj y)).base := ‹IsAffine B.T›
  have : IsAffine ((map D.proj).obj (schemePointObject τ)).base := inferInstanceAs (IsAffine (Spec P))
  obtain ⟨c,hc,ct,ret,cp,hzero⟩ := coneSpecialization_firstZero D B.t τ k kt v r (fun a => inj _ a) (fun γ => ev γ)
  obtain ⟨δ,hδ,term,eq,hm,hk⟩ := coneSpecialization_zeroPasteChart D hz B τ c hc ct k ret
  let A : ClosedBaseChangeChart z := ⟨Spec P,τ,B.u,δ,hδ,term⟩
  let C : ClosedBaseChangeChart D.zero := ⟨Spec P,τ,y,c,hc,ct⟩
  have sq : A.immersion ≫ k.base = 𝟙 B.u.base ≫ B.immersion := by
    change δ.base ≫ k.base = _
    rw [eq,Category.assoc,cp,Category.comp_id,Category.id_comp]
  have sv : A.immersion ≫ 𝟙 (Spec P) = B.arrow.base ≫ C.immersion := (Category.comp_id _).trans eq
  have scalar := coneSpecialization_firstScalar (σ := σ) e₀ k.base kb
  have base : ∀ x, A.immersion.appTop ((Scheme.ΓSpecIso P).inv (c₀ x)) = e₁ (Ideal.Quotient.mk J x) := by
    intro x
    rw [RingHom.comp_apply, ← scalar, ← link]
    exact ConcreteCategory.congr_hom ((Scheme.Hom.comp_appTop _ _).symm.trans
      (congrArg Scheme.Hom.appTop (sq.trans (Category.id_comp _)))) _
  have vars : ∀ i, A.immersion.appTop (r i) = 0 := by
    intro i
    change δ.base.appTop (r i) = _
    rw [eq,Scheme.Hom.comp_appTop,CommRingCat.comp_apply]
    exact (congrArg B.immersion.appTop (hzero i)).trans (map_zero _)
  refine ⟨δ,hδ,term,coneSpecialization_firstIdeal I J e₁ A.immersion base vars,base,?_⟩
  let gen := fun i : σ ⊕ ρ => (Scheme.ΓSpecIso P).inv (Sum.elim MvPolynomial.X (fun i => c₀ (β i)) i)
  have mem (i) : gen i ∈ A.immersion.ker.sections ⊤ := by
    rw [Scheme.IdealSheafData.sections_eq_ideal _ ⟨⊤,isAffineOpen_top (Spec P)⟩,
      ← Scheme.Hom.ker_appTop_eq_ideal_ker,RingHom.mem_ker]
    cases i with
    | inl i => exact vars i
    | inr i =>
      obtain ⟨_,_,t,ht,_⟩ := hn i
      change A.immersion.appTop ((Scheme.ΓSpecIso P).inv (c₀ (β i))) = 0
      rw [base,← link,ht]
      exact (Scheme.Hom.ker_appTop_eq_ideal_ker B.immersion).ge
        ((Scheme.IdealSheafData.sections_eq_ideal _ ⟨⊤,isAffineOpen_top B.T⟩).le
          (B.immersion.ker.sheafι_app_mem ⊤ t))
  let g := fun i => A.immersion.ker.sectionMk (gen i) (mem i)
  have hg (i) : A.immersion.ker.sheafι.app ⊤ (g i) = gen i := by simp [g]
  have hor := (law A hτ).2 B hB (𝟙 B.u) k
    (by rw [(map w).map_id,Category.id_comp]; exact hk.symm) sq
  have ver := (law A hτ).1 C hτ B.arrow (𝟙 _) (hm.trans (Category.comp_id _).symm) sv
  have et := ev (𝟙 _)
  have mid {X : StackInGroupoids.{0}} (G : StackFiniteLocallyFreeModule X)
      (x : X.toSchPseudofunctor.CoGrothendieck) (t : G.carrier.val.obj (op x)) :
      G.carrier.val.map (𝟙 x).op t = t :=
    ConcreteCategory.congr_hom (G.carrier.val.presheaf.map_id (op x)) t
  rw [mid,Category.id_comp] at et
  simp only [show Pseudofunctor.CoGrothendieck.Hom.base (𝟙 ((map D.proj).obj (schemePointObject τ))) = 𝟙 (Spec P) from rfl, Scheme.Hom.id_appTop] at et
  have coord := coneSpecialization_axisInputs D ξ hξ w ν C hτ B hB B.u A.immersion B.arrow
    (𝟙 _) sv (𝟙 B.u) k.base sq k v u r et hd g
    (fun i => by rw [hg,Scheme.Hom.id_appTop]; rfl)
    (fun i => by
      obtain ⟨θ,hθ,t,ht,ht'⟩ := hn i
      refine ⟨θ,hθ,t,?_,ht'⟩
      rw [hg,← ht,scalar]; rfl)
    (lam.map A hτ) ver hor s
    (fun i => by
      have ht : verticalChartArrow D C ≫ k = 𝟙 _ := ret
      rw [ht,mid]; exact hl i)
    (fun i => by rw [mid]; exact hr i)
  intro i
  obtain ⟨θ,hθ,hq⟩ := coord i
  exact ⟨θ,g i,hθ,hg i,hq⟩
end HodgeAtoms.Stack
