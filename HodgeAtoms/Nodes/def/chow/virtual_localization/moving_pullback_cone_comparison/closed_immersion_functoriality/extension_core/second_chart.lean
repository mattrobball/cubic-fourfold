module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.second_coordinates
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.second_axis
public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Limits
open Pseudofunctor.CoGrothendieck (map)
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

open scoped Classical
set_option backward.isDefEq.respectTransparency false in
/-- The transition to the sum bundle supplies the Cartesian map and both
coordinate laws for the second axis of the nested family. -/
theorem coneSpecialization_secondChart {B₀ : CommRingCat.{0}} {W₀ V : StackOver (Spec B₀)}
    {w : StackOver.Hom W₀ V} (D : StackDeformationSpace w)
    {W I : StackInGroupoids.{0}}
    {hW : IsDeligneMumford W} {d e : ℕ} (Q U : StackFiniteLocallyFreeModule W)
    (G : AlgebraicVectorBundleTotalSpaceZeroSection W hW d U)
    (L : AlgebraicVectorBundleTotalSpaceZeroSection W hW e (stackFiniteLocallyFree_biprod Q U))
    (ι₀ : StackInGroupoids.Hom D.zero.toStack I) (ι₁ : StackInGroupoids.Hom I L.total)
    (he : IsClosedImmersion (ι₀.vcomp ι₁))
    (q : StackInGroupoids.Hom I G.total) (z : StackInGroupoids.Hom D.zero.toStack G.total)
    (hp : ι₁.vcomp L.proj = q.vcomp G.proj) (χ : map (ι₀.vcomp q) ≅ map z)
    {S σ δ : Type} [CommRing S] [Fintype σ] [Fintype δ]
    {u : W.toSchPseudofunctor.CoGrothendieck} {w : G.total.toSchPseudofunctor.CoGrothendieck} :
    let R := MvPolynomial (σ ⊕ δ) S
    let J : Ideal R := Ideal.span (Set.range (fun j : σ => MvPolynomial.X (.inl j)))
    ∀ (i : w.base ⟶ Spec (.of R))
    [AlgebraicGeometry.IsClosedImmersion i] (b : Spec (.of R) ⟶ Spec B₀)
    (t : StackInGroupoids.Hom (schemeStack (Spec (.of R))) V.X)
    (_ : IsRepresentableWith (HoldsViaSome @Etale) t),
    let T := Spec (.of R)
    let Δ := Scheme.IdealSheafData.deformationSpace i.ker
    let C := (Over.mk i.normalConeToBase).left
    let K := i.ker.ideal ⟨⊤, isAffineOpen_top T⟩
    ∀ (s : C ⟶ Δ.left) (_ : IsCanonicalDeformationSpecialFibre i s)
      (a : StackInGroupoids.Hom (schemeStack Δ.left) D.total.X)
      (c : StackInGroupoids.Hom (schemeStack C) D.zero.toStack)
      (_ : IsTwoCartesian a (schemeStackMap (Δ.hom ≫ (𝔸(PUnit.{1}; T) ↘ T))) D.projection.left t)
      (_ : a.vcomp D.parameter = schemeStackMap (Δ.hom ≫ AffineSpace.map PUnit.{1} b))
      (_ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (c.vcomp (D.zero.inclusionOver D.total).left) ((schemeStackMap s).vcomp a)))
      (_ : K.map (Scheme.ΓSpecIso (.of R)).hom.hom = J)
      {A : Type} [CommRing A]
    (τ : StackInGroupoids.Hom (schemeStack T) L.total)
      (CE : ClosedSubstack V.X) (f : R →+* A)
      (_ : ∀ (Y : Scheme.{0}) (y : Y ⟶ T),
        CE.objects.prop ⟨op Y⟩ ((t.app ⟨op Y⟩).toFunctor.obj ⟨⟨y⟩⟩) ↔
          ∃ z : Y ⟶ Spec (.of A), z ≫ Spec.map (CommRingCat.ofHom f) = y)
    (n : (map z).obj (schemePointObject c) ⟶ w)
    (_ : Nonempty (IsTerminal (CostructuredArrow.mk n)))
    (l : (map G.proj).obj w ⟶ u) (_ : Nonempty (IsTerminal (CostructuredArrow.mk l)))
    (k : (map L.proj).obj (schemePointObject τ) ⟶ u)
    (_ : Nonempty (IsTerminal (CostructuredArrow.mk k)))
      (_ : (show C ⟶ w.base from n.base) = i.normalConeToBase)
      (_ : i ≫ k.base = l.base)
      (h₀ : Spec (.of S) ⟶ u.base) [Mono h₀]
      (_ : k.base = Spec.map (CommRingCat.ofHom MvPolynomial.C) ≫ h₀)
    (b : σ → Q.carrier.val.obj (op u)) (d' : δ → U.carrier.val.obj (op u)),
    let r := fun j : σ ⊕ δ => (Scheme.ΓSpecIso (.of R)).inv (MvPolynomial.X j)
    let r' := fun j : δ => i.appTop (r (.inr j))
    let L₀ := stackFiniteLocallyFree_biprod Q U
    let M := stackFiniteLocallyFree_pullback G.proj Q
    let p₁ := stackFiniteLocallyFree_biprod_fst Q U
    let p₂ := stackFiniteLocallyFree_biprod_snd Q U
    let y := schemePointObject c
    let x := (map z).obj y
    let t₀ := (map L.proj).obj ((map ι₁).obj ((map ι₀).obj y))
    let v₀ := L.universal.1 (op ((map ι₁).obj ((map ι₀).obj y)))
    let Z := (map G.proj).obj x
    let f₀ := (map G.proj).map n ≫ l
    let F := fun R : δ → Γ(C, ⊤) =>
      ∑ j, R j • (show U.carrier.val.obj (op Z) from U.carrier.val.map f₀.op (d' j))
    ∀ (ψ : (M.pullback w).dual.obj ⟶ i.conormal.obj)
      (φ : Over.mk n.base ⟶ (MorphismProperty.Over.forget _ _ w.base).obj
        ((totalSpaceScheme w.base).obj (M.pullback w)))
      (_ : φ.left = (normalConeToTotalSpace i (M.pullback w) ψ).left)
      (_ : (χ.inv.app y).base = 𝟙 _),
      let s := bundleChartSection M n φ
      ∀ (_ : HEq (p₁.val.app (op t₀) v₀) (M.carrier.val.map (χ.hom.app y).op s))
      (_ : HEq (p₂.val.app (op t₀) v₀) (G.universal.1 (op ((map q).obj ((map ι₀).obj y)))))
      (b' : σ → M.carrier.val.obj (op w)) (_ : ∀ j, HEq (b' j) (Q.carrier.val.map l.op (b j)))
      (_ : Function.Injective F)
      (_ : U.carrier.val.map ((map G.proj).map n).op (G.universal.1 (op w)) =
        -F (fun j => n.base.appTop (r' j)))
      (a : σ ⊕ δ → L₀.carrier.val.obj (op u))
      (_ : ∀ γ : Z ⟶ (map L.proj).obj (schemePointObject τ),
        L₀.carrier.val.map γ.op (L.universal.1 (op (schemePointObject τ))) =
          -(∑ j, γ.base.appTop (r j) •
            (show L₀.carrier.val.obj (op Z) from L₀.carrier.val.map (γ ≫ k).op (a j))))
      (_ : ∀ R : σ ⊕ δ → Γ(C, ⊤),
        let v₀' := -(∑ j, R j • (show L₀.carrier.val.obj (op Z) from L₀.carrier.val.map f₀.op (a j)))
        p₁.val.app (op Z) v₀' =
          -(∑ j, R (.inl j) • (show Q.carrier.val.obj (op Z) from Q.carrier.val.map f₀.op (b j))) ∧
        p₂.val.app (op Z) v₀' = -F (fun j => R (.inr j)))
      (_ : ∀ j : σ, ∃ (θ : Γ((M.pullback w).dual.obj, ⊤)) (s : Γ(i.ker.sheaf, ⊤)),
        (∀ l, let t := ((Scheme.Modules.pullbackId w.base).hom.app (M.pullback w).obj).app ⊤
                  ((M.pullbackIso w).hom.app (op (Over.mk (𝟙 w))) (b' l))
              (verticalEvaluation (M.pullback w) t).app ⊤ θ =
                if j = l then (1 : Γ(w.base, ⊤)) else 0) ∧
        i.ker.sheafι.app ⊤ s = (Scheme.ΓSpecIso (.of R)).inv (MvPolynomial.X (.inl j)) ∧
        ψ.app ⊤ θ = -(Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv ⊤
          (i.pullbackSections i.ker.sheaf ⊤ s))),
      let H := extendedReesAlgebra J
      let t := extendedReesAlgebra.param J
      let π := Spec.map (CommRingCat.ofHom (algebraMap R H))
      let ι : Spec (.of J.AssociatedGraded) ⟶ Spec (.of H) := Spec.map (CommRingCat.ofHom (extendedReesAlgebra.symbol J).toRingHom)
      ∃ (u : StackInGroupoids.Hom (schemeStack (Spec (.of H))) D.total.X)
        (_ : IsRepresentableWith (HoldsViaSome @Smooth) u)
        (r : StackInGroupoids.Hom (schemeStack (Spec (.of R))) V.X)
        (_ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (u.vcomp D.projection.left) ((schemeStackMap π).vcomp r)))
        (p : Spec (.of H) ⟶ 𝔸(PUnit.{1}; (Spec B₀)))
        (_ : u.vcomp D.parameter = schemeStackMap p)
        (_ : p.appTop (AffineSpace.coord (Spec B₀) PUnit.unit) = (Scheme.ΓSpecIso (.of H)).inv t)
        (_ : ∀ (T : Scheme.{0}) (v : T ⟶ Spec (.of R)),
          CE.objects.prop ⟨op T⟩ ((r.app ⟨op T⟩).toFunctor.obj ⟨⟨v⟩⟩) ↔
            ∃ b : T ⟶ Spec (.of A), b ≫ Spec.map (CommRingCat.ofHom f) = v),
        ∃ (c : R →+* J.AssociatedGraded)
          (g : StackInGroupoids.Hom (schemeStack (Spec (.of J.AssociatedGraded))) D.zero.toStack)
          (_ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
            (g.vcomp (D.zero.inclusionOver D.total).left) ((schemeStackMap ι).vcomp u)))
          (_ : IsTwoCartesian g (schemeStackMap (Spec.map (CommRingCat.ofHom c))) (ι₀.vcomp ι₁) τ),
          (∀ a : S, c (MvPolynomial.C a) = algebraMap R J.AssociatedGraded (MvPolynomial.C a)) ∧
          (∀ j : σ, ∃ hj, c (MvPolynomial.X (.inl j)) =
            Ideal.AssociatedGraded.mk J 1 ⟨MvPolynomial.X (.inl j), hj⟩) ∧
          ∀ j : δ, c (MvPolynomial.X (.inr j)) =
            algebraMap R J.AssociatedGraded (MvPolynomial.X (.inr j)) := by
  intro R J i hi b₀ t ht T Δ C K s hs a c sq hpar hc ej A _ τ CE f cut n hn l hl k hk hnbase hil h₀ _ hkb b d'
    r r' L₀ M p₁ p₂ y x t₀ v₀ Z f₀ F ψ φ hφ hb s₀ h₁ h₂ b' hb' inj evG a₀ evL split inputs
  obtain ⟨h,cart,base,hv,right⟩ :=
    coneSpecialization_secondCoordinates Q U G L ι₀ ι₁ he q z hp χ c τ n hn l hl k hk b d' r r'
      hb s₀ h₁ h₂ b' hb' inj evG a₀ evL split
  let p : Over.mk n.base ⟶ Over.mk i.normalConeToBase :=
    Over.homMk (𝟙 C) ((Category.id_comp _).trans hnbase.symm)
  let p' : Over.mk i.normalConeToBase ⟶ Over.mk n.base :=
    Over.homMk (𝟙 C) ((Category.id_comp _).trans hnbase)
  refine coneSpecialization_secondAxis (S := S) (σ := σ) (δ := δ) D M n i b₀ t ht s hs a c sq hpar hc ej
    (ι₀.vcomp ι₁) τ h cart CE f cut ψ p p' ?_ φ ?_ b' (fun j => h.appTop (r (.inl j))) hv ?_ inputs ?_ ?_
  · exact Over.OverMorphism.ext (Category.id_comp (𝟙 C))
  · exact hφ.trans (Category.id_comp _).symm
  · intro j
    change Scheme.Hom.appTop (𝟙 C) (h.appTop (r (.inl j))) = _
    rw [Scheme.Hom.id_appTop]
    rfl
  · apply (cancel_mono h₀).mp
    rw [Category.assoc, Category.assoc, ← hkb, base, Category.assoc, hil]
    exact congrArg (fun v : C ⟶ w.base => v ≫ l.base) hnbase
  · intro j
    refine (right j).trans ?_
    rw [← hnbase, Scheme.Hom.comp_appTop]
    rfl

end HodgeAtoms.Stack
