module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.polynomial_axis
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.axis_symbol
public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

open scoped Classical
set_option backward.isDefEq.respectTransparency false in
/-- On the second axis, the vertical variables specialize to their symbols,
and the coefficient ring and kernel variables specialize to scalars. -/
theorem coneSpecialization_secondAxis {B₀ : CommRingCat.{0}} {W V : StackOver (Spec B₀)}
    {w : StackOver.Hom W V} (D : StackDeformationSpace w)
    {S σ δ : Type} [CommRing S] [Fintype σ]
    {X : StackInGroupoids.{0}} (L : StackFiniteLocallyFreeModule X)
    {x u : X.toSchPseudofunctor.CoGrothendieck} (n : x ⟶ u) :
    let R := MvPolynomial (σ ⊕ δ) S
    let J : Ideal R := Ideal.span (Set.range (fun j : σ => MvPolynomial.X (.inl j)))
    ∀ (i : u.base ⟶ Spec (.of R))
    [AlgebraicGeometry.IsClosedImmersion i] (b : Spec (.of R) ⟶ Spec B₀)
    (t : StackInGroupoids.Hom (schemeStack (Spec (.of R))) V.X)
    (_ : IsRepresentableWith (HoldsViaSome @Etale) t),
    let T := Spec (.of R)
    let Δ := Scheme.IdealSheafData.deformationSpace i.ker
    let C := (Over.mk i.normalConeToBase).left
    let I := i.ker.ideal ⟨⊤, isAffineOpen_top T⟩
    ∀ (s : C ⟶ Δ.left) (_ : IsCanonicalDeformationSpecialFibre i s)
      (a : StackInGroupoids.Hom (schemeStack Δ.left) D.total.X)
      (c : StackInGroupoids.Hom (schemeStack C) D.zero.toStack)
      (_ : IsTwoCartesian a (schemeStackMap (Δ.hom ≫ (𝔸(PUnit.{1}; T) ↘ T))) D.projection.left t)
      (_ : a.vcomp D.parameter = schemeStackMap (Δ.hom ≫ AffineSpace.map PUnit.{1} b))
      (_ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (c.vcomp (D.zero.inclusionOver D.total).left) ((schemeStackMap s).vcomp a)))
      (_ : I.map (Scheme.ΓSpecIso (.of R)).hom.hom = J)
      {N : StackInGroupoids.{0}} {A : Type} [CommRing A]
      (embed : StackInGroupoids.Hom D.zero.toStack N)
      (v : StackInGroupoids.Hom (schemeStack (Spec (.of R))) N)
      (h : C ⟶ Spec (.of R)) (_ : IsTwoCartesian c (schemeStackMap h) embed v)
      (CE : ClosedSubstack V.X) (f : R →+* A)
      (_ : ∀ (Y : Scheme.{0}) (y : Y ⟶ T),
        CE.objects.prop ⟨op Y⟩ ((t.app ⟨op Y⟩).toFunctor.obj ⟨⟨y⟩⟩) ↔
          ∃ z : Y ⟶ Spec (.of A), z ≫ Spec.map (CommRingCat.ofHom f) = y)
      (q : (L.pullback u).dual.obj ⟶ i.conormal.obj)
      (p : Over.mk n.base ⟶ Over.mk i.normalConeToBase)
      (p' : Over.mk i.normalConeToBase ⟶ Over.mk n.base) (_ : p' ≫ p = 𝟙 _)
      (φ : Over.mk n.base ⟶ (MorphismProperty.Over.forget _ _ u.base).obj
        ((totalSpaceScheme u.base).obj (L.pullback u)))
      (_ : φ.left = p.left ≫ (normalConeToTotalSpace i (L.pullback u) q).left)
      (b' : σ → L.carrier.val.obj (op u)) (r : σ → Γ(x.base, ⊤))
      (_ : bundleChartSection L n φ =
        -(∑ j, r j • (show L.carrier.val.obj (op x) from L.carrier.val.map n.op (b' j))))
      (_ : ∀ j, p'.left.appTop (r j) =
        h.appTop ((Scheme.ΓSpecIso (.of R)).inv (MvPolynomial.X (.inl j))))
      (_ : ∀ j : σ, ∃ (θ : Γ((L.pullback u).dual.obj, ⊤)) (s : Γ(i.ker.sheaf, ⊤)),
        (∀ l, let t := ((Scheme.Modules.pullbackId u.base).hom.app (L.pullback u).obj).app ⊤
                  ((L.pullbackIso u).hom.app (op (Over.mk (𝟙 u))) (b' l))
              (verticalEvaluation (L.pullback u) t).app ⊤ θ =
                if j = l then (1 : Γ(u.base, ⊤)) else 0) ∧
        i.ker.sheafι.app ⊤ s = (Scheme.ΓSpecIso (.of R)).inv (MvPolynomial.X (.inl j)) ∧
        q.app ⊤ θ = -(Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv ⊤
          (i.pullbackSections i.ker.sheaf ⊤ s)))
      (_ : h ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C (σ := σ ⊕ δ) (R := S))) =
        (i.normalConeToBase ≫ i) ≫ Spec.map (CommRingCat.ofHom MvPolynomial.C))
      (_ : ∀ j : δ, h.appTop ((Scheme.ΓSpecIso (.of R)).inv (MvPolynomial.X (.inr j))) =
        (i.normalConeToBase ≫ i).appTop ((Scheme.ΓSpecIso (.of R)).inv (MvPolynomial.X (.inr j)))),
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
          (_ : IsTwoCartesian g (schemeStackMap (Spec.map (CommRingCat.ofHom c))) embed v),
          (∀ a : S, c (MvPolynomial.C a) = algebraMap R J.AssociatedGraded (MvPolynomial.C a)) ∧
          (∀ j : σ, ∃ hj, c (MvPolynomial.X (.inl j)) =
            Ideal.AssociatedGraded.mk J 1 ⟨MvPolynomial.X (.inl j), hj⟩) ∧
          ∀ j : δ, c (MvPolynomial.X (.inr j)) =
            algebraMap R J.AssociatedGraded (MvPolynomial.X (.inr j)) := by
  intro R J i hi b t ht T Δ C I s hs a c sq hp hc ej N A _ embed v h cart CE f cut q p p' pp φ hφ b' r hv hr inputs base right
  refine coneSpecialization_polynomialAxis D i b t ht J s hs a c sq hp hc ej embed v h cart CE f cut
    (fun d => (∀ a : S, d (MvPolynomial.C a) = algebraMap R J.AssociatedGraded (MvPolynomial.C a)) ∧
      (∀ j : σ, ∃ hj, d (MvPolynomial.X (.inl j)) =
        Ideal.AssociatedGraded.mk J 1 ⟨MvPolynomial.X (.inl j), hj⟩) ∧
      ∀ j : δ, d (MvPolynomial.X (.inr j)) =
        algebraMap R J.AssociatedGraded (MvPolynomial.X (.inr j))) ?_
  intro d scalar symbol
  refine ⟨fun a => scalar _ _ ?_, ?_, fun j => scalar _ _ (right j)⟩
  · let g : CommRingCat.of S ⟶ CommRingCat.of R := CommRingCat.ofHom MvPolynomial.C
    have he := ConcreteCategory.congr_hom
      (congrArg Scheme.Hom.appTop base) ((Scheme.ΓSpecIso (.of S)).inv a)
    have hn := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality g) a
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at hn he
    exact (congrArg (fun x => h.appTop x) hn).trans (he.trans
      (congrArg (fun x => (i.normalConeToBase ≫ i).appTop x) hn.symm))
  · intro j
    obtain ⟨θ,s',hd,hsec,hq⟩ := inputs j
    refine coneSpecialization_axisSymbol L n i q p φ hφ b' r hv j θ hd p' pp J _ _ s' hsec hq ?_
    rw [hr]
    exact symbol _

end HodgeAtoms.Stack
