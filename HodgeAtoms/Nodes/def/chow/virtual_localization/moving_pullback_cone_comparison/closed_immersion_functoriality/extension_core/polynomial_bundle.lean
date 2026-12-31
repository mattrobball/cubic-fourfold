module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.polynomial_atlas
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.polynomial_zero
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.zero_cell
public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Polynomial trivialization compatible with the universal section,
the zero section and the projection to the given base chart. -/
theorem coneSpecialization_polynomialBundle {X : StackInGroupoids.{0}} {hX : IsDeligneMumford X}
    {d : ℕ} {L : StackFiniteLocallyFreeModule X}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X hX d L)
    {U : Scheme.{0}} [IsAffine U] (t : StackInGroupoids.Hom (schemeStack U) X)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    {R σ : Type} [CommRing R] [Fintype σ] (k : R ≃+* Γ(U, ⊤)) :
    let z : X.toSchPseudofunctor.CoGrothendieck := ⟨U, (t.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩⟩
    let h := Spec.map (CommRingCat.ofHom k.symm.toRingHom) ≫ U.isoSpec.inv
    let π := Spec.map (CommRingCat.ofHom (MvPolynomial.C (σ := σ) (R := R)))
    let s := Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom (RingHom.id R) (fun _ : σ => 0)))
    let t' := (schemeStackMap h).vcomp t
    ∀ (b : Module.Basis σ Γ(U, ⊤) (L.carrier.val.obj (op z))),
      IsIso h ∧ ∃ v : StackInGroupoids.Hom (schemeStack (Spec (.of (MvPolynomial σ R)))) V.total,
        IsTwoCartesian v (schemeStackMap π) V.proj ((schemeStackMap h).vcomp t) ∧
        IsRepresentableWith (HoldsViaSome @Etale) v ∧
        IsTwoCartesian t' (schemeStackMap s) V.zero v ∧
        Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (t'.vcomp V.zero)
          ((schemeStackMap s).vcomp v)) ∧
        (∀ (x : X.toSchPseudofunctor.CoGrothendieck) (a : x ⟶ z) [IsAffine x.base],
          let O := (ringCatSheaf (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid)).obj.obj (op x)
          Function.Injective (fun u : σ → Γ(x.base, ⊤) => ∑ i, (show O from u i) •
            (show L.carrier.val.obj (op x) from L.carrier.val.map a.op (b i)))) ∧
        ∀ (S : Scheme.{0}) [IsAffine S] (y : S ⟶ Spec (.of (MvPolynomial σ R))),
          let w : V.total.toSchPseudofunctor.CoGrothendieck :=
            ⟨S, (v.app ⟨op S⟩).toFunctor.obj ⟨⟨y⟩⟩⟩
          let x := (Pseudofunctor.CoGrothendieck.map V.proj).obj w
          let O := (ringCatSheaf (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid)).obj.obj (op x)
          ∃ a : x ⟶ z, a.base = y ≫ π ≫ h ∧
            V.universal.1 (op w) =
              -(∑ i, (show O from y.appTop ((Scheme.ΓSpecIso _).inv (MvPolynomial.X i))) •
                (show L.carrier.val.obj (op x) from L.carrier.val.map a.op (b i))) := by
  intro z h π s t' b
  obtain ⟨hi, v, sq, he, inj, ev⟩ := coneSpecialization_polynomialAtlas V t ht k b
  have hv (i : σ) : s.appTop ((Scheme.ΓSpecIso _).inv (MvPolynomial.X i)) = 0 := by
    let l := MvPolynomial.eval₂Hom (RingHom.id R) (fun _ : σ => 0)
    have a := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom l)
    have w := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom a) (MvPolynomial.X i)
    refine w.symm.trans ?_
    change (Scheme.ΓSpecIso (.of R)).inv (l (MvPolynomial.X i)) = 0
    rw [show l (MvPolynomial.X i) = 0 from MvPolynomial.eval₂Hom_X' _ _ _, map_zero]
  obtain ⟨a, -, ha⟩ := ev _ s
  obtain ⟨cart, iso⟩ := coneSpecialization_polynomialZero V t' v sq (by
    refine ha.trans ?_
    simp only [hv, zero_smul, Finset.sum_const_zero, neg_zero])
  exact ⟨hi, v, sq, he, cart, iso, inj, ev⟩
end HodgeAtoms.Stack
