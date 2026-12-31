module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.bundle_basis
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.bundle_iso
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.bundle_atlas
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The affine polynomial chart of a bundle in a prescribed basis, with
its Cartesian square and the universal vector on affine test schemes. -/
theorem coneSpecialization_polynomialAtlas {X : StackInGroupoids.{0}} {hX : IsDeligneMumford X}
    {d : ℕ} {L : StackFiniteLocallyFreeModule X}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X hX d L)
    {U : Scheme.{0}} [IsAffine U] (t : StackInGroupoids.Hom (schemeStack U) X)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    {R σ : Type} [CommRing R] [Fintype σ] (k : R ≃+* Γ(U, ⊤)) :
    let z : X.toSchPseudofunctor.CoGrothendieck := ⟨U, (t.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩⟩
    let h := Spec.map (CommRingCat.ofHom k.symm.toRingHom) ≫ U.isoSpec.inv
    let π := Spec.map (CommRingCat.ofHom (MvPolynomial.C (σ := σ) (R := R)))
    ∀ (b : Module.Basis σ Γ(U, ⊤) (L.carrier.val.obj (op z))),
      IsIso h ∧ ∃ v : StackInGroupoids.Hom (schemeStack (Spec (.of (MvPolynomial σ R)))) V.total,
        IsTwoCartesian v (schemeStackMap π) V.proj ((schemeStackMap h).vcomp t) ∧
        IsRepresentableWith (HoldsViaSome @Etale) v ∧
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
  intro z h π b
  let Y := (MorphismProperty.Over.forget _ _ z.base).obj
    ((totalSpaceScheme z.base).obj (L.pullback z))
  let _ : IsAffine z.base := inferInstanceAs (IsAffine U)
  let _ : IsAffineHom Y.hom := ((totalSpaceScheme z.base).obj (L.pullback z)).prop
  let _ : IsAffine Y.left := isAffine_of_isAffineHom Y.hom
  let := (Y.hom.appTop.hom.comp k.toRingHom).toAlgebra
  obtain ⟨e, he⟩ := coneSpecialization_bundleBasis L z k b
  let l := Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ Y.left.isoSpec.inv
  obtain ⟨hi,li,sq,el⟩ := coneSpecialization_bundleIso Y.hom k e
  obtain ⟨v, hv, het, ev⟩ := regularSpecialization_bundleAtlas V t ht
  refine ⟨hi, (schemeStackMap l).vcomp v,
    isTwoCartesian_paste_left hv (schemePullbackIsTwoCartesian sq) rfl rfl,
    compositionRepresentableEtale _ _ (schemeStackMap_representableEtale l) het,
    fun x a _ => (he a).1, ?_⟩
  intro S hS y w x O
  obtain ⟨a, φ, hφ, hw⟩ := ev S (y ≫ l)
  let _ : IsAffine x.base := hS
  refine ⟨a, ?_, ?_⟩
  · change a.base = y ≫ π ≫ h
    refine (Over.w φ).symm.trans ?_
    rw [hφ, Category.assoc, sq.w]
  · refine hw.trans ((he (x := x) a).2 φ |>.trans ?_)
    apply congrArg Neg.neg
    apply Finset.sum_congr rfl
    intro i _
    dsimp only
    rw [hφ, el]
    rfl
end HodgeAtoms.Stack
