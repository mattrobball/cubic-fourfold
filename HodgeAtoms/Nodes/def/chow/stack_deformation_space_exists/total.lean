module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.deformation_space
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.centre_comap
import HodgeAtoms.Nodes.«def».chow.deformation_space.local_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_action_exists.action_of_unique_isos
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_representable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.codimension_one_open.atlas_base_change

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- If the composites of `p` with `r` and of `f` with `t` are isomorphic and `p` takes `s` and `s'` to
isomorphic objects, then `t` takes `s ≫ f` and `s' ≫ f` to isomorphic objects. -/
theorem nonempty_iso_of_comp_iso {P T : Scheme.{u}} {L Z : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom (schemeStack P) L) (r : StackInGroupoids.Hom L Z) (f : P ⟶ T)
    (t : StackInGroupoids.Hom (schemeStack T) Z)
    (δ : @Iso ((schemeStack P).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (p.vcomp r) ((schemeStackMap f).vcomp t))
    {V : Scheme.{u}} {s s' : V ⟶ P}
    (h : Nonempty ((p.app ⟨op V⟩).toFunctor.obj ⟨⟨s⟩⟩ ≅ (p.app ⟨op V⟩).toFunctor.obj ⟨⟨s'⟩⟩)) :
    Nonempty ((t.app ⟨op V⟩).toFunctor.obj ⟨⟨s ≫ f⟩⟩ ≅
      (t.app ⟨op V⟩).toFunctor.obj ⟨⟨s' ≫ f⟩⟩) := by
  obtain ⟨e⟩ := h
  let n := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp δ ⟨op V⟩)
  exact ⟨(n.app ⟨⟨s⟩⟩).symm ≪≫ (r.app ⟨op V⟩).toFunctor.mapIso e ≪≫ n.app ⟨⟨s'⟩⟩⟩

/-- If the composite of `p` with a map to the stack of a scheme is given by `f`, and `p` takes `s` and
`s'` to isomorphic objects, then `s ≫ f = s' ≫ f`. -/
theorem comp_eq_of_nonempty_iso {P A : Scheme.{u}} {L : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom (schemeStack P) L) (r : StackInGroupoids.Hom L (schemeStack A))
    (f : P ⟶ A) (hf : p.vcomp r = schemeStackMap f) {V : Scheme.{u}} {s s' : V ⟶ P}
    (h : Nonempty ((p.app ⟨op V⟩).toFunctor.obj ⟨⟨s⟩⟩ ≅ (p.app ⟨op V⟩).toFunctor.obj ⟨⟨s'⟩⟩)) :
    s ≫ f = s' ≫ f := by
  obtain ⟨e⟩ := h
  have k : ((p.vcomp r).app ⟨op V⟩).toFunctor.obj ⟨⟨s⟩⟩ ⟶
      ((p.vcomp r).app ⟨op V⟩).toFunctor.obj ⟨⟨s'⟩⟩ := (r.app ⟨op V⟩).toFunctor.map e.hom
  rw [hf] at k
  exact Pseudofunctor.ofPresheaf.eq_of_hom k

/-- Let `t : h_T ⟶ Z` be a chart with ideal `I` of the centre, and `τ` an étale morphism from the affine
line over `T` to a stack `L` over `Z` and over the affine line of `B`. The deformation space of `I`
descends along `τ` to a stack over `L`. -/
theorem exists_deformation_total {W Z L : StackInGroupoids.{u}} {w : StackInGroupoids.Hom W Z}
    {B U T : Scheme.{u}} {i : U ⟶ T} [AlgebraicGeometry.IsClosedImmersion i]
    {j : StackInGroupoids.Hom (schemeStack U) W} {t : StackInGroupoids.Hom (schemeStack T) Z}
    (h : IsTwoCartesian j (schemeStackMap i) w t) (b : T ⟶ B)
    (p₁ : StackInGroupoids.Hom L Z) (p₂ : StackInGroupoids.Hom L (schemeStack 𝔸(PUnit.{u + 1}; B)))
    (τ : StackInGroupoids.Hom (schemeStack 𝔸(PUnit.{u + 1}; T)) L)
    (hτ : IsRepresentableWith (HoldsViaSome @Etale) τ)
    (δ : @Iso ((schemeStack 𝔸(PUnit.{u + 1}; T)).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (τ.vcomp p₁)
      ((schemeStackMap (𝔸(PUnit.{u + 1}; T) ↘ T)).vcomp t))
    (h₂ : τ.vcomp p₂ = schemeStackMap (AffineSpace.map PUnit.{u + 1} b)) :
    ∃ (D : StackInGroupoids.{u}) (ν : StackInGroupoids.Hom D L)
      (a : StackInGroupoids.Hom
        (schemeStack (Scheme.IdealSheafData.deformationSpace i.ker).left) D),
      IsTwoCartesian a (schemeStackMap (Scheme.IdealSheafData.deformationSpace i.ker).hom) ν τ := by
  have hI : ∀ {V : Scheme.{u}} {s s' : V ⟶ 𝔸(PUnit.{u + 1}; T)},
      Nonempty ((τ.app ⟨op V⟩).toFunctor.obj ⟨⟨s⟩⟩ ≅ (τ.app ⟨op V⟩).toFunctor.obj ⟨⟨s'⟩⟩) →
      i.ker.comap (s ≫ (𝔸(PUnit.{u + 1}; T) ↘ T)) =
        i.ker.comap (s' ≫ (𝔸(PUnit.{u + 1}; T) ↘ T)) :=
    fun e => centre_comap_eq_of_iso h (nonempty_iso_of_comp_iso τ p₁ _ t δ e)
  have hc : ∀ {V : Scheme.{u}} {s s' : V ⟶ 𝔸(PUnit.{u + 1}; T)},
      Nonempty ((τ.app ⟨op V⟩).toFunctor.obj ⟨⟨s⟩⟩ ≅ (τ.app ⟨op V⟩).toFunctor.obj ⟨⟨s'⟩⟩) →
      ∀ k, s.appTop (AffineSpace.coord T k) = s'.appTop (AffineSpace.coord T k) := by
    intro V s s' e k
    have e' := comp_eq_of_nonempty_iso τ p₂ _ h₂ e
    have e'' := congrArg (fun m : V ⟶ 𝔸(PUnit.{u + 1}; B) => m.appTop (AffineSpace.coord B k)) e'
    simpa only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      AffineSpace.map_appTop_coord] using e''
  let D := Scheme.IdealSheafData.deformationSpace i.ker
  have hD : ∀ {V : Scheme.{u}} (s : V ⟶ 𝔸(PUnit.{u + 1}; T)),
      pullback.fst D.hom s ≫ D.hom ≫ AffineSpace.map PUnit.{u + 1} b =
        pullback.snd D.hom s ≫ s ≫ AffineSpace.map PUnit.{u + 1} b := by
    intro V s
    rw [← Category.assoc, pullback.condition, Category.assoc]
  obtain ⟨A, -⟩ := exists_atlasAction_of_unique_paramIso L τ hτ D.hom
    (D.hom ≫ AffineSpace.map PUnit.{u + 1} b)
    (fun V s s' hs hs' e => by
      have := hs
      have := hs'
      obtain ⟨k, hk⟩ := Scheme.IdealSheafData.exists_deformationSpace_pullback_iso i.ker i.ker s s'
        (hI e) (hc e)
      refine ⟨k, hk, ?_⟩
      rw [hD, hD, ← Category.assoc, hk, comp_eq_of_nonempty_iso τ p₂ _ h₂ e])
    (fun V s s' hs hs' k k' hk hk' => by
      have := hs
      have e' : (pullback.snd D.hom s ≫ s) ≫ AffineSpace.map PUnit.{u + 1} b =
          (pullback.snd D.hom s ≫ s') ≫ AffineSpace.map PUnit.{u + 1} b := by
        have e := hk.2
        rw [hD, hD, ← Category.assoc, hk.1] at e
        simpa only [Category.assoc] using e.symm
      apply Iso.ext
      refine Scheme.IdealSheafData.deformationSpace_pullback_hom_ext i.ker i.ker s s' (fun l => ?_)
        k.hom k'.hom hk.1 hk'.1
      have e'' := congrArg (fun m : pullback D.hom s ⟶ 𝔸(PUnit.{u + 1}; B) =>
        m.appTop (AffineSpace.coord B l)) e'
      rw [Scheme.Hom.comp_appTop _ (AffineSpace.map PUnit.{u + 1} b),
        Scheme.Hom.comp_appTop _ (AffineSpace.map PUnit.{u + 1} b), CommRingCat.comp_apply,
        CommRingCat.comp_apply, AffineSpace.map_appTop_coord] at e''
      exact e'')
  obtain ⟨S, ν, R, ⟨e⟩⟩ := exists_stack_of_atlasAction L τ D.hom A
  let e₀ : yoneda.obj D.left ≅ R.space := (Over.forget _).mapIso e
  have he₀ : yoneda.preimage (e₀.hom ≫ R.toBase) = D.hom := by
    have : e₀.hom ≫ R.toBase = yoneda.map D.hom := Over.w e.hom
    rw [this, yoneda.preimage_map]
  have hc := spaceRep_isTwoCartesian ν τ R e₀
  simp only [he₀] at hc
  exact ⟨S, ν, _, hc⟩

end HodgeAtoms.Stack
