module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Basic
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import StacksFrontier.AlgebraicGeometry.NodalContraction.Basic

public section

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A morphism from a prestable curve over an algebraically closed field to an affine scheme is
constant on points. -/
theorem prestable_apply_eq_of_isAffine {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {X Y : Scheme.{u}}
    (f : X ⟶ Spec (.of Ω)) [PrestableFamily f] [IsAffine Y] (g : X ⟶ Y) (x y : X) :
    g x = g y := by
  have hred : GeometricallyReduced f :=
    (PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := f)).geometricallyReduced
  have : IsReduced X := GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian f
  have : ConnectedSpace X := GeometricallyConnected.connectedSpace_of_subsingleton (f := f)
  let : X.Over (Spec (.of Ω)) := ⟨f⟩
  have : UniversallyClosed (X ↘ Spec (.of Ω)) := inferInstanceAs (UniversallyClosed f)
  have hfield : IsField Γ(X, ⊤) := X.isField_globalSections_of_isReduced_of_connectedSpace Ω
  have h := Stacks.AlgebraicGeometry.const_of_isField_sections hfield
    (g ≫ Y.isoSpec.hom) x y
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h
  exact Y.isoSpec.hom.homeomorph.injective h

/-- **Rigidity over a local base.** If a prestable map over the spectrum of a local ring is
constant on a geometric fibre over the closed point, it is constant on every geometric fibre. -/
theorem subsingleton_range_pullback_of_closedPoint {A : Type u} [CommRing A] [IsLocalRing A]
    {V : Scheme.{u}} {q : V ⟶ Spec (.of A)} {n : ℕ} (F : PrestableMap q n)
    {Ω₀ : Type u} [Field Ω₀] (s₀ : Spec (.of Ω₀) ⟶ Spec (.of A))
    (hs₀ : s₀ (IsLocalRing.closedPoint Ω₀) = IsLocalRing.closedPoint A)
    (h₀ : (Set.range (F.pullback s₀).map).Subsingleton) {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (s : Spec (.of Ω) ⟶ Spec (.of A)) : (Set.range (F.pullback s).map).Subsingleton := by
  let f := F.curve.toBase
  -- the map is constant on the closed fibre
  have hlift : ∀ x : F.curve.total, f x = IsLocalRing.closedPoint A →
      ∃ v ∈ Set.range (F.pullback s₀).map, pullback.fst q s₀ v = F.map x := fun x hx => by
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := s₀) x
      (IsLocalRing.closedPoint Ω₀) (hx.trans hs₀.symm)
    refine ⟨(F.pullback s₀).map z, ⟨z, rfl⟩, ?_⟩
    have h1 : pullback.fst q s₀ ((F.pullback s₀).map z) = F.map (pullback.fst f s₀ z) :=
      (Scheme.Hom.comp_apply _ _ _).symm.trans
        (congr($(F.pullback_map_fst s₀) z).trans (Scheme.Hom.comp_apply _ _ _))
    exact h1.trans (congrArg F.map hz)
  have hconst : ∀ x y : F.curve.total, f x = IsLocalRing.closedPoint A →
      f y = IsLocalRing.closedPoint A → F.map x = F.map y := fun x y hx hy => by
    obtain ⟨v, hv, hvx⟩ := hlift x hx
    obtain ⟨v', hv', hvy⟩ := hlift y hy
    rw [← hvx, ← hvy, h₀ hv hv']
  -- an open subset of the source containing the closed fibre is everything
  have hopen : ∀ U : F.curve.total.Opens, (∀ x, f x = IsLocalRing.closedPoint A → x ∈ U) →
      ∀ x, x ∈ U := fun U hU x => by
    by_contra hx
    have hc : IsClosed (f '' (U : Set F.curve.total)ᶜ) := f.isClosedMap _ U.isOpen.isClosed_compl
    obtain ⟨y, hy, hy'⟩ :=
      (IsLocalRing.specializes_closedPoint (f x)).mem_closed hc ⟨x, hx, rfl⟩
    exact hy (hU y hy')
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  -- a point of the closed fibre
  obtain ⟨x₀, hx₀⟩ : ∃ x : F.curve.total, f x = IsLocalRing.closedPoint A := by
    by_contra hne
    push Not at hne
    exact absurd (hopen ⊥ (fun x hx => absurd hx (hne x)) (pullback.fst f s a)) (fun h => h)
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset
    (x := F.map x₀) (U := ⊤) trivial
  have hall : ∀ x, x ∈ F.map ⁻¹ᵁ U := hopen _ fun x hx => by
    change F.map x ∈ U
    rwa [hconst x x₀ hx hx₀]
  have hUa : IsAffine U.toScheme := hU
  let u : F.curve.total ⟶ U.toScheme := IsOpenImmersion.lift U.ι F.map (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    exact hall z)
  have hu : u ≫ U.ι = F.map := IsOpenImmersion.lift_fac _ _ _
  -- the fibre maps to an affine scheme
  let g : pullback f s ⟶ pullback (U.ι ≫ q) s :=
    pullback.lift (pullback.fst f s ≫ u) (pullback.snd f s) (by
      rw [Category.assoc, reassoc_of% hu, F.w]
      exact pullback.condition)
  let c : pullback (U.ι ≫ q) s ⟶ pullback q s :=
    pullback.map _ _ _ _ U.ι (𝟙 _) (𝟙 _) (by simp) (by simp)
  have hgc : g ≫ c = (F.pullback s).map := by
    refine pullback.hom_ext ?_ ?_
    · refine Eq.trans ?_ (F.pullback_map_fst s).symm
      simp only [g, c, Category.assoc, pullback.map, pullback.lift_fst, pullback.lift_fst_assoc,
        hu]
      rfl
    · refine Eq.trans ?_ (F.pullback s).w.symm
      simp only [g, c, Category.assoc, pullback.map, pullback.lift_snd, Category.comp_id]
      rfl
  have hpre : PrestableFamily (pullback.snd f s) := (F.pullback s).curve.prestableFamily
  have h1 := congrArg c (prestable_apply_eq_of_isAffine (pullback.snd f s) g a b)
  exact (congr($hgc a).symm.trans (Scheme.Hom.comp_apply _ _ _)).trans
    (h1.trans ((Scheme.Hom.comp_apply _ _ _).symm.trans congr($hgc b)))

end HodgeAtoms.Stack
