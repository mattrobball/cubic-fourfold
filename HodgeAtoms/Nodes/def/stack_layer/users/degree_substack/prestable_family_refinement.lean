module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import HodgeAtoms.Nodes.def.stack_layer.marked_map_groupoids
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Section
import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.at_worst_nodal_spec_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.eventual_nodal_geometrically_connected
import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.exists_fg_subalgebra_spec_range_subset_open
import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.sections_smooth_disjoint_open_range_iff

/-! # Prestable descent of a coarse finite-presentation model -/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite Limits

namespace HodgeAtoms.Stack

universe u

/-- Refinement of a coarse descent diagram to a prestable family: for the specified proper,
flat, locally finitely presented diagram `C₀ ⟶ Spec A₀` whose base change to `Spec A` is
isomorphic to the prestable source curve of `ξ`, some `A₁ ≥ A₀` makes the base change a
prestable family with the base-changed sections pairwise disjoint and in the smooth locus. -/
@[blueprint "def.stack_layer.users.degree_substack.prestable_family_refinement"]
theorem prestable_family_refinement
    (R : Type u) [CommRing R]
    (Y : Scheme.{u}) (sY : Y ⟶ Spec (.of R))
    [AlgebraicGeometry.IsIntegral Y] [ConnectedSpace Y] [Smooth sY] [IsGrothendieckProjective sY]
    (n : ℕ) (A : Type u) [CommRing A] [Algebra R A]
    (ξ : MarkedMapObject sY (Spec.map (CommRingCat.ofHom (algebraMap R A))) n)
    (A₀ : Subalgebra R A) (hA₀ : A₀.FG)
    (C₀ : Scheme.{u})
    (π₀ : C₀ ⟶ Spec (.of A₀))
    (hproper : IsProper π₀) (hflat : Flat π₀)
    (hlfp : LocallyOfFinitePresentation π₀)
    (hqc : QuasiCompact π₀) (hqs : QuasiSeparated π₀)
    (x₀ : Fin n → (Spec (.of A₀) ⟶ C₀))
    (hsection : ∀ i, x₀ i ≫ π₀ = 𝟙 _)
    (f₀ : C₀ ⟶ Y)
    (hmapR : f₀ ≫ sY = π₀ ≫ Spec.map (CommRingCat.ofHom (algebraMap R A₀)))
    (φ₀ : Spec (.of A) ⟶ Spec (.of A₀))
    (hφcanonical : φ₀ = Spec.map (CommRingCat.ofHom A₀.val.toRingHom))
    (hφR : φ₀ ≫ Spec.map (CommRingCat.ofHom (algebraMap R A₀)) =
      Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (e : pullback π₀ φ₀ ≅ ξ.of.obj.curve.total)
    (hebase : e.hom ≫ ξ.of.obj.curve.toBase = pullback.snd π₀ φ₀)
    (xU : Fin n → (Spec (.of A) ⟶ pullback π₀ φ₀))
    (hxUfst : ∀ i, xU i ≫ pullback.fst π₀ φ₀ = φ₀ ≫ x₀ i)
    (hxUsnd : ∀ i, xU i ≫ pullback.snd π₀ φ₀ = 𝟙 _)
    (hex : ∀ i, xU i ≫ e.hom = ξ.of.obj.curve.marking i)
    (hef : e.hom ≫ (ξ.of.obj.map ≫ pullback.fst _ _) = pullback.fst π₀ φ₀ ≫ f₀) :
    ∃ A₁ : Subalgebra R A,
      ∃ hA₁ : A₁.FG,
        ∃ hA₀₁ : A₀ ≤ A₁,
          let φ₀₁ : Spec (.of A₁) ⟶ Spec (.of A₀) :=
            Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA₀₁))
          ∃ x₁ : Fin n → (Spec (.of A₁) ⟶ pullback π₀ φ₀₁),
            (∀ i, x₁ i ≫ pullback.fst π₀ φ₀₁ = φ₀₁ ≫ x₀ i) ∧
            (∀ i, x₁ i ≫ pullback.snd π₀ φ₀₁ = 𝟙 _) ∧
            TauCeti.AlgebraicGeometry.PrestableFamily (pullback.snd π₀ φ₀₁) ∧
            (Pairwise fun i j ↦ Disjoint (Set.range (x₁ i)) (Set.range (x₁ j))) ∧
            (∀ i, Set.range (x₁ i) ⊆ (pullback.snd π₀ φ₀₁).smoothLocus) := by
  haveI : MorphismProperty.RespectsIso @GeometricallyConnected :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  haveI : MorphismProperty.RespectsIso
      @TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  haveI : IsProper π₀ := hproper
  haveI : Flat π₀ := hflat
  haveI : LocallyOfFinitePresentation π₀ := hlfp
  haveI : QuasiCompact π₀ := hqc
  haveI : QuasiSeparated π₀ := hqs
  subst hφcanonical
  -- The smooth locus is stable under composition with an isomorphism on the source.
  have iso_smooth : ∀ {X Y Z : Scheme.{u}} (ee : X ≅ Y) (g : Y ⟶ Z)
      [LocallyOfFinitePresentation g] (x : X),
      x ∈ (ee.hom ≫ g).smoothLocus ↔ ee.hom x ∈ g.smoothLocus := by
    intro X Y Z ee g _ x
    haveI : IsOpenImmersion ee.hom := inferInstance
    rw [← Scheme.Hom.preimage_smoothLocus_eq ee.hom g, Scheme.Hom.mem_preimage]
  -- Over `Spec A`, the descended diagram base-changes to the prestable source curve of `ξ`;
  -- the prestable and marking conditions hold for it.
  have hgcA : GeometricallyConnected (pullback.snd π₀
      (Spec.map (CommRingCat.ofHom A₀.val.toRingHom))) := by
    rw [← hebase]
    exact (MorphismProperty.cancel_left_of_respectsIso
      (P := @GeometricallyConnected) e.hom _).mpr inferInstance
  have hnodA : TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne
      (pullback.snd π₀ (Spec.map (CommRingCat.ofHom A₀.val.toRingHom))) := by
    rw [← hebase]
    exact (MorphismProperty.cancel_left_of_respectsIso
      (P := @TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne) e.hom _).mpr
      (inferInstance : TauCeti.AlgebraicGeometry.PrestableFamily
        ξ.of.obj.curve.toBase).atWorstNodalOfRelativeDimensionOne
  have hnodalA : Stacks.AlgebraicGeometry.IsAtWorstNodalOfRelativeDimensionOne
      (pullback.snd π₀ (Spec.map (CommRingCat.ofHom A₀.val.toRingHom))) :=
    (atWorstNodal_spec_iff _).mp hnodA
  have hdisA : Pairwise fun i j ↦ Disjoint (Set.range (xU i)) (Set.range (xU j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro p hp hq
    obtain ⟨s, hs⟩ := hp
    obtain ⟨s', hs'⟩ := hq
    have hi : e.hom (xU i s) = ξ.of.obj.curve.marking i s := by
      have h := congrFun (congrArg (⇑) (hex i)) s
      simpa only [Scheme.Hom.comp_apply] using h
    have hj : e.hom (xU j s') = ξ.of.obj.curve.marking j s' := by
      have h := congrFun (congrArg (⇑) (hex j)) s'
      simpa only [Scheme.Hom.comp_apply] using h
    have heq : ξ.of.obj.curve.marking i s = ξ.of.obj.curve.marking j s' := by
      rw [← hi, ← hj, hs, hs']
    exact Set.disjoint_left.mp (ξ.of.obj.curve.pairwise_disjoint_range hij)
      ⟨s, rfl⟩ ⟨s', heq.symm⟩
  have hsmA : ∀ i, Set.range (xU i) ⊆ (pullback.snd π₀
      (Spec.map (CommRingCat.ofHom A₀.val.toRingHom))).smoothLocus := by
    intro i p hp
    obtain ⟨s, hs⟩ := hp
    have hi : e.hom (xU i s) = ξ.of.obj.curve.marking i s := by
      have h := congrFun (congrArg (⇑) (hex i)) s
      simpa only [Scheme.Hom.comp_apply] using h
    have hp' : e.hom (xU i s) ∈ ξ.of.obj.curve.toBase.smoothLocus := by
      rw [hi]
      exact ξ.of.obj.curve.range_marking_subset_smoothLocus i ⟨s, rfl⟩
    have htmp := (iso_smooth e ξ.of.obj.curve.toBase (xU i s)).mpr hp'
    simp only [hebase] at htmp
    rw [← hs]
    exact htmp
  -- Nodality and geometric connectedness hold over every large enough FG subalgebra.
  obtain ⟨As, hAs, hA₀As, hevent⟩ :=
    eventual_nodal_geometrically_connected R A A₀ hA₀ C₀ π₀ hlfp hqc hqs hgcA hnodalA
  -- The open of `Spec A₀` where the sections `x₀` stay smooth and disjoint.
  obtain ⟨U, hU⟩ := sections_smooth_disjoint_open_range_iff π₀ n x₀ hsection
  have hlim : Set.range (Spec.map (CommRingCat.ofHom A₀.val.toRingHom)) ⊆ U :=
    (hU (Spec.map (CommRingCat.ofHom A₀.val.toRingHom)) xU hxUfst hxUsnd).mpr
      ⟨hdisA, hsmA⟩
  -- Enlarge `As` so that its spectrum lands in the preimage of `U`.
  let U' : (Spec (.of As)).Opens :=
    (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA₀As).toRingHom)) ⁻¹ᵁ U
  have hcompAs : (Spec.map (CommRingCat.ofHom As.val.toRingHom)) ≫
        (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA₀As).toRingHom)) =
      Spec.map (CommRingCat.ofHom A₀.val.toRingHom) := by
    rw [← Spec.map_comp]
    congr 1
  have hU' : Set.range (Spec.map (CommRingCat.ofHom As.val.toRingHom)) ⊆ U' := by
    intro y hy
    obtain ⟨s, rfl⟩ := hy
    show (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA₀As).toRingHom))
        ((Spec.map (CommRingCat.ofHom As.val.toRingHom)) s) ∈ U
    have hpt := congrArg (fun f : (Spec (.of A) ⟶ Spec (.of A₀)) ↦ f s) hcompAs
    simp only [Scheme.Hom.comp_apply] at hpt
    rw [hpt]
    exact hlim ⟨s, rfl⟩
  obtain ⟨A₁, hA₁, hAsA₁, hsubU'⟩ :=
    exists_fg_subalgebra_spec_range_subset_open R A As hAs U' hU'
  have hA₀₁ : A₀ ≤ A₁ := hA₀As.trans hAsA₁
  let φ₀₁ : Spec (.of A₁) ⟶ Spec (.of A₀) :=
    Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA₀₁).toRingHom)
  -- The base-changed family over `Spec A₁` is prestable.
  obtain ⟨hconnB, hnodalB⟩ := hevent A₁ hA₁ hAsA₁
  have hnodB : TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne
      (pullback.snd π₀ φ₀₁) :=
    (atWorstNodal_spec_iff _).mpr hnodalB
  have hpre : TauCeti.AlgebraicGeometry.PrestableFamily (pullback.snd π₀ φ₀₁) :=
    { toIsProper := inferInstance
      toGeometricallyConnected := hconnB
      atWorstNodalOfRelativeDimensionOne := hnodB }
  -- The pulled-back sections over `Spec A₁`.
  let x₁ : Fin n → (Spec (.of A₁) ⟶ pullback π₀ φ₀₁) := fun i ↦
    pullbackSection π₀ φ₀₁ (φ₀₁ ≫ x₀ i) (by
      rw [Category.assoc, hsection i, Category.comp_id])
  have hx₁fst : ∀ i, x₁ i ≫ pullback.fst π₀ φ₀₁ = φ₀₁ ≫ x₀ i :=
    fun i ↦ pullbackSection_fst _ _ _ _
  have hx₁snd : ∀ i, x₁ i ≫ pullback.snd π₀ φ₀₁ = 𝟙 _ :=
    fun i ↦ pullbackSection_snd _ _ _ _
  have hcomp₁ : φ₀₁ =
      (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hAsA₁).toRingHom)) ≫
        (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA₀As).toRingHom)) := by
    rw [← Spec.map_comp]
    rfl
  have hrangeU : Set.range φ₀₁ ⊆ U := by
    intro y hy
    obtain ⟨s, rfl⟩ := hy
    have hpt : φ₀₁ s =
        (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA₀As).toRingHom))
          ((Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hAsA₁).toRingHom)) s) := by
      have h := congrArg (fun f : (Spec (.of A₁) ⟶ Spec (.of A₀)) ↦ f s) hcomp₁
      simpa only [Scheme.Hom.comp_apply] using h
    rw [hpt]
    exact hsubU' ⟨s, rfl⟩
  obtain ⟨hdis1, hsm1⟩ := (hU φ₀₁ x₁ hx₁fst hx₁snd).mp hrangeU
  exact ⟨A₁, hA₁, hA₀₁, x₁, hx₁fst, hx₁snd, hpre, hdis1, hsm1⟩

end HodgeAtoms.Stack
