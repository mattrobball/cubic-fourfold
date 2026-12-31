module

public import HodgeAtoms.Nodes.Concepts.torus_fixed_matrix.loop_sections
public import HodgeAtoms.Nodes.Concepts.torus_fixed_matrix.has_loop_matrices
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.fixed_labels_action.api

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Obj

universe u

namespace HodgeAtoms
variable {S : Scheme.{u}} {T : Grp (Over S)} {X : FppfSliceStack S}
  {A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val}

/-- The base of an included object is the test scheme. -/
theorem actionFiberInclusion_left (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (W : Over S) (x : X.val.obj ⟨op W⟩) :
    ((actionFiberInclusion A W).obj x).base.base.unop.left = W.left :=
  congrArg (fun q => q.base.unop.left) (actionFiberInclusion_obj_base A W x)

/-- The restriction arrow of an object lies over the map of test schemes. -/
theorem exists_restrictArrow_left (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    {W W' : Over S} (q : W' ⟶ W) (x : X.val.obj ⟨op W⟩) :
    ∃ r : (actionFiberInclusion A W).obj x ⟶
        (actionFiberInclusion A W').obj ((X.val.map q.op.toLoc).toFunctor.obj x),
      r.base.base.unop.left = eqToHom (actionFiberInclusion_left A W' _) ≫ q.left ≫
        eqToHom (actionFiberInclusion_left A W x).symm := by
  obtain ⟨r, hr⟩ := actionFiberInclusion_exists_restrict A q x
  refine ⟨r, ?_⟩
  have aux {a c c' a' : Grothendieck ((yonedaGrp.obj T) ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)}
      (h₁ : a = c) (h₂ : c' = a') (g : c ⟶ c') (e₁ : a'.base.unop.left = c'.base.unop.left)
      (e₂ : c.base.unop.left = a.base.unop.left) :
      (eqToHom h₁ ≫ g ≫ eqToHom h₂).base.unop.left =
        eqToHom e₁ ≫ g.base.unop.left ≫ eqToHom e₂ := by
    subst h₁ h₂
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id, eqToHom_refl,
      eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [hr]
  exact aux _ _ _ _ _

/-- Functorial sections with local frames give, near every point of an affine base, faithful
matrix representations of the loops of every object. -/
theorem LoopSections.exists_hasLoopMatrices (L : LoopSections A) (A₀ : Type u) [CommRing A₀]
    (b : Spec (CommRingCat.of A₀) ⟶ S) (x : X.val.obj ⟨op (Over.mk b)⟩)
    (y : Spec (CommRingCat.of A₀)) :
    ∃ (A₁ : Type u) (_ : CommRing A₁) (h : A₀ →+* A₁),
      IsOpenImmersion (Spec.map (CommRingCat.ofHom h)) ∧
      y ∈ Set.range (Spec.map (CommRingCat.ofHom h)) ∧
      HasLoopMatrices X A (Spec.map (CommRingCat.ofHom h) ≫ b)
        ((X.val.map (Over.homMk (Spec.map (CommRingCat.ofHom h)) :
          Over.mk (Spec.map (CommRingCat.ofHom h) ≫ b) ⟶ Over.mk b).op.toLoc).toFunctor.obj x) := by
  let P := (actionFiberInclusion A (Over.mk b)).obj x
  let w : Spec (CommRingCat.of A₀) ⟶ P.base.base.unop.left :=
    eqToHom (actionFiberInclusion_left A (Over.mk b) x).symm
  obtain ⟨U, n, hy, hU⟩ := L.frame_local P (w y)
  obtain ⟨_, ⟨r, rfl⟩, hyr, hr⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    (show y ∈ ((w ⁻¹ᵁ U : (Spec (CommRingCat.of A₀)).Opens) : Set _) from hy) (w ⁻¹ᵁ U).isOpen
  let A₁ := Localization.Away r
  let h : A₀ →+* A₁ := algebraMap A₀ A₁
  have hrange : Set.range (Spec.map (CommRingCat.ofHom h)) =
      ((PrimeSpectrum.basicOpen r : TopologicalSpace.Opens (PrimeSpectrum A₀)) :
        Set (PrimeSpectrum A₀)) :=
    PrimeSpectrum.localization_away_comap_range A₁ r
  refine ⟨A₁, inferInstance, h, IsOpenImmersion.of_isLocalization r, hrange ▸ hyr, ?_⟩
  refine hasLoopMatrices_iff.mpr fun A₂ _ h' Z hobj hZ => ?_
  suffices hframe : ∃ e : Fin n → L.E (Z.obj (op (Over.mk (𝟙 (Spec (CommRingCat.of A₂)))))),
      L.IsFrame _ e by
    obtain ⟨e, he⟩ := hframe
    exact ⟨n, L.nonempty_loopMatrices _ Z hZ e he⟩
  rw [hobj]
  obtain ⟨r₁, h₁⟩ := exists_restrictArrow_left A (Over.homMk (Spec.map (CommRingCat.ofHom h)) :
    Over.mk (Spec.map (CommRingCat.ofHom h) ≫ b) ⟶ Over.mk b) x
  obtain ⟨r₂, h₂⟩ := exists_restrictArrow_left A (Over.homMk (Spec.map (CommRingCat.ofHom h')) :
    Over.mk (Spec.map (CommRingCat.ofHom h') ≫ Spec.map (CommRingCat.ofHom h) ≫ b) ⟶ Over.mk _) _
  obtain ⟨r₃, h₃⟩ := exists_restrictArrow_left A
    (Over.homMk (Over.mk (𝟙 (Spec (CommRingCat.of A₂)))).hom rfl :
      (Over.map (Spec.map (CommRingCat.ofHom h') ≫ Spec.map (CommRingCat.ofHom h) ≫ b)).obj
        (Over.mk (𝟙 _)) ⟶ Over.mk _) _
  refine hU _ (r₁ ≫ r₂ ≫ r₃) ?_
  have hm : (r₁ ≫ r₂ ≫ r₃).base.base.unop.left =
      (r₃.base.base.unop.left ≫ r₂.base.base.unop.left) ≫ r₁.base.base.unop.left := rfl
  have hsub : Set.range (r₁ ≫ r₂ ≫ r₃).base.base.unop.left ⊆ Set.range U.ι := by
    rw [hm, h₁, Scheme.Opens.range_ι]
    have range_comp {X₁ X₂ X₃ X₄ X₅ : Scheme.{u}} (p : X₁ ⟶ X₂) (e : X₂ ⟶ X₃) (q : X₃ ⟶ X₄)
        (v : X₄ ⟶ X₅) (V : Set X₅) (hV : ∀ z ∈ Set.range q, v z ∈ V) :
        Set.range (p ≫ e ≫ q ≫ v) ⊆ V := by
      rintro _ ⟨z, rfl⟩
      simp only [Scheme.Hom.comp_apply]
      exact hV _ ⟨_, rfl⟩
    exact range_comp _ _ (Spec.map (CommRingCat.ofHom h)) w _ fun z hz =>
      hr ((Set.ext_iff.mp hrange z).mp hz)
  exact ⟨IsOpenImmersion.lift U.ι _ hsub, IsOpenImmersion.lift_fac _ _ _⟩

end HodgeAtoms
