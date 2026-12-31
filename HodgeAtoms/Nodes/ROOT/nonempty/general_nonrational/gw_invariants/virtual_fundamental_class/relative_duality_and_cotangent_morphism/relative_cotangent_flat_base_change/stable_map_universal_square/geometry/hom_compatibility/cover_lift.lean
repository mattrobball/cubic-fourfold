module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.Comma.Over.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.diagonal_and_marked_atlas.stable_marking_configuration_fibres.presheaf_open_immersion_of_etale_atlas
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Sites.Sheaf

public section

open CategoryTheory AlgebraicGeometry Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Let `k : G ⟶ F` be a monomorphism of algebraic spaces. A point of `F` over `Z` comes from `G` as
soon as its restrictions to an fppf covering sieve do. -/
theorem exists_lift_of_sieve {F G : SchemePresheaf.{u}} (hF : IsAlgebraicSpace F)
    (hG : IsAlgebraicSpace G) (k : G ⟶ F) [Mono k] {Z : Scheme.{u}} (R : Sieve Z)
    (hR : R ∈ Scheme.fppfTopology Z) (v : yoneda.obj Z ⟶ F)
    (h : ∀ {Y : Scheme.{u}} (g : Y ⟶ Z), R g →
      ∃ z : yoneda.obj Y ⟶ G, z ≫ k = yoneda.map g ≫ v) :
    ∃ z : yoneda.obj Z ⟶ G, z ≫ k = v := by
  let sf : Presieve.FamilyOfElements G R.arrows := fun Y g hg => yonedaEquiv (h g hg).choose
  have hsf : ∀ {Y : Scheme.{u}} (g : Y ⟶ Z) (hg : R g),
      sf g hg = yonedaEquiv (h g hg).choose := fun g hg => rfl
  have hcomp : sf.Compatible := by
    intro Y₁ Y₂ Y₀ g₁ g₂ f₁ f₂ h₁ h₂ hcomm
    rw [hsf f₁ h₁, hsf f₂ h₂, ← yonedaEquiv_map_comp_scheme, ← yonedaEquiv_map_comp_scheme]
    refine congrArg yonedaEquiv ?_
    rw [← cancel_mono k, Category.assoc, (h f₁ h₁).choose_spec, Category.assoc,
      (h f₂ h₂).choose_spec, ← Category.assoc, ← Category.assoc, ← Functor.map_comp,
      ← Functor.map_comp, hcomm]
  obtain ⟨xZ, hxZ, -⟩ :=
    ((isSheaf_iff_isSheaf_of_type Scheme.fppfTopology G).1 hG.isSheaf) R hR sf hcomp
  refine ⟨yonedaEquiv.symm xZ, yonedaEquiv.injective ?_⟩
  apply ((isSheaf_iff_isSheaf_of_type Scheme.fppfTopology F).1 hF.isSheaf R
    hR).isSeparatedFor.ext
  intro Y g hg
  rw [← yonedaEquiv_map_comp_scheme, ← yonedaEquiv_map_comp_scheme]
  refine congrArg yonedaEquiv ?_
  have h1 : yoneda.map g ≫ yonedaEquiv.symm xZ = (h g hg).choose := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_map_comp_scheme, Equiv.apply_symm_apply]
    exact hxZ g hg
  rw [← Category.assoc, h1, (h g hg).choose_spec]

/-- Let `k : G ⟶ F` be a monomorphism of algebraic spaces. A point of `F` over `Z` comes from `G` as
soon as its restrictions to the members of an étale cover do. -/
theorem exists_lift_of_etaleCover {F G : SchemePresheaf.{u}} (hF : IsAlgebraicSpace F)
    (hG : IsAlgebraicSpace G) (k : G ⟶ F) [Mono k] {Z : Scheme.{u}}
    (𝒰 : Scheme.Cover.{u} Scheme.etalePrecoverage Z) (v : yoneda.obj Z ⟶ F)
    (h : ∀ i, ∃ z : yoneda.obj (𝒰.X i) ⟶ G, z ≫ k = yoneda.map (𝒰.f i) ≫ v) :
    ∃ z : yoneda.obj Z ⟶ G, z ≫ k = v := by
  refine exists_lift_of_sieve hF hG k (Sieve.ofArrows 𝒰.X 𝒰.f)
    (Scheme.etaleTopology_le_fppfTopology _ 𝒰.mem_grothendieckTopology) v ?_
  rintro Y _ ⟨_, a, _, ⟨i⟩, rfl⟩
  obtain ⟨z, hz⟩ := h i
  exact ⟨yoneda.map a ≫ z, by rw [Category.assoc, hz, Functor.map_comp, Category.assoc]⟩

/-- A morphism of presheaves over `yoneda T` which is injective on points over all test schemes
over `T` is a monomorphism of presheaves. -/
theorem mono_left_of_tests {C : Type*} [Category* C] {T : C} {R H : Over (yoneda.obj T)}
    (j : R ⟶ H) (h : ∀ (V : Over T) (x x' : (Over.post (X := T) (yoneda : C ⥤ _)).obj V ⟶ R),
      x ≫ j = x' ≫ j → x = x') : Mono j.left := by
  refine ⟨fun {Z} a b hab => ?_⟩
  apply NatTrans.ext
  funext W
  apply ConcreteCategory.hom_ext
  intro z
  have hb : ∀ r : R.left.obj W, yonedaEquiv.symm r ≫ R.hom =
      yoneda.map (show W.unop ⟶ T from R.hom.app W r) := by
    intro r
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, yonedaEquiv_yoneda_map]
  have h1 : j.left.app W (a.app W z) = j.left.app W (b.app W z) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hab W) z
  have h2 : R.hom.app W (a.app W z) = R.hom.app W (b.app W z) := by
    have hw : ∀ r : R.left.obj W, R.hom.app W r = H.hom.app W (j.left.app W r) := fun r =>
      (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w j) W) r).symm
    rw [hw, hw, h1]
  let V : Over T := Over.mk (show W.unop ⟶ T from R.hom.app W (a.app W z))
  let x : (Over.post (X := T) (yoneda : C ⥤ _)).obj V ⟶ R :=
    Over.homMk (yonedaEquiv.symm (a.app W z)) (hb _)
  let x' : (Over.post (X := T) (yoneda : C ⥤ _)).obj V ⟶ R :=
    Over.homMk (yonedaEquiv.symm (b.app W z)) ((hb _).trans (congrArg _ h2.symm))
  have h3 : x = x' := h V x x' (Over.OverMorphism.ext (yonedaEquiv.injective (by
    change yonedaEquiv (yonedaEquiv.symm _ ≫ j.left) = yonedaEquiv (yonedaEquiv.symm _ ≫ j.left)
    rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact h1)))
  exact yonedaEquiv.symm.injective (congrArg (·.left) h3)

end HodgeAtoms.Stack
