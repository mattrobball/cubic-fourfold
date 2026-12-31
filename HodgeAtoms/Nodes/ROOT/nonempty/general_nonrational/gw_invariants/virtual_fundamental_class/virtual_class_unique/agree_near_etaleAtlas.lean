module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
public import Mathlib.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Morphisms.FormallyUnramified
import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.affine_agree_near_point

public section
namespace HodgeAtoms.Stack
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

/-- Two lifts to an étale scheme chart agree if they do so after a surjection. -/
theorem etaleAtlas_ext_surjective {X Y T : Scheme.{0}} {Z : SchemePresheaf.{0}}
    (u : yoneda.obj Y ⟶ Z) (hu : MorphismProperty.presheaf @Etale u)
    (f g : X ⟶ Y) (h : yoneda.map f ≫ u = yoneda.map g ≫ u)
    (j : T ⟶ X) [Surjective j] (hj : j ≫ f = j ≫ g) : f = g := by
  let z := yoneda.map g ≫ u
  let r := hu.rep
  let a := r.lift (yoneda.map f) (𝟙 X) (show yoneda.map f ≫ u = yoneda.map (𝟙 X) ≫ z by simpa using h)
  let b := r.lift (yoneda.map g) (𝟙 X) (show yoneda.map g ≫ u = yoneda.map (𝟙 X) ≫ z by simp [z])
  have ha : a ≫ r.snd z = 𝟙 X := r.lift_snd _ _ _
  have hb : b ≫ r.snd z = 𝟙 X := r.lift_snd _ _ _
  have ea : yoneda.map a ≫ r.fst z = yoneda.map f := r.lift_fst _ _ _
  have eb : yoneda.map b ≫ r.fst z = yoneda.map g := r.lift_fst _ _ _
  have : Etale (r.snd z) := hu.property_snd z
  have e : a = b := by
    refine ext_of_surjective_of_formallyUnramified (r.snd z) (ha.trans hb.symm) j ?_
    apply r.hom_ext
    · rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, ea, eb,
        ← Functor.map_comp, ← Functor.map_comp, hj]
    · rw [Category.assoc, Category.assoc, ha, hb]
  apply yoneda.map_injective
  exact ea.symm.trans ((congrArg (fun k => yoneda.map k ≫ r.fst z) e).trans eb)

/-- Detect agreement near a common point of two affine chart lifts by testing
their images in the space on nilpotent thickenings of that point. -/
theorem agree_near_etaleAtlas {X Y T : Scheme.{0}} {Z : SchemePresheaf.{0}}
    [IsAffine X] [IsLocallyNoetherian X] [IsAffine Y]
    (u : yoneda.obj Y ⟶ Z) (hu : MorphismProperty.presheaf @Etale u)
    (f g : X ⟶ Y) (i : T ⟶ X) [IsClosedImmersion i] (hi : i ≫ f = i ≫ g)
    (h : ∀ (D : Scheme.{0}) (j : T ⟶ D) [IsClosedImmersion j], IsNilpotent j.ker →
      ∀ (d : D ⟶ X), j ≫ d = i → yoneda.map (d ≫ f) ≫ u = yoneda.map (d ≫ g) ≫ u) :
    ∃ W : X.Opens, i ⁻¹ᵁ W = ⊤ ∧ W.ι ≫ f = W.ι ≫ g := by
  apply affine_agree_near_point i f g
  intro n
  let d := (i.ker ^ (n + 1)).subschemeι
  let j := IsClosedImmersion.lift d i (i.ker.ker_subschemeι_pow_le n.succ_ne_zero)
  have e : j ≫ d = i := IsClosedImmersion.lift_fac _ _ _
  have hj : IsNilpotent j.ker := by
    refine ⟨n + 1, Scheme.Hom.ker_pow_eq_bot_of_ker_comp_pow_le j d ?_⟩
    rw [e, show d.ker = i.ker ^ (n + 1) from Scheme.IdealSheafData.ker_subschemeι _]
  have : IsClosedImmersion j := by
    have : IsClosedImmersion (j ≫ d) := e.symm ▸ (inferInstance : IsClosedImmersion i)
    exact IsClosedImmersion.of_comp j d
  have := isThickening_of_isNilpotent_ker j hj
  refine etaleAtlas_ext_surjective u hu _ _ (h _ j hj d e) j ?_
  rw [← Category.assoc, ← Category.assoc, e, hi]

end HodgeAtoms.Stack
